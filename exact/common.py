"""Common-timer CP-SAT formulation with an independent calendar replay.

T = COM. Its model allows short operations to be blocked. It enforces one
threshold on the roots of the blocked set rather than on every blocked item.
The generic model retains other modes for parity with its source. This
entry point only solves T, with setup times set to zero.
"""
import math
import time
from dataclasses import dataclass
from ortools.sat.python import cp_model as cp


def pack(p):
    return [[*u, *p[u]] for u in sorted(p)]


def unpack(p):
    out = {(j, o): (m, s, t) for j, o, m, s, t in p}
    assert len(out) == len(p)
    return out


@dataclass
class Data:
    jobs: list
    opt: list
    g: dict
    m: int
    old: dict
    due: list
    a: int
    e: int
    f: int
    tpl: int

    def __post_init__(self):
        self.c = {(j, i): t for j, row in enumerate(self.jobs) for i, t in enumerate(row)}
        self.keys = sorted(self.c)
        self.p = {u: self.opt[id] for u, id in self.c.items()}
        self.last = [(j, len(row) - 1) for j, row in enumerate(self.jobs)]
        self.n = len(self.jobs)
        self.before = {u: x for u, x in self.old.items() if x[1] < self.e}
        self.W = [u for u in sorted(self.old, key=lambda u: self.old[u][1]) if self.e <= self.old[u][1] < self.f]
        self.Q = [[] for _ in range(self.m)]
        for u in self.W:
            self.Q[self.old[u][0]].append(u)
        self.A = [z.copy() for z in self.Q]
        for k, row in enumerate(self.A):
            if not row:
                continue
            nxt = [(s, u) for u, (r, s, t) in self.old.items() if r == k and s >= self.f]
            if nxt:
                row.append(min(nxt)[1])
        self.reach = {u for z in self.A for u in z}
        self.flex = any((len(q) > 1 for q in self.opt))
        self.sd = bool(self.g)

    def setup(self, m, v, u):
        return self.g[m, self.c[v], self.c[u]] if self.g and v is not None else 0

    def wt(self, j):
        return 8 if j == self.n - 1 else 1

    def cost(self, p):
        q = [self.wt(j) * max(0, p[u][2] - self.due[j]) for j, u in enumerate(self.last)]
        return (sum(q), sum(q[:-1]), q[-1])

    def rigid(self):
        return all((len(z) <= 1 for z in self.Q)) or (not self.sd and all((not q or self.old[q[-1]][2] <= self.f or len(q) == 1 for q in self.Q)))


def trigger(d, p):
    late = {u for u in d.W if p[u][1] >= d.f}
    roots = []
    for q in d.Q:
        first = True
        for i, u in enumerate(q):
            if u in late:
                if first:
                    j, r = u
                    if (j, r - 1) not in late:
                        t0 = d.e if not i else d.old[q[i - 1]][1] + 1
                        roots.append((t0, d.old[u][1], d.old[u][0], u))
                first = False
            else:
                assert first
                j, r = u
                assert (j, r - 1) not in late
    times = []
    assignments = {}
    for l, r, k, u in sorted(roots, key=lambda z: z[1]):
        assert l <= r and k not in assignments
        if not times or times[-1] < l:
            times.append(r)
        assignments[k] = times[-1]
    blockedJ = set()
    blockedM = set()
    for u in d.W:
        k, s, t = d.old[u]
        j = u[0]
        hit = assignments.get(k, d.f) <= s or k in blockedM or j in blockedJ
        assert hit == (u in late)
        if hit:
            blockedJ.add(j)
            blockedM.add(k)
    return dict(intervals=[[l, r, k, *u] for l, r, k, u in roots], timers=sorted(times), orders=sorted(([k, t] for k, t in assignments.items())), immediate=all((l == d.e for l, _, _, _ in roots)), size=len(times))


def replay(d, p, mode):
    assert mode in ['N', 'I', 'T', 'R', 'C', 'S', 'B']
    assert set(p) == set(d.c)
    mac = [[] for _ in range(d.m)]
    for u, (m, s, t) in p.items():
        j, i = u
        assert isinstance(s, int) and isinstance(t, int) and (0 <= s < t) and (m in d.p[u])
        if i:
            assert p[j, i - 1][2] <= s
        if u in d.before:
            assert p[u] == d.before[u]
        else:
            assert s >= d.e
            if s < d.f:
                assert u in d.old and d.old[u][0] == m
                if mode == 'B':
                    assert u in d.reach and s <= d.old[u][1]
                    if s < d.old[u][1]:
                        assert any((d.old[v][0] == m and d.old[v][1] <= s and (p[v][1] >= d.f) for v in d.W))
                else:
                    assert s == d.old[u][1]
        mac[m].append((s, t, u))
    for k, seq in enumerate(mac):
        last = None
        end = 0
        actual = []
        for s, t, u in sorted(seq):
            assert s >= end and t - s == d.p[u][k] + d.setup(k, last, u), (s, t, u, k, last)
            if d.e <= s < d.f:
                actual.append(u)
            last = u
            end = t
        q = sorted([u for u, x in d.old.items() if x[0] == k and x[1] >= d.e], key=lambda u: d.old[u][1])
        assert [u for u in q if p[u][1] < d.f] == actual
        if mode in 'NITRC':
            assert actual == d.Q[k][:len(actual)] and all((p[u] == d.old[u] for u in actual))
            if mode == 'N':
                assert actual == d.Q[k]
    if mode in 'NITRC':
        w = trigger(d, p)
        if mode == 'I':
            assert w['immediate']
        if mode == 'T':
            assert w['size'] <= 1
        if mode == 'N':
            assert not w['size']
    a = sum((max(0, p[j, len(job) - 1][2] - d.due[j]) for j, job in enumerate(d.jobs[:-1])))
    b = 8 * max(0, p[d.n - 1, len(d.jobs[-1]) - 1][2] - d.due[-1])
    assert (a + b, a, b) == d.cost(p)
    return a + b


def ordinary(d):
    fixed = {u: x for u, x in d.old.items() if x[1] < d.f}
    options = []
    for style in range(3):
        p = (d.old if style == 0 else fixed).copy()
        ready = [d.f] * d.n
        free = [d.f] * d.m
        prem = [None] * d.m
        ids = [0] * d.n
        for u, (k, s, t) in sorted(p.items(), key=lambda y: y[1][1]):
            prem[k] = u
            free[k] = max(t, d.f)
            ready[u[0]] = max(t, d.f)
            ids[u[0]] += 1
        while len(p) < len(d.keys):
            menu = []
            for j, job in enumerate(d.jobs):
                u = (j, ids[j])
                if u not in d.c:
                    continue
                for k, pt in d.p[u].items():
                    s = max(free[k], ready[j])
                    t = s + pt + d.setup(k, prem[k], u)
                    menu.append((int(style == 1 and j != d.n - 1), t, s, j, k))
            _, t, s, j, k = min(menu)
            u = (j, ids[j])
            ids[j] += 1
            prem[k] = u
            ready[j] = free[k] = t
            p[u] = (k, s, t)
        options.append((replay(d, p, 'N'), p))
    return min(options, key=lambda z: z[0])[1]


def summary(d, p, mode, lo, status, **kw):
    v = replay(d, p, mode)
    a, b, c = d.cost(p)
    assert 0 <= lo <= v
    return dict(mode=mode, lo=lo, hi=v, reg=b, rush=c, status=status, plan=pack(p), **kw)


def formulation(d, mode, ub, hint=None, secondary=False):
    assert mode in ['N', 'I', 'T', 'R', 'C', 'S', 'B']
    assert hint is None or replay(d, hint, mode) >= ub
    z = cp.CpModel()
    f = d.f
    e = d.e
    hard = {u: v for u, v in d.old.items() if v[1] < (f if mode == 'N' else e)}
    move = [u for u in d.keys if u not in hard]
    pred = [None] * d.m
    ready = [e] * d.m
    for u, (k, s, t) in sorted(hard.items(), key=lambda v: v[1][1]):
        pred[k] = u
        ready[k] = max(e, t)
    if mode == 'N':
        ready = [max(f, t) for t in ready]
    maxend = [val + ub // d.wt(j) for j, val in enumerate(d.due)]
    horizon = max(max(maxend), max(ready), f, 1)
    s = {u: v[1] for u, v in hard.items()}
    c = {u: v[2] for u, v in hard.items()}
    X = {}
    vol = {}
    live = {}
    vtime = {}
    Y = {}
    members = [[] for _ in range(d.m)]
    ops = [[] for _ in range(d.m)]

    def bb():
        return z.new_bool_var('')

    def tt(a, b):
        return z.new_int_var(a, max(a, b), '')
    for u in move:
        j, o = u
        old = d.old.get(u)
        can = mode != 'N' and u in (d.reach if mode == 'B' else d.W)
        release = e if can else f
        s[u] = tt(release, horizon)
        c[u] = tt(release + 1, horizon + 1)
        z.add(c[u] <= maxend[j])
        if o:
            z.add(s[u] >= c[j, o - 1])
        if can:
            b = live[u] = bb()
            k, ss, ff = old
            z.add(s[u] >= f).only_enforce_if(~b)
            if mode == 'B':
                z.add(s[u] <= min(ss, f - 1)).only_enforce_if(b)
            else:
                z.add(s[u] == ss).only_enforce_if(b)
            if mode in 'ITRC':
                z.add(c[u] == ff).only_enforce_if(b)
        xd = X[u] = {}
        if d.sd:
            vol[u] = tt(min(d.p[u].values()), horizon)
        for k, l in d.p[u].items():
            y = xd[k] = bb()
            members[k].append(u)
            z.add(s[u] >= ready[k]).only_enforce_if(y)
            if can and k == old[0]:
                z.add(y >= live[u])
            iv = z.new_optional_interval_var(s[u], vol[u] if d.sd else l, c[u], y, '')
            ops[k].append(iv)
        z.add_exactly_one(list(xd.values()))
        if not d.sd:
            z.add(c[u] == s[u] + sum((t * xd[m] for m, t in d.p[u].items())))
    if mode in 'ITRC':
        gate = tt(e, f - 1) if mode == 'T' else None
        for q in d.Q:
            for i, u in enumerate(q):
                j, o = u
                op = (j, o - 1)
                if i:
                    z.add(live[u] <= live[q[i - 1]])
                if op in live:
                    z.add(live[u] <= live[op])
                root = [~live[u]] + ([live[op]] if op in live else []) + ([live[q[i - 1]]] if i else [])
                if mode == 'I' and i:
                    z.add_bool_or([~v for v in root])
                if mode == 'T':
                    z.add(gate <= d.old[u][1]).only_enforce_if(root)
                    if i:
                        z.add(gate > d.old[q[i - 1]][1]).only_enforce_if(root)
    if mode == 'B':
        for q in d.A:
            for i, u in enumerate(q):
                for v in q[:i]:
                    z.add(s[u] >= c[v]).only_enforce_if([live[u], live[v]])
                z.add(s[u] >= d.old[u][1]).only_enforce_if([live[u]] + [live[v] for v in q[:i]])
                for a, v in enumerate(q[:i]):
                    z.add(s[u] >= d.old[v][1]).only_enforce_if([live[u]] + [live[x] for x in q[:a]])
    for k, q in enumerate(members):
        if not q:
            continue
        z.add_no_overlap(ops[k])
        if not d.sd:
            continue
        empty = bb()
        arcs = [(0, 0, empty)]
        for i, u in enumerate(q, 1):
            x = X[u][k]
            z.add_implication(empty, ~x)
            arcs.append((i, i, ~x))
            a = bb()
            arcs.append((0, i, a))
            Y[k, None, u] = a
            b = bb()
            arcs.append((i, 0, b))
            Y[k, u, None] = b
            z.add(vol[u] == d.p[u][k] + d.setup(k, pred[k], u)).only_enforce_if(a)
            for h, v in enumerate(q, 1):
                if h == i or (u[0] == v[0] and v[1] > u[1]):
                    continue
                y = bb()
                arcs.append((h, i, y))
                Y[k, v, u] = y
                z.add(s[u] >= c[v]).only_enforce_if(y)
                z.add(vol[u] == d.p[u][k] + d.setup(k, v, u)).only_enforce_if(y)
        z.add_circuit(arcs)
        if hint:
            r = sorted([v for v in q if hint[v][0] == k], key=lambda v: hint[v][1])
            z.add_hint(empty, int(not r))
            path = set(zip([None] + r, r + [None]))
            for (m, v, u), t in Y.items():
                if m == k:
                    z.add_hint(t, int((v, u) in path))
    fees = []
    for j, u in enumerate(d.last):
        if u in hard:
            fees.append(d.wt(j) * max(0, c[u] - d.due[j]))
            continue
        fee = z.new_int_var(0, ub // d.wt(j), '')
        z.add(fee >= c[u] - d.due[j])
        fees.append(d.wt(j) * fee)
        if hint:
            z.add_hint(fee, min(ub // d.wt(j), max(0, hint[u][2] - d.due[j])))
    z.add(sum(fees) <= ub)
    if not secondary:
        z.minimize(sum(fees))
    if hint:
        for u in move:
            k, a, b = hint[u]
            z.add_hint(s[u], a)
            z.add_hint(c[u], b)
            if d.sd:
                z.add_hint(vol[u], b - a)
            if u in live:
                z.add_hint(live[u], int(a < f))
            for m, v in X[u].items():
                z.add_hint(v, int(m == k))
    return (z, hard, X, s, c)


def optimize(d, mode, start, lb=0, sec=3, seed=2026123008):
    init = time.perf_counter()
    val = replay(d, start, mode)
    assert lb <= val
    if lb == val:
        return summary(d, start, mode, val, 'equal_bounds')
    z, hard, x, s, c = formulation(d, mode, val, start)
    solver = cp.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = sec
    solver.parameters.random_seed = seed
    status = solver.solve(z)
    assert status in (cp.FEASIBLE, cp.OPTIMAL, cp.UNKNOWN), (solver.status_name(status), z.validate(), mode, val)
    bnd = max(lb, int(math.ceil(solver.best_objective_bound - 1e-06)))
    if status in (cp.OPTIMAL, cp.FEASIBLE):
        p = hard.copy()
        for u, q in x.items():
            k = next((m for m, t in q.items() if solver.value(t)))
            p[u] = (k, solver.value(s[u]), solver.value(c[u]))
        v = replay(d, p, mode)
        assert bnd <= v <= val and v <= round(solver.objective_value)
        if status == cp.OPTIMAL:
            assert v == bnd == round(solver.objective_value)
        if v < val:
            start = p
    return summary(d, start, mode, bnd, solver.status_name(status), limit=sec, branches=solver.num_branches, wall=time.perf_counter() - init, dt=solver.response_proto.deterministic_time)


def entry(d, mode, r, lo=0, sec=3, why='', other=None):
    p = unpack(r['plan']) if r else ordinary(d)
    if other:
        lo = max(lo, other['lo'])
        if other['hi'] < d.cost(p)[0]:
            p = unpack(other['plan'])
    if why:
        return summary(d, p, mode, lo, why)
    return optimize(d, mode, p, lb=lo, sec=sec)


def timer(d, i, r, sec, old):
    w = trigger(d, unpack(r['plan']))
    if w['size'] <= 1:
        return entry(d, 'T', r, r['lo'], sec, 'one_timer', old)
    return entry(d, 'T', i, r['lo'], sec, '', old)


def times(old, e, f, m):
    prior = [e - 1] * m
    intervals = []
    for u, (k, s, t) in sorted(old.items(), key=lambda z: z[1][1]):
        if e <= s < f:
            if t > f:
                intervals.append((k, prior[k] + 1, s, u))
            prior[k] = s
    points = []
    choose = {}
    for k, l, r, u in intervals:
        if not points or l > points[-1]:
            points.append(r)
        assert l <= points[-1] <= r
        choose[k] = points[-1]
    return (intervals, points, choose)
