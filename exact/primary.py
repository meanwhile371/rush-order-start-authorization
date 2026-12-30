"""Single-worker CP-SAT model and the original primary search sequence.

N = CONT. J = IMM. O = APP with all short starts preserved.
D = truncated hint model. S = single-machine helper. F = fixed mask.
"""
import math
import time
from ortools.sat.python import cp_model as cp
from routing import audit, greedy, hard, loss, packed, proxy, unpack


def cert(d, e, f, h, p, op=False):
    assert audit(d, p, hard(d, e, f, h, op), f)
    return loss(d, p)[0]


def cpbuild(d, e, f, kind, h0, start):
    op = kind == 'O'
    fixed = kind in ('N', 'F')
    valid = sorted({m for m, s, t in d.old.values() if e <= s < f and (not op or t > f)})
    assert h0 & ~sum((1 << m for m in valid)) == 0
    cost = cert(d, e, f, h0, start, op)
    z = cp.CpModel()
    H = {m: z.new_bool_var('') for m in valid}
    if kind == 'S':
        z.add(sum(H.values()) <= 1)
    if fixed:
        for m, a in H.items():
            z.add(a == h0 >> m & 1)
    cancel = {}
    q = {}
    p = {}
    for u, (m, s, t) in sorted(d.old.items(), key=lambda item: item[1][1]):
        if e <= s < f:
            if op:
                if t > f:
                    cancel[u] = H[m]
            else:
                y = cancel[u] = z.new_bool_var('')
                z.add_max_equality(y, [q.get(m, 0), p.get(u[0], 0), H[m]])
                q[m] = p[u[0]] = y
    horizon = max(f, max((t for _, _, t in start.values())), max((t for _, _, t in d.old.values()))) + sum((max(t.values()) for job in d.jobs for t in job))
    machines = [[] for i in range(d.m)]
    A = {}
    B0 = {}
    Y = {}
    fees = []
    const = {u: a for u, a in d.old.items() if a[1] < f and u not in cancel}
    free = [0] * d.m
    for m, s, t in const.values():
        free[m] = max(free[m], t)
    for j, job in enumerate(d.jobs):
        prev = 0
        for i, opt in enumerate(job):
            u = (j, i)
            if u in const:
                prev = const[u][2]
                continue
            r = d.old[u][1] if u in cancel else f
            a = A[u] = z.new_int_var(r, horizon, '')
            b = B0[u] = z.new_int_var(r, horizon, '')
            z.add(a >= prev)
            prev = b
            Y[u] = {}
            dur = []
            for m, l in opt.items():
                x = Y[u][m] = z.new_bool_var('')
                dur.append(l * x)
                z.add(a >= free[m]).only_enforce_if(x)
                machines[m].append(z.new_optional_interval_var(a, l, b, x, ''))
                z.add_hint(x, int(start[u][0] == m))
            z.add_exactly_one(list(Y[u].values()))
            z.add(b == a + sum(dur))
            if u in cancel:
                m, s, t = d.old[u]
                c = cancel[u]
                z.add(a == s).only_enforce_if(~c)
                z.add(Y[u][m] == 1).only_enforce_if(~c)
                z.add(a >= f).only_enforce_if(c)
            z.add_hint(a, start[u][1])
            z.add_hint(b, start[u][2])
        tc = z.new_int_var(0, cost // d.weights[j], '')
        z.add(tc >= prev - d.due[j])
        fees.append(tc * d.weights[j])
    for batch in machines:
        if batch:
            z.add_no_overlap(batch)
    for m, x in H.items():
        z.add_hint(x, h0 >> m & 1)
    z.add(sum(fees) <= cost)
    tie = (d.m + 1) * (1 << d.m) if kind == 'D' else 1
    obj = sum(fees) * tie
    if kind == 'D':
        obj += sum((v * ((1 << d.m) + (1 << m)) for m, v in H.items()))
    z.minimize(obj)
    return (z, H, A, B0, Y, const, tie)


def solve(d, e, f, kind, h0, plan, seconds, seed, lbinit=0):
    wall = time.perf_counter()
    op = kind == 'O'
    fee = cert(d, e, f, h0, plan, op)
    lb = lbinit
    stat = 'SANDWICH'
    branches = 0
    det = 0.0
    sec = 0.0
    assert lb <= fee
    if lb < fee or (kind == 'D' and h0):
        z, H, A, B0, Y, fixed, scale = cpbuild(d, e, f, kind, h0, plan)
        so = cp.CpSolver()
        so.parameters.num_search_workers = 1
        so.parameters.random_seed = seed
        so.parameters.max_time_in_seconds = seconds
        status = so.solve(z)
        stat = so.status_name(status)
        assert status in (cp.OPTIMAL, cp.FEASIBLE, cp.UNKNOWN), stat
        lb = max(lb, int(math.ceil(so.best_objective_bound - 1e-06)) // scale)
        det = so.response_proto.deterministic_time
        branches = so.num_branches
        sec = so.wall_time
        if status != cp.UNKNOWN:
            h = sum((1 << m for m, x in H.items() if so.value(x)))
            p = dict(fixed)
            for u, y in Y.items():
                m = next((m for m, k in y.items() if so.value(k)))
                p[u] = (m, so.value(A[u]), so.value(B0[u]))
            new = cert(d, e, f, h, p, op)
            assert new <= fee and (h == h0 or kind not in ('F', 'N')) and (kind != 'S' or h.bit_count() <= 1)
            if status == cp.OPTIMAL:
                assert new == lb == int(so.objective_value) // scale
            if new <= fee:
                fee, h0, plan = (new, h, p)
    assert 0 <= lb <= fee
    full = lb == fee and (kind != 'D' or stat in ('SANDWICH', 'OPTIMAL'))
    return dict(status=stat, exact=full, lo=lb, hi=fee, h=h0, plan=packed(plan), regular=loss(d, plan)[1], branches=branches, det=det, sec=sec, wall=time.perf_counter() - wall)


def history(q):
    if not q:
        return None
    return {k: q[k] for k in ('lo', 'hi', 'h', 'status', 'sec', 'exact', 'limit')}


def stage(name, state_tuple, w, rho, step, cache):
    """One certification pass. The caller holds the previous pass in memory."""
    limit = [5, 30, 180][step]
    d, a, e, f, u = state_tuple
    valid = sorted({m for m, s, t in d.old.values() if e <= s < f})
    count = 0
    cpu = 0

    def compute(tag, d0, alg, starts, low=0):
        nonlocal count, cpu
        last = cache.get(tag)
        if last and last['exact']:
            return last
        candidates = list(starts)
        if last:
            low = max(low, last['lo'])
            candidates.append((last['h'], unpack(last['plan'])))
        h, p = min(candidates, key=lambda hp: (loss(d0, hp[1])[0], hp[0].bit_count(), hp[0]))
        z = solve(d0, e, f, alg, h, p, limit, 20261229 + step, low)
        count += 1
        cpu += z['sec']
        z.update(limit=limit, kind=alg)
        if last:
            z['prev'] = history(last)
        cache[tag] = z
        return z

    def bind(tag, source):
        if tag not in cache or not cache[tag]['exact']:
            cache[tag] = dict(cache[source], alias=source)

    def suffix(tag):
        return (cache[tag]['h'], unpack(cache[tag]['plan']))
    base = greedy(d, e, f)
    N = compute('N', d, 'N', [(0, base)])
    estim = ['N']
    one = ['N']
    for depth in [0, 1]:
        tag = 'D' + str(depth)
        dest = 'V' + str(depth)
        if not valid:
            bind(dest, 'N')
            estim.append(dest)
            one.append(dest)
            continue
        dd = proxy(d, f, depth)
        z = compute(tag, dd, 'D', [(0, greedy(dd, e, f))])
        if not z['exact']:
            continue
        h = z['h']
        P = hard(d, e, f, h)
        match = next((s for s in estim if hard(d, e, f, cache[s]['h']) == P), None)
        if match:
            bind(dest, match)
            if not cache[dest]['exact']:
                cache[dest] = dict(cache[match], alias=match)
        else:
            compute(dest, d, 'F', [(h, greedy(d, e, f, h))])
        estim.append(dest)
        if cache[dest]['h'].bit_count() <= 1:
            one.append(dest)
    if valid:
        S = compute('S', d, 'S', [suffix(t) for t in one])
        if len(valid) == 1:
            bind('J', 'S')
        else:
            compute('J', d, 'J', [suffix(t) for t in estim + ['S']])
        J = cache['J']
        opmask = sum((1 << m for (j, i), (m, s, t) in d.old.items() if e <= s < f < t and (j, i) not in hard(d, e, f, J['h'])))
        restored = unpack(J['plan'])
        restored.update(hard(d, e, f, opmask, True))
        if not any((e <= s < f < t for m, s, t in d.old.values())):
            bind('O', 'N')
        else:
            compute('O', d, 'O', [(opmask, restored), (0, base)])
    else:
        for name2 in ['S', 'J', 'O']:
            bind(name2, 'N')
    full = all((v0['exact'] for v0 in cache.values())) and all((key in cache for key in ['V0', 'V1', 'S', 'J', 'N', 'O']))
    res = dict(name=name, width=w, rho=rho, a=a, e=e, f=f, rush=u, window=valid, results=cache, n=count, sec=cpu, step=step, full=full)
    return res
