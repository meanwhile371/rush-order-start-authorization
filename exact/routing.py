"""Read normalized FJSP routes, generate one wave, and replay physical histories."""
from dataclasses import dataclass
from pathlib import Path
import hashlib

B = Path(__file__).resolve().parents[1]


@dataclass
class Shop:
    jobs: list
    old: dict
    due: list
    weights: list
    m: int

    def ops(self):
        return [(j, i) for j, job in enumerate(self.jobs) for i in range(len(job))]


def prefix(d, e, f, H, extra=0):
    assert 0 <= e <= f and (not (H and extra))
    stop_jobs = set()
    stop_machines = set()
    r = {}
    for u, (m, s, t) in sorted(d.old.items(), key=lambda x: x[1][1]):
        if s >= f + extra:
            break
        if s >= e and (H >> m & 1 or u[0] in stop_jobs or m in stop_machines):
            stop_jobs.add(u[0])
            stop_machines.add(m)
        else:
            r[u] = (m, s, t)
    return r


def loss(d, p):
    v = [max(0, p[j, len(job) - 1][2] - d.due[j]) * d.weights[j] for j, job in enumerate(d.jobs)]
    return (sum(v), sum(v[:-1]), v[-1])


def audit(d, p, P, f, extra=False):
    if set(p) != set(d.ops()):
        return False
    if any((p[u] != a for u, a in P.items())):
        return False
    mm = [[] for _ in range(d.m)]
    b = [f] * d.m
    if extra:
        for m, s, t in P.values():
            b[m] = max(b[m], t)
    for (j, i), (m, s, t) in p.items():
        if m not in d.jobs[j][i] or s < 0 or t - s != d.jobs[j][i][m]:
            return False
        if (j, i) not in P and s < b[m]:
            return False
        if i and s < p[j, i - 1][2]:
            return False
        mm[m].append((s, t))
    for z in mm:
        z.sort()
        if any((a[1] > b[0] for a, b in zip(z, z[1:]))):
            return False
    return True


def packed(p):
    return [list(u) + list(p[u]) for u in sorted(p)]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(info):
    p = B / info['file']
    assert sha(p) == info['sha']
    A = iter(map(int, p.read_bytes().split()))
    n, m, s, l = (next(A) for _ in range(4))

    def row():
        return [next(A) for _ in range(next(A))]
    assert (n, m, s) == (info['n'], info['m'], 0) and row() == list(range(n))
    route = [row() for j in range(n)]
    assert sorted((u for z in route for u in z)) == list(range(l))
    opt = [{next(A): next(A) for k in range(next(A))} for i in range(l)]
    assert list(A) == [0, 0] and all((y and all((0 <= a < m and b > 0 for a, b in y.items())) for y in opt))
    return [[opt[i] for i in z] for z in route]


def initial(info):
    jobs = read(info)
    n = len(jobs)
    m = info['m']
    avail = [0] * m
    job = [0] * n
    step = [0] * n
    old = {}
    while any((step[j] < len(q) for j, q in enumerate(jobs))):
        t, p, s, j, k = min(((max(avail[k], job[j]) + p, p, max(avail[k], job[j]), j, k) for j, q in enumerate(jobs) if step[j] < len(q) for k, p in q[step[j]].items()))
        old[j, step[j]] = (k, s, t)
        avail[k] = job[j] = t
        step[j] += 1
    assert audit(Shop(jobs, old, job, [1] * n, m), old, {}, 0)
    u = int(hashlib.sha256(('MF04.20261229.' + info['group']).encode('ascii')).hexdigest(), 16) % n
    return (jobs, old, job, u)


def state(info, width, rho):
    jobs, P, due, u = initial(info)
    total = sum((t - s for m, s, t in P.values()))
    cnt = len(P)
    a = (6 * max(due) + 5) // 10
    e = a + max(1, (total + 5 * cnt) // (10 * cnt))
    f = e + max(1, (total * width + 2 * cnt) // (4 * cnt))
    target = a + (sum((min(t.values()) for t in jobs[u])) * rho + 1) // 2
    return (Shop(jobs + [jobs[u]], P, due + [target], [1] * len(jobs) + [8], info['m']), a, e, f, u)


def proxy(d, f, depth):
    J = []
    D = []
    old = {}
    latest = {}
    mx = {}
    jx = {}
    for u, (m, s, t) in sorted(d.old.items(), key=lambda v: -v[1][1]):
        j = u[0]
        x = latest[u] = min(d.due[j], jx.get(j, d.due[j]), mx.get(m, d.due[j]))
        mx[m] = jx[j] = x - (t - s)
    for j, job in enumerate(d.jobs[:-1]):
        limit = min(len(job), sum((d.old[j, i][1] < f for i in range(len(job)))) + depth)
        if not limit:
            continue
        for i in range(limit):
            old[len(J), i] = d.old[j, i]
        D.append(latest[j, limit - 1])
        J.append(job[:limit])
    return Shop(J + [d.jobs[-1]], old, D + [d.due[-1]], [1] * len(J) + [8], d.m)


def hard(d, e, f, h, op=False):
    if not op:
        return prefix(d, e, f, h)
    return {u: v for u, v in d.old.items() if v[1] < f and (not (v[1] >= e and v[2] > f and h >> v[0] & 1))}


def greedy(d, e, f, h=0, op=False):
    r = hard(d, e, f, h, op)
    n = len(d.jobs)
    best = None
    for mode in (0, 1, 2):
        p = dict(r)
        mx = [f] * d.m
        jx = [f] * n
        ids = [0] * n
        for (j, i), (m, s, t) in p.items():
            mx[m] = max(mx[m], t)
            jx[j] = max(jx[j], t)
            ids[j] += 1
        while True:
            beststep = None
            for j, task in enumerate(d.jobs):
                i = ids[j]
                if len(task) == i:
                    continue
                for m, w in task[i].items():
                    s = max(mx[m], jx[j])
                    t = s + w
                    key = (int(j != n - 1), t) if mode == 0 else (t if mode == 1 else s, int(j != n - 1))
                    key = key + (t, w, j, m, s)
                    if beststep is None or key < beststep:
                        beststep = key
            if beststep is None:
                break
            t, w, j, m, s = beststep[2:]
            p[j, ids[j]] = (m, s, t)
            ids[j] += 1
            mx[m] = jx[j] = t
        y = loss(d, p)
        if best is None or y < best[0]:
            best = (y, p)
    return best[1]


def unpack(p):
    return {(j, i): (m, s, t) for j, i, m, s, t in p}
