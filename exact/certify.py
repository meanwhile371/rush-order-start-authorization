"""Solve one state with no access to the published objective table."""
import common as q
import global_rules as fixed
from primary import solve, stage
from routing import Shop, audit, greedy, loss, packed, unpack


def queue_state(state_tuple):
    shop, a, e, f, copied = state_tuple
    jobs, options = [], []
    for job in shop.jobs:
        jobs.append(list(range(len(options), len(options) + len(job))))
        options.extend(job)
    return q.Data(jobs, options, {}, shop.m, shop.old, shop.due, a, e, f, copied)


def global_policies(shop, e, f, cache):
    """Certify each fixed history by reuse or by optimizing its continuation."""
    known = []
    for name in ('N', 'V0', 'V1', 'J', 'S', 'O'):
        v = cache[name]
        assert v['exact']
        p = unpack(v['plan'])
        known.append((name, {u: t for u, t in p.items() if t[1] < f}, p, v['hi']))

    policies = {}
    for name in ('W', 'X'):
        history = fixed.prefix(shop, e, f, name)
        for ref, old, plan, cost in known:
            if old == history:
                record = dict(hi=cost, lo=cost, plan=packed(plan), status='same_history', alias=ref)
                break
        else:
            # Every decision affected by this policy is fixed before f.
            # APP's optimum is a valid lower bound for either fixed history.
            reduced = Shop(shop.jobs, history, shop.due, shop.weights, shop.m)
            start = greedy(reduced, f, f)
            record = solve(reduced, f, f, 'N', 0, start, 35, 245170, lbinit=cache['O']['hi'])
            if not record['exact']:
                raise RuntimeError(f'{name}: unresolved bounds {record["lo"]}, {record["hi"]}')
        plan = unpack(record['plan'])
        assert audit(shop, plan, history, f)
        assert record['lo'] == record['hi'] == loss(shop, plan)[0]
        known.append((name, history, plan, record['hi']))
        policies[name] = record
    return policies


def common_policy(d, cache):
    """APP gives the lower bound and IMM supplies a feasible initial solution."""
    prev = None
    for limit in (3, 30, 180, 900):
        prev = q.timer(d, cache['J'], cache['O'], limit, prev)
        if prev['lo'] == prev['hi']:
            return prev
    raise RuntimeError(f'COM: unresolved bounds {prev["lo"]}, {prev["hi"]}')


def fixed_orders(label, record, d, p):
    """Recover one executable policy and check both non-skipping chains."""
    if label == 'STBY':
        orders = {k: d.e for k in range(d.m)}
    elif label == 'BSTR':
        orders = {k: s for k, s, t in d.old.values() if d.e <= s < d.f < t}
    elif label == 'IMM':
        orders = {k: d.e for k in range(d.m) if (record['h'] >> k) & 1}
    elif label == 'APP':
        orders = {k: s for k, s, t in d.old.values()
                  if d.e <= s < d.f < t and (record['h'] >> k) & 1}
    elif label == 'COM':
        orders = dict(q.trigger(d, p)['orders'])
        assert len(set(orders.values())) <= 1
    else:
        assert label == 'CONT'
        orders = {}
    assert all(d.e <= s < d.f for s in orders.values())
    blocked_jobs, blocked_machines = set(), set()
    for u in d.W:
        k, s, t = d.old[u]
        if s >= orders.get(k, d.f) or k in blocked_machines or u[0] in blocked_jobs:
            blocked_jobs.add(u[0])
            blocked_machines.add(k)
            assert p[u][1] >= d.f
        else:
            assert p[u] == (k, s, t)
    return [orders.get(k, d.f) for k in range(d.m)]


def diagnostics(d):
    intervals, points, _ = q.times(d.old, d.e, d.f, d.m)
    crossing = [d.old[u][1:] for _, _, _, u in intervals]
    duration = max((min(d.f - s, t - d.f) for i, (s, _) in enumerate(crossing)
                    for j, (_, t) in enumerate(crossing) if i != j), default=0)
    weight = sum(d.wt(j) for j, u in enumerate(d.last)
                 if j == d.n - 1 or (d.old[u][1] >= d.e and d.old[u][2] > d.f))
    return dict(crossing=len(crossing), menu=len(points), weight=weight,
                duration=duration, bound=duration * weight)


def certify(name, state_tuple, width, rho):
    shop, a, e, f, copied = state_tuple
    cache = {}
    for phase in range(3):
        result = stage(name, state_tuple, width, rho, phase, cache)
        if result['full']:
            break
    else:
        unresolved = {k: (v['lo'], v['hi']) for k, v in cache.items() if not v['exact']}
        raise RuntimeError(f'Primary phase unresolved: {unresolved}')
    d = queue_state(state_tuple)
    cache.update(global_policies(shop, e, f, cache))
    cache['T'] = common_policy(d, cache)
    details = {}
    totals = diagnostics(d)
    for label, key, mode in [('CONT', 'N', 'N'), ('STBY', 'W', 'R'), ('BSTR', 'X', 'R'),
                             ('IMM', 'J', 'I'), ('COM', 'T', 'T'), ('APP', 'O', 'R')]:
        item = cache[key]
        p = unpack(item['plan'])
        value = q.replay(d, p, mode)
        assert value == item['hi'] == item['lo']
        thresholds = fixed_orders(label, item, d, p)
        totals[label] = value
        details[label] = dict(cost=value, regular=d.cost(p)[1], rush=d.cost(p)[2],
                              lower=item['lo'], status=item['status'], alias=item.get('alias'),
                              thresholds=thresholds, plan=item['plan'])
    winner = min(('CONT', 'STBY', 'BSTR'), key=totals.get)
    totals['GLOB'] = totals[winner]
    assert totals['BSTR'] <= totals['STBY']
    assert totals['APP'] <= totals['COM'] <= totals['IMM'] <= min(totals['CONT'], totals['STBY'])
    assert 0 <= totals['GLOB'] - totals['APP'] <= totals['bound']
    if totals['menu'] <= 1:
        assert totals['COM'] == totals['APP']
    return totals, dict(key=name, width_code=width, rho_code=rho, a=a, e=e, f=f,
                        copied_job=copied, due=shop.due, weights=shop.weights,
                        old=packed(shop.old), regimes=details,
                        GLOB=dict(cost=totals['GLOB'], selected=winner), primary_phase=phase)

