"""Run a new timed study or check the receipt packs from a previous invocation."""
from pathlib import Path
import argparse
import concurrent.futures
import csv
import gc
import json
import platform
import random
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
if not __debug__:
    raise SystemExit("Do not disable assertions.")
if sys.platform != 'win32' or sys.maxsize <= 2**32:
    raise SystemExit("Use 64-bit Windows and 64-bit CPython.")
if not all((HERE/'build'/f'{name}.dll').is_file() for name in ('live', 'wall')):
    raise SystemExit("Build the two libraries with timed\\build.cmd first.")
import engine as e


def catalog():
    data = json.loads((ROOT/'catalog.json').read_bytes())
    keys = sorted(data['timed'])
    assert len(keys) == 400
    random.Random(e.BASESEED).shuffle(keys)
    return data, keys


def validate_slab(x, d, e0, f):
    valid, avail, _ = e.physical(d, e0, f)
    fallback, zero = valid([f]*d.m, e.fallback(d, f))
    assert not zero and not fallback[1]
    code = e.codes(e.window(d, e0, f))
    assert list(x['results']) == [a for a in x['order'] if code[a] == a]
    assert len({q['initial_sha'] for q in x['results'].values()}) == 1
    best = min(q['y'][0] for q in x['results'].values())
    for m, q in x['results'].items():
        e.check(d, e0, f, x['cap'], q)
        assert q['codes'] == code and q['m'] == m and q['app'] == fallback[0]
        assert not q['proof'] or q['y'][0] == best
        base = score = fallback
        bits = 0
        for ev in q['events']:
            y, tt, p = e.decode_receipt(ev)
            expected, bits = valid(tt, p)
            assert y == expected
            if ev['source'] == 'insert':
                assert not bits and ev['begin'] >= q['app_us']
                assert e.sign(e.packed(p)) == q['initial_sha']
                base = y
            score = y
        assert score == q['y'] and base[0] == q['base'] and bits == q['mask']
        assert not bits & ~avail
        for stage in q['stages']:
            assert stage.get('lower', 0) <= best
    for arm in e.ARMS:
        q = x['results'][code[arm]]
        stats = q['stats']
        late = int(q['returned'] >= x['cap'])
        y = q['y']
        events = q['events']
        initial = bool(events and events[0]['source'] == 'insert')
        base = e.decode_receipt(events[0])[0] if initial else fallback
        strict = base if late else y
        yield dict(arm=arm, source_arm=code[arm], receipt=y[0], regular=y[1], rush=y[2],
                   strict=strict[0], strict_regular=strict[1], strict_rush=strict[2],
                   packets=len(events), late=late, append=int(not events), baseline=q['base'],
                   first_cost=stats.get('firstprice', q['base']), first_mask=stats.get('firstmask', 0),
                   rounds=stats.get('rounds', 0), crossing=avail.bit_count(),
                   improved=len(events)-int(initial), signed_us=q['ack'], returned_us=q['returned'])


def smoke():
    # Four ten-unit jobs all require machine 0. Nine other machines are idle.
    text = '4 10 0 4 4 0 1 2 3 1 0 1 1 1 2 1 3 1 0 10 1 0 10 1 0 10 1 0 10 0 0'
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'fixture.txt'
        path.write_text(text, encoding='ascii')
        fixture = dict(file=path, sha=e.sha(path), n=4, m=10, group='fixture')
        v = e.library12('live')
        d, a, early, f, u, n = e.load_input(v, 'fixture', fixture, 4, 2)
        assert (a, early, f) == (24, 25, 35)
        e.verify_inputs('fixture', d, a, early, f, u, 4, 2)
        result = e.trial(v, d, early, f, n, 777, 50000, list(e.ARMS))
        assert len(result) == 6
        slab = dict(results=result, cap=50000, order=list(e.ARMS))
        packet = Path(tmp)/'fixture.pack'
        e.writezip(packet, slab)
        rows = list(validate_slab(e.readzip(packet), d, early, f))
        assert len(rows) == 6 and all(r['crossing'] == 1 for r in rows)
        assert all(q['init'] == 128 for q in result.values())
        assert all(result[m]['stats'] for m in 'AKEUN')
        assert any('lower' in st for st in result['R']['stages'])
        assert any(r['improved'] for r in rows)
        print('PASS: both libraries, six arms, CP-SAT, receipt replay and strict scoring.')
        print('Synthetic costs only:', {r['arm']: r['receipt'] for r in rows})


def worker(args):
    index, cores, selected, out = args
    data, keys = catalog()
    core = cores[index] if cores else None
    api = e.pin(core) if core is not None else None
    v = e.library12('live')
    # Original per-process warm-up, outside all recorded calls.
    qa = 'W00_000'
    d, _, early, f, _, n = e.load_input(v, qa, data['exact'][qa], 8, 2)
    e.trial(v, d, early, f, n, 777, 10000, list(e.ARMS))
    count = 0
    for seq, k in enumerate(keys):
        if k not in selected or seq % (len(cores) or 1) != index:
            continue
        info = data['timed'][k]
        for width, rho, seed, spec in e.combinations12(seq):
            d, a, early, f, u, n = e.load_input(v, k, info, width, rho)
            for cap, order in spec:
                path = out/'data'/f'{k}.{width}.{rho}.{cap}.pack'
                gc.collect()
                result = e.trial(v, d, early, f, n, seed, cap, order)
                x = dict(k=k, seq=seq, core=core, width=width, rho=rho, seed=seed, cap=cap,
                         order=order, a=a, e=early, f=f, urgent=u, count=n, results=result)
                if api:
                    assert api.GetCurrentProcessorNumber() == core
                e.writezip(path, x)
                count += 1
        print('Completed', k, flush=True)
    return count


def verify(out):
    data, keys = catalog()
    meta = json.loads((out/'run.json').read_bytes())
    assert meta['catalog_sha256'] == e.sha(ROOT/'catalog.json')
    groups = {k:i+1 for i,k in enumerate(sorted(keys))}
    rows = []
    for k in meta['keys']:
        seq = keys.index(k)
        info = data['timed'][k]
        for w, rho, seed, spec in e.combinations12(seq):
            d, a, early, f, u = e.generate_state(k, info, w, rho)
            e.verify_inputs(k, d, a, early, f, u, w, rho)
            for cap, order in spec:
                x = e.readzip(out/'data'/f'{k}.{w}.{rho}.{cap}.pack')
                core = meta['cores'][seq % 4] if meta['cores'] else None
                assert x == dict(k=k, seq=seq, core=core, width=w, rho=rho, seed=seed,
                                 cap=cap, order=order, a=a, e=early, f=f, urgent=u,
                                 count=sum(map(len, d.jobs)), results=x['results'])
                for y in validate_slab(x, d, early, f):
                    rows.append(dict(size=info['n'], family=info['family'], ms=cap//1000,
                                     group=groups[k], window=w/4, due_factor=rho/2,
                                     **y, inspected=int(k in ('W02_000', 'W12_000'))))
    assert len(rows) == len(meta['keys'])*108
    assert len(list((out/'data').glob('*.pack'))) == len(meta['keys'])*18
    rows.sort(key=lambda x: tuple(x[c] for c in ('size','family','ms','group','window','due_factor','arm')))
    ledger = out/'timed_values.csv'
    if ledger.exists():
        with ledger.open(encoding='utf8', newline='') as handle:
            assert list(csv.DictReader(handle)) == [{k:str(v) for k,v in x.items()} for x in rows]
    else:
        with ledger.open('x', encoding='utf8', newline='') as handle:
            writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
    print('Verified', len(rows), 'method rows and', sum(r['arm']==r['source_arm'] for r in rows),
          'distinct runs. CSV SHA-256', e.sha(ledger))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--smoke', action='store_true')
    mode.add_argument('--key')
    mode.add_argument('--all', action='store_true')
    mode.add_argument('--verify', type=Path)
    parser.add_argument('--out', type=Path)
    parser.add_argument('--cores', default='4,6,8,10', help='Four logical CPU indices for --all')
    opt = parser.parse_args()
    if opt.smoke:
        return smoke()
    if opt.verify:
        return verify(opt.verify)
    if not opt.out:
        parser.error('Specify a new result directory with --out')
    data, keys = catalog()
    if opt.key and opt.key not in keys:
        parser.error('Unknown timed instance key')
    selected = [opt.key] if opt.key else keys
    cores = [] if opt.key else list(map(int, opt.cores.split(',')))
    if opt.all and (len(set(cores)) != 4 or len(cores) != 4 or min(cores) < 0 or max(cores) >= 64):
        parser.error('Specify four distinct logical CPU indices between 0 and 63')
    for info in [data['exact']['W00_000']] + [data['timed'][k] for k in selected]:
        p = ROOT/info['file']
        if not p.is_file() or e.sha(p) != info['sha']:
            parser.error(f'Missing or incorrect routing {p.name}. Prepare the public instances first.')
    out = opt.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    (out/'data').mkdir()
    meta = dict(keys=selected, cores=cores, python=platform.python_version(),
                windows=platform.version(), ortools=e.ortools.__version__,
                catalog_sha256=e.sha(ROOT/'catalog.json'),
                source_sha256={p.name:e.sha(p) for p in [Path(__file__), HERE/'engine.py']},
                library_sha256={n:e.sha(HERE/'build'/n) for n in ['live.dll','wall.dll']})
    (out/'run.json').write_text(json.dumps(meta, indent=2), encoding='utf8')
    if cores:
        with concurrent.futures.ProcessPoolExecutor(max_workers=4) as pool:
            count = sum(pool.map(worker, [(i, cores, selected, out) for i in range(4)]))
    else:
        count = worker((0, cores, selected, out))
    assert count == 18*len(selected)
    verify(out)


if __name__ == '__main__':
    main()
