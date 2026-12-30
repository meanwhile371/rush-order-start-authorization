"""Recompute joint savings intervals and the direct comparison to U from archived scores.
Run with Python 3.11 and NumPy. The JSON report goes to standard output.
"""
from pathlib import Path
import csv, json, io, hashlib
from collections import defaultdict
import numpy as np
if not __debug__:
    raise SystemExit("Checks require Python assertions.")
v=Path(__file__).resolve().parent
def key(r):return (int(r['size']),r['family'],int(r['ms']))
data=(v/'data/timed_values.csv').read_bytes()
groups=defaultdict(lambda:defaultdict(lambda:defaultdict(list)))
for r in csv.DictReader(io.StringIO(data.decode('utf-8-sig'))):
    groups[key(r)][int(r['group'])][r['arm']].append((int(r['receipt']),int(r['strict'])))
assert len(groups)==12
rng=np.random.default_rng(2026123013)
allrows=[]
for cell,byid in sorted(groups.items()):
    cases=np.array([[byid[j][a] for a in 'AKERU'] for j in sorted(byid)],dtype=np.int64)
    assert cases.shape==(100,5,6,2)
    x=cases.sum(axis=2)
    idx=rng.integers(100,size=(20000,100))
    # Sum every resampled routing and all its states directly in small batches.
    boot=np.concatenate([x[k].sum(axis=1) for k in np.split(idx,40)])
    assert (boot[:,1:]>0).all()
    ratios=100*(1-boot[:,[0]]/boot[:,1:])
    for i,score in enumerate(('obj','strict')):
        row=dict(size=cell[0],family=cell[1],ms=cell[2],score=score)
        for name,draw in [('KER',ratios[:,:3,i].min(axis=1)),('KERU',ratios[:,:,i].min(axis=1)),('U',ratios[:,3,i])]:
            row[name]=dict(zip(['lo','hi','adjlo','adjhi'],map(float,np.quantile(draw,[.025,.975,.025/12,1-.025/12]))))
        allrows.append(row)
tally={f'{mode}_{n}':{a:sum(r['size']==n and r['score']==mode and r[a]['lo']>0 for r in allrows) for a in ('KER','KERU')} for mode in ('obj','strict') for n in (20,40)}
deltas=[]
with (v/'reference/endpoints.csv').open(encoding='utf-8',newline='') as f:
    rows=list(csv.DictReader(f))
ref={(key(r),r['score']):r for r in rows}
assert len(rows)==len(ref)==len(allrows)==24
for r in allrows:
    target=ref[key(r),r['score']]
    for a in ('KER','KERU','U'):
        for field in (('lo','hi') if a=='KERU' else ('lo','hi','adjlo','adjhi')):
            deltas.append(abs(r[a][field]-float(target[a+'_'+field])))
assert len(deltas)==240 and all(x < 1e-10 for x in deltas)
print(json.dumps(dict(data_sha256=hashlib.sha256(data).hexdigest(),seed=2026123013,draws=20000,verified_endpoints=len(deltas),largest_delta=max(deltas,default=None),unadjusted_pass=tally,rows=allrows),indent=2))
