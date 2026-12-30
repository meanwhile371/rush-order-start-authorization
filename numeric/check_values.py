"""Check paired cost summaries in the local review extract. Does not call any solver.
Requires Python 3.11+, NumPy. Run python check_values.py. Tables are written to checks/.
"""
from pathlib import Path
from collections import Counter,defaultdict
import numpy as np
import csv,json,hashlib
root=Path(__file__).resolve().parent
d=root/'data'; dst=root/'checks';dst.mkdir(exist_ok=True)
def read(n):
    with (d/(n+'.csv')).open(encoding='utf8',newline='') as f:
        return list(csv.DictReader(f))
def save(n,rows):
    with (dst/(n+'.csv')).open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        w.writeheader(); w.writerows(rows)
def test(a,b):
    np.testing.assert_allclose(a,b,atol=1e-10,rtol=1e-11)
def compare(row,names,values):
    test([float(row[n]) for n in names],values)
def bootstrap(samples,rng):
    n=len(samples)
    choose=rng.integers(n,size=(20000,n))
    return np.vstack([np.sum(samples[idx],axis=1) for idx in np.array_split(choose,100)])
def interval(y):return np.quantile(y,[.025,.975])
def stats(x,y,rx,ry):
    p=100*(1-y/x)
    lo,hi=interval(100*(1-ry/rx))
    return p,lo,hi
def check_exact():
    v=read('exact_values');assert len(v)==1392
    assert len({r['routing'] for r in v})==232 and len({r['group'] for r in v})==212
    assert len({(r['routing'],r['window'],r['due_factor']) for r in v})==len(v)
    tags=['CONT','STBY','BSTR','IMM','COM','APP']
    cols=tags+['best_CONT_STBY','GLOB']
    hist=Counter()
    for r in v:
        for a in tags:r[a]=int(r[a])
        n,w,x,i,t,b=[r[a] for a in tags]
        r['best_CONT_STBY']=min(n,w);r['GLOB']=g=min(n,x)
        assert x<=w and b<=t<=i<=min(n,w) and 0<=g-b<=int(r['bound'])==int(r['weight'])*int(r['duration'])
        if int(r['crossing'])<=1:assert g==b
        hist.update({'APP_beats_GLOB':int(g>b),'APP_beats_COM':int(t>b),'APP_beats_both':int(min(t,g)>b),
                     'zero_certificate':int(r['bound']=='0'),'COM_beats_GLOB':int(t<g),'GLOB_beats_COM':int(t>g)})
    assert [hist[k] for k in ('APP_beats_GLOB','APP_beats_COM','APP_beats_both','zero_certificate')]==[206,10,5,768]
    rng=np.random.Generator(np.random.PCG64(2026123012))
    rights={r['window']:r for r in read('rights')};tab=[];levels=[]
    for win in ('All','0.25','1','2'):
        focus=[r for r in v if win=='All' or float(r['window'])==float(win)]
        g=defaultdict(list)
        for r in focus:g[int(r['group'])].append([r[k] for k in cols])
        mat=np.array([np.mean(g[j],axis=0) for j in sorted(g)])
        means=dict(zip(cols,mat.mean(axis=0)))
        levels.append(dict(window=win,groups=len(g),states=len(focus),**means))
        bs=dict(zip(cols,bootstrap(mat,rng).T))
        for x,y in [('CONT','APP'),('STBY','APP'),('BSTR','APP'),('IMM','APP'),('COM','APP'),('best_CONT_STBY','APP'),('GLOB','APP'),('GLOB','COM'),('CONT','COM'),('CONT','IMM')]:
            p,l,h=stats(means[x],means[y],bs[x],bs[y])
            wins=sum(r[x]>r[y] for r in focus)
            losses=sum(r[x]<r[y] for r in focus)
            tab.append(dict(window=win,base=x,new=y,pct=p,lo=l,hi=h,wins=wins,ties=len(focus)-wins-losses,losses=losses))
            if (x,y)==('GLOB','APP'):compare(rights[win],['pt','lo','hi','win','n','groups'],[p,l,h,wins,len(focus),len(g)])
        if win=='All':
            hist['GLOB_share_vs_CONT_pct']=100*(means['CONT']-means['GLOB'])/(means['CONT']-means['APP'])
            hist['COM_share_pct']=100*(means['GLOB']-means['COM'])/(means['GLOB']-means['APP'])
            hist['COM_share_vs_CONT_pct']=100*(means['CONT']-means['COM'])/(means['CONT']-means['APP'])
    save('exact_means',levels);save('exact_contrasts',tab)
    return dict(hist)
def cell(r):return int(r['size']),r['family'],int(r['ms'])
def check_timed():
    rec=read('timed_values');assert len(rec)==43200
    assert len({r['group'] for r in rec})==400
    cells=defaultdict(dict)
    timers=Counter()
    for r in rec:
        key=(int(r['group']),float(r['window']),float(r['due_factor']),r['arm'])
        c=cells[cell(r)];assert key not in c;c[key]=r
        if r['source_arm']==r['arm']:
            timers.update({'executions':1,'packets':int(r['packets']),'late':int(r['late']),'changed':int(r['receipt']!=r['strict']),'append':int(r['append'])})
            if int(r['append']):assert r['ms']=='10'
        else:timers['reused']+=1
        assert int(r['receipt'])==int(r['regular'])+int(r['rush'])
        assert int(r['strict'])==int(r['strict_regular'])+int(r['strict_rush'])
    assert timers==Counter(executions=38592,packets=389813,late=2275,changed=639,append=17,reused=4608)
    assert len(cells)==12
    mean={(cell(x),x['score']):x for x in read('mean_costs')}
    joint={(cell(x),x['score']):x for x in read('deadlines')}
    paired={(cell(x),x['score'],x['opponent']):x for x in read('paired_checks')}
    rng=np.random.Generator(np.random.PCG64(2026123013))
    arms='AKERUN'
    modes=['receipt','strict','regular','rush','strict_regular','strict_rush']
    main=[];pair=[];comp=[];tally=Counter()
    for k,g in sorted(cells.items()):
        ids=sorted(set(i[0] for i in g))
        assert len(ids)==100 and len(g)==3600
        for j,r in g.items():
            if r['source_arm']!=r['arm']:
                y=g[j[:3]+(r['source_arm'],)]
                assert r['source_arm']=='N' and r['arm'] in 'AKEU'
                assert all(r[s]==y[s] for s in modes)
        # Sum the six states within each routing, then resample whole routings.
        X=np.array([[[sum(int(g[j,w,h,a][s]) for w in (.25,1.,2.) for h in (1.,1.5)) for a in arms] for s in modes] for j in ids],dtype=np.int64)
        bs=bootstrap(X,rng)
        avg=X.sum(axis=0)/600
        for m,sc in enumerate(['obj','strict']):
            base={'size':k[0],'family':k[1],'ms':k[2],'score':sc}
            compare(mean[k,sc],arms,avg[m])
            assert (bs[:,m,1:]>0).all()
            rates=100*(1-avg[m,0]/avg[m,1:])
            draws=100*(1-bs[:,m,[0]]/bs[:,m,1:])
            worst=np.min(rates[:3])
            l,h,al,ah=np.quantile(np.min(draws[:,:3],axis=1),[.025,.975,.025/12,1-.025/12])
            compare(joint[k,sc],['worst','lo','hi'],[worst,l,h])
            main.append(dict(**base,minimum=worst,lo=l,hi=h,adjusted_lo=al,adjusted_hi=ah))
            tally[f'{sc}_{k[0]}_passed']+=int(l>0)
            tally[f'{sc}_{k[0]}_adjusted']+=int(al>0)
            for i,a in enumerate(arms[1:]):
                l,h=interval(draws[:,i])
                dv=avg[2+2*m:4+2*m,0]-avg[2+2*m:4+2*m,i+1]
                compare(paired[k,sc,a],['pt','lo','hi','delta_normal','delta_urgent'],[rates[i],l,h,*dv])
                test(sum(dv),avg[m,0]-avg[m,i+1])
                pair.append(dict(**base,against=a,pct=rates[i],lo=l,hi=h,change_regular=dv[0],change_rush=dv[1]))
                for z,component in enumerate(['regular','rush']):
                    r=2+2*m+z
                    a1,a2=interval((bs[:,r,0]-bs[:,r,i+1])/600)
                    comp.append(dict(**base,against=a,component=component,A=avg[r,0],reference=avg[r,i+1],A_minus_reference=dv[z],lo=a1,hi=a2))
    assert [tally[x] for x in ['obj_20_passed','obj_40_passed','strict_20_passed','strict_40_passed']]==[5,4,4,3]
    save('joint',main);save('single',pair);save('components',comp)
    return dict(timers,**tally)
def check_linkage():
    """Public provenance, per-instance state counts and extra diagnostics."""
    files=read('sources')
    assert len(files)==len({(p['repository'],p['path']) for p in files})==632
    assert len({(p['study'],p['routing']) for p in files})==632
    domains={'wrqccc/FJSP-DRL':'2cf81b13f5044451e78cf780f8fb3e7eeac054c1',
             'dmorill/FJSSP_SDST_Instances':'0f42653bbf16dcc3220980c8b3fdd3b8f64ba1e6'}
    for r in files:
        assert 0<=int(r['rush_copy_zero_based'])<int(r['jobs'])
        assert domains[r['repository']]==r['commit'] and len(bytes.fromhex(r['raw_sha256']))==32
        assert not r['path'].startswith('/') and '..' not in r['path'].split('/')
    e={r['routing']:r for r in files if r['study']=='exact'}
    t={r['group']:r for r in files if r['study']=='timed'}
    assert len(e)==232 and len(t)==400
    assert Counter(r['family'] for r in e.values())==Counter(S1=100,S2=100,HE=10,HR=10,HV=10,M=2)
    assert len({(r['group'],r['rush_copy_zero_based']) for r in e.values()})==212
    exact=read('exact_values')
    for r in exact:
        y=e[r['routing']]
        assert r['family']==y['family'] and r['group']==y['group']
        assert 0<=int(r['menu'])<=int(r['crossing'])
        if int(r['menu'])<=1:assert int(r['COM'])==int(r['APP'])
    assert set(Counter(r['routing'] for r in exact).values())=={6}
    menu=Counter(int(r['menu']) for r in exact)
    assert menu==Counter({0:428,1:812,2:148,3:4})
    samples=read('timed_values');cells=defaultdict(lambda:defaultdict(dict))
    reviewed=set();tot=Counter();rng=np.random.Generator(np.random.PCG64(2026123013))
    for r in samples:
        y=t[r['group']];g=int(r['group'])
        assert y['jobs']==r['size'] and y['family']==r['family']
        cells[cell(r)][g,float(r['window']),float(r['due_factor'])][r['arm']]=r
        if int(r['inspected']):reviewed.add(g)
        if r['arm']==r['source_arm']:
            assert int(r['late'])==(int(r['returned_us'])>=1000*int(r['ms']))
            assert int(r['signed_us'])<1000*int(r['ms'])
            assert int(r['append'])==(int(r['packets'])==0)
            assert int(r['strict'])==int(r['baseline'] if int(r['late']) else r['receipt'])
            tot['search_improvements']+=int(r['improved'])
            tot['late_R']+=int(r['late'])*(r['arm']=='R')
    assert len(reviewed)==2 and tot['search_improvements']==351238 and tot['late_R']==1610
    saved=[];drop=[];pressure=[];ratios=[]
    for k,block in sorted(cells.items()):
        def minimum(keys):
            cost={a:sum(int(block[q][a]['receipt']) for q in keys) for a in 'AKER'}
            return min(100*(1-cost['A']/cost[a]) for a in 'KER' if cost[a]>0)
        dataset=dict(size=k[0],family=k[1],ms=k[2])
        clean=[q for q,x in block.items() if all(r['append']=='0' for r in x.values())]
        same=[q for q,x in block.items() if int(x['A']['crossing']) and all(x['A'][a]==x['U'][a] for a in ['first_cost','first_mask','baseline'])]
        tot['no_cross']+=sum(int(x['A']['crossing'])==0 for x in block.values())
        sm={a:sum(int(block[q][a]['rounds']) for q in same) for a in 'AU'}
        ratio=sm['A']/sm['U']
        if k[2]>10:ratios.append(ratio)
        saved.append(dict(**dataset,without_append=minimum(clean),omitted=len(block)-len(clean),matched=len(same),A_rounds=sm['A'],U_rounds=sm['U'],ratio=ratio))
        group_keys=defaultdict(list)
        for q in block:
            if q[0] not in reviewed:group_keys[q[0]].append(q)
        X=np.array([[[sum(int(block[q][a][s]) for q in group_keys[g]) for a in 'AKER'] for s in ['receipt','strict']] for g in sorted(group_keys)],dtype=np.int64)
        bs=bootstrap(X,rng)
        for m,sc in enumerate(['obj','strict']):
            rate=np.min(100*(1-bs[:,m,[0]]/bs[:,m,1:]),axis=1)
            l,h=interval(rate)
            drop.append(dict(**dataset,groups=len(group_keys),score=sc,lo=l,hi=h))
            tot['without_two_'+sc+'_'+str(k[0])]+=int(l>0)
        for w in (.25,1.,2.):
            for due in (1.,1.5):
                keys=[q for q in block if q[1:]==(w,due)]
                cross=sum(int(block[q]['A']['crossing'])>0 for q in keys)
                assert len(keys)==100
                if all(sum(int(block[q][a]['receipt']) for q in keys) for a in 'KER'):
                    pressure.append(dict(**dataset,window=w,due_factor=due,eligible=cross,minimum=minimum(keys)))
                else:pressure.append(dict(**dataset,window=w,due_factor=due,eligible=cross,minimum=''))
    assert [tot['without_two_'+sc+'_'+str(n)] for sc in ['obj','strict'] for n in (20,40)]==[5,4,4,3]
    assert tot['no_cross']==1152
    assert (round(min(ratios),2),round(max(ratios),2))==(1.26,1.58)
    save('diagnostics',saved);save('short_windows',pressure);save('without_two',drop)
    return dict(public_files=len(files),menu=dict(menu),min_scan_ratio=min(ratios),max_scan_ratio=max(ratios),**tot)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O to enable assertions.')
    result={'exact':check_exact(),'timed':check_timed(),'diagnostics':check_linkage()}
    result['sha256']={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(d.iterdir()) if p.is_file()}
    (dst/'verified.json').write_text(json.dumps(result,indent=2)+'\n','utf8')
    print('PASS: exact and timed values, bootstrap intervals, component costs and counts.')
    print(result['exact'],result['timed'])
