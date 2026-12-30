"""Native kernels, receipt replay, and CP-SAT control for the timed study."""
import ctypes as ct
import ctypes as t
import gc, hashlib, itertools, json, math, random, time, zlib
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import ortools
from ortools.sat.python import cp_model as cp

if not __debug__:
    raise RuntimeError("Do not disable assertions")
if ortools.__version__ != '9.15.6755':
    raise RuntimeError("This source release targets OR-Tools 9.15.6755")
OUT=Path(__file__).resolve().parent/'build'
B=OUT.parent.parent
R=OUT
clock=time.perf_counter_ns
@dataclass
class Shop:
    jobs:list
    old:dict
    due:list
    weights:list
    m:int
    def ops(self):
        return [(j,i) for j,job in enumerate(self.jobs) for i in range(len(job))]

def prefix(d,e,f,H,extra=0):
    # Replay the actual old dispatches. Direct control always covers the whole machine.
    assert 0<=e<=f and not (H and extra)
    stop_jobs=set();stop_machines=set();r={}
    for u,(m,s,t) in sorted(d.old.items(),key=lambda x:x[1][1]):
        if s>=f+extra:break
        if s>=e and ((H>>m)&1 or u[0] in stop_jobs or m in stop_machines):
            stop_jobs.add(u[0]);stop_machines.add(m)
        else:r[u]=(m,s,t)
    return r

def loss(d,p):
    v=[max(0,p[j,len(job)-1][2]-d.due[j])*d.weights[j] for j,job in enumerate(d.jobs)]
    return sum(v),sum(v[:-1]),v[-1]

def audit(d,p,P,f,extra=False):
    if set(p)!=set(d.ops()):return False
    if any(p[u]!=a for u,a in P.items()):return False
    mm=[[] for _ in range(d.m)];b=[f]*d.m
    if extra:
        for m,s,t in P.values():b[m]=max(b[m],t)
    for (j,i),(m,s,t) in p.items():
        if m not in d.jobs[j][i] or s<0 or t-s!=d.jobs[j][i][m]:return False
        if (j,i) not in P and s<b[m]:return False
        if i and s<p[j,i-1][2]:return False
        mm[m].append((s,t))
    for z in mm:
        z.sort()
        if any(a[1]>b[0] for a,b in zip(z,z[1:])):return False
    return True

def packed(p):
    return [list(u)+list(p[u]) for u in sorted(p)]
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def read(info):
    p=B/info['file'];assert sha(p)==info['sha']
    A=iter(map(int,p.read_bytes().split()))
    n,m,s,l=(next(A) for _ in range(4))
    def row():return [next(A) for _ in range(next(A))]
    assert (n,m,s)==(info['n'],info['m'],0) and row()==list(range(n))
    route=[row() for j in range(n)]
    assert sorted(u for z in route for u in z)==list(range(l))
    opt=[{next(A):next(A) for k in range(next(A))} for i in range(l)]
    assert list(A)==[0,0] and all(y and all(0<=a<m and b>0 for a,b in y.items()) for y in opt)
    return [[opt[i] for i in z] for z in route]

def initial(info):
    jobs=read(info);n=len(jobs);m=info['m']
    avail=[0]*m;job=[0]*n;step=[0]*n;old={}
    while any(step[j]<len(q) for j,q in enumerate(jobs)):
        t,p,s,j,k=min((max(avail[k],job[j])+p,p,max(avail[k],job[j]),j,k) for j,q in enumerate(jobs)
                       if step[j]<len(q) for k,p in q[step[j]].items())
        old[j,step[j]]=k,s,t;avail[k]=job[j]=t;step[j]+=1
    assert audit(Shop(jobs,old,job,[1]*n,m),old,{},0)
    u=int(hashlib.sha256(('MF04.20261229.'+info['group']).encode('ascii')).hexdigest(),16)%n
    return jobs,old,job,u

def hard(d,e,f,h,op=False):
    if not op:return prefix(d,e,f,h)
    return {u:v for u,v in d.old.items() if v[1]<f and not (v[1]>=e and v[2]>f and (h>>v[0])&1)}

def unpack(p):return {(j,i):(m,s,t) for j,i,m,s,t in p}
def micros(t0):return (clock()-t0)//1000

def load_dll():
    mod=t.CDLL(str(R/'wall.dll'))
    ptr=t.POINTER(t.c_int);i=t.c_int
    mod.open_case.argtypes=[t.c_char_p,ptr,i,i,i,i,ptr];mod.open_case.restype=i
    mod.policy.argtypes=[i,i,i,i,ptr,i,ptr];mod.policy.restype=i
    return mod

def array(P):
    out=[]
    for (j,i),(m,s,c) in sorted(P.items(),key=lambda x:(x[1][1],x[0])):out.extend((j,i,m,s,c))
    return (t.c_int*len(out))(*out)

def native(d,size,mode,seed,budget,h=0,p=None):
    data=array(p) if p is not None else (t.c_int*(5*size))()
    meta=(t.c_int*4)()
    z=dll.policy(mode,seed,int(max(0,budget)),h,data,size,meta)
    assert z in (0,1),('native',mode,z,len(d.jobs),h)
    if not z:return None
    result={(data[i],data[i+1]):(data[i+2],data[i+3],data[i+4]) for i in range(0,size*5,5)}
    return meta[1],result,meta[0],meta[2],meta[3]

def fallback(d,f):
    p=d.old.copy();j=len(d.jobs)-1;t=max(f,max(w for k,s,w in p.values()))
    for i,modes in enumerate(d.jobs[j]):
        w,m=min((b,k) for k,b in modes.items());p[j,i]=m,t,t+w;t+=w
    return p

dll=load_dll()
class oldnative:
    dll=dll

def sign(x):return hashlib.sha256(json.dumps(x,separators=(',',':'),sort_keys=True).encode()).hexdigest()

@dataclass
class Win:
    e:int
    f:int
    w:list
    edges:list
    x:list
    left:dict
    conflict:list

def window(d,e,f):
    w=sorted((u for u,(m,s,t) in d.old.items() if e<=s<f),key=lambda u:d.old[u][1::-1])
    edges=[];mj={};mm={};left={};x=[]
    for u in w:
        m,s,t=d.old[u]
        if m in mm:edges.append((mm[m],u))
        if u[0] in mj:edges.append((mj[u[0]],u))
        left[u]=d.old[mm[m]][1]+1 if m in mm else e
        mm[m]=mj[u[0]]=u
        if t>f:x.append(u)
    conflict=[(u,v) for u,v in combinations(x,2) if d.old[u][1]<left[v]]
    return Win(e,f,w,edges,x,left,conflict)

def accepts(w,mode,off):
    if mode=='F':
        return off<=set(w.w) and all(u not in off or v in off for u,v in w.edges)
    if not off<=set(w.x):return False
    if mode=='M':return all(u not in off or v in off for u,v in zip(w.x,w.x[1:]))
    if mode=='G':return not any(u in off and v in off for u,v in w.conflict)
    return mode=='R'

def cert(d,w,mode,p):
    off={u for u in w.w if p[u][1]>=w.f}
    assert accepts(w,mode,off)
    fixed={u:v for u,v in d.old.items() if v[1]<w.f and u not in off}
    assert audit(d,p,fixed,w.f)
    return loss(d,p),off

def build(d,w,mode,plan):
    # A revoked predecessor blocks all of its successors. In the full
    # formulation any closed set is attainable by ordering its minimal members.
    (cost,_,_),off=cert(d,w,mode,plan)
    z=cp.CpModel();f=w.f
    h={u:z.new_bool_var('') for u in (w.w if mode=='F' else w.x)}
    if mode=='F':
        for u,v in w.edges:z.add(h[u]<=h[v])
    if mode=='M':
        for u,v in zip(w.x,w.x[1:]):z.add(h[u]<=h[v])
    if mode=='G':
        for u,v in w.conflict:z.add(h[u]+h[v]<=1)
    fixed={u:v for u,v in d.old.items() if v[1]<f and u not in h}
    horizon=max(f,max(t for _,_,t in plan.values()),max(t for _,_,t in d.old.values()))+sum(max(t.values()) for job in d.jobs for t in job)
    use=[[] for _ in range(d.m)];A={};B0={};Y={};fees=[]
    free=[0]*d.m
    for m,s,t in fixed.values():free[m]=max(free[m],t)
    for j,job in enumerate(d.jobs):
        prev=0
        for i,opt in enumerate(job):
            u=j,i
            if u in fixed:prev=fixed[u][2];continue
            r=d.old[u][1] if u in h else f
            a=A[u]=z.new_int_var(r,horizon,'')
            b=B0[u]=z.new_int_var(r,horizon,'')
            z.add(a>=prev);prev=b
            Y[u]={};dur=[]
            for m,l in opt.items():
                x=Y[u][m]=z.new_bool_var('');dur.append(l*x)
                z.add(a>=free[m]).only_enforce_if(x)
                use[m].append(z.new_optional_interval_var(a,l,b,x,''))
                z.add_hint(x,int(plan[u][0]==m))
            z.add_exactly_one(list(Y[u].values()));z.add(b==a+sum(dur))
            if u in h:
                m,s,t=d.old[u];c=h[u]
                z.add(a==s).only_enforce_if(~c);z.add(Y[u][m]==1).only_enforce_if(~c)
                z.add(a>=f).only_enforce_if(c)
            z.add_hint(a,plan[u][1]);z.add_hint(b,plan[u][2])
        tc=z.new_int_var(0,cost//d.weights[j],'')
        z.add(tc>=prev-d.due[j]);fees.append(tc*d.weights[j])
        z.add_hint(tc,max(0,plan[j,len(job)-1][2]-d.due[j]))
    for tasks in use:
        if tasks:z.add_no_overlap(tasks)
    for u,c in h.items():z.add_hint(c,int(u in off))
    z.add(sum(fees)<=cost);z.minimize(sum(fees))
    return z,(A,B0,Y,fixed)

def decode(so,data):
    A,B0,Y,fixed=data;p=dict(fixed)
    for u,modes in Y.items():
        m=next(k for k,x in modes.items() if so.value(x))
        p[u]=(m,so.value(A[u]),so.value(B0[u]))
    return p
def replay(d,e,f,p,mode):
    assert len(p)==sum(map(len,d.jobs))
    past={u for u,v in p.items() if v[1]<f}
    assert all(u in d.old and p[u]==d.old[u] for u in past)
    assert all(u in past for u,(_,s,t) in d.old.items() if s<e)
    off={u for u,(_,s,t) in d.old.items() if e<=s<f and u not in past}
    cross=sorted((u for u,(m,s,t) in d.old.items() if e<=s<f<t),key=lambda u:(d.old[u][1],d.old[u][0]))
    if mode!='F':assert off.issubset(cross)
    if mode=='M':assert off==set(cross[len(cross)-len(off):])
    timers=[f]*d.m
    for u in off:
        m,s,t=d.old[u];timers[m]=min(timers[m],s)
    if mode=='G' and off:
        early=min(timers)
        timers=[early if q<f else f for q in timers]
    stopped=set();picked=set();done=set()
    for u,(m,s,t) in sorted(d.old.items(),key=lambda z:z[1][1]):
        if s>=f:continue
        j,i=u
        if s>=timers[m] or m in stopped or i and (j,i-1) not in done:
            stopped.add(m);picked.add(u)
        else:done.add(u)
    assert picked==off and done==past
    occ=[[] for _ in range(d.m)];cost=[]
    for j,tasks in enumerate(d.jobs):
        last=0
        for i,proc in enumerate(tasks):
            k,s,t=p[j,i]
            assert all(type(z)==int for z in (k,s,t)) and s>=last and k in proc and s+proc[k]==t
            occ[k].append((s,t));last=t
        cost.append(max(0,last-d.due[j])*d.weights[j])
    for r in occ:
        r.sort()
        for a,b in zip(r,r[1:]):assert a[1]<=b[0]
    return [sum(cost),sum(cost[:-1]),cost[-1]],timers
def simple_lower(d,f):
    return max(0,f+sum(min(s.values()) for s in d.jobs[-1])-d.due[-1])*d.weights[-1]

class Timed:
    def now(self):return micros(self.start)
    def solved(self):
        t=self.now()
        if self.proof is None and self.lb==self.y[0] and t<self.cap:
            self.proof=['lower',t,self.lb]
        return self.proof is not None
    def stage(self,kind,until):
        t=self.now();log=dict(kind=kind,until=until,begin=t,status='NO_TIME',calls=0,ub=self.y[0])
        self.stages.append(log)
        if t>=until-150:return
        z,info=build(self.d,self.w,kind,self.p)
        log.update(setup=self.now()-t,variables=len(z.proto.variables))
        if self.now()>=until-800:return
        so=cp.CpSolver();so.parameters.num_search_workers=1;so.parameters.random_seed=self.seed
        owner=self;tag=kind+str(len(self.stages))
        class Accept(cp.CpSolverSolutionCallback):
            def on_solution_callback(self):
                log['calls']+=1
                if owner.now()>=until:
                    owner.rejected+=1;self.stop_search();return
                if int(round(self.objective_value))>=owner.y[0]:return
                p=decode(self,info)
                owner.improve(p,kind,tag,until)
                if owner.now()>=until:self.stop_search()
        left=until-self.now()
        if left<800:return
        so.parameters.max_time_in_seconds=(left-450)/1e6
        stat=so.solve(z,Accept())
        assert stat in (cp.UNKNOWN,cp.FEASIBLE,cp.OPTIMAL),so.status_name(stat)
        bnd=math.ceil(so.best_objective_bound-1e-6)
        val=None if stat==cp.UNKNOWN else round(so.objective_value)
        done=self.now()
        log.update(status=so.status_name(stat),returned=done,lower=bnd,value=val,branches=so.num_branches,after=self.y[0])
        # Only an unrestricted certificate observed in the allotted phase counts.
        if done<until and kind in ('R','F'):
            assert bnd<=self.y[0]
            if bnd==self.y[0] and self.now()<until:
                self.proof=[tag,done,bnd]
SKEY='price mask stamp entry tried flips updates late firstprice firstmask firstend rounds deleted probes prices moves patch escapes chainWins possible'.split()

def open_case(v,d,e,f):
    jobs=d.jobs;total=sum(map(len,jobs));n=len(jobs);cursor=0
    parts=[n,d.m,0,total,n,*range(n)]
    for row in jobs:
        parts.extend([len(row),*range(cursor,cursor+len(row))]);cursor+=len(row)
    for row in jobs:
        for op in row:
            parts.append(len(op))
            for m,p in op.items():parts.extend((m,p))
    parts.extend([0,0]);raw=' '.join(map(str,parts)).encode()
    a=v.open10(raw,array(d.old),len(d.old),e,f,(ct.c_int*n)(*d.due))
    assert a==total,v.failure10()
    return total
ARMS='AKERUN'

BASESEED=2026123013

def generate_state(k,info,width,rho):
    jobs,p,due,previous=initial(info);n=len(jobs)
    t=1+int(hashlib.sha256(('MF12.20261230.'+k).encode()).hexdigest(),16)%(n-1)
    urgent=(previous+t)%n
    assert urgent!=previous
    work=sum(c-s for m,s,c in p.values());cnt=len(p)
    a=(6*max(due)+5)//10
    e=a+max(1,(work+5*cnt)//(10*cnt))
    f=e+max(1,(work*width+2*cnt)//(4*cnt))
    dd=a+(sum(min(op.values()) for op in jobs[urgent])*rho+1)//2
    return Shop(jobs+[jobs[urgent]],p,due+[dd],[1]*n+[8],info['m']),a,e,f,urgent

def load_input(v,k,info,width,rho):
    d,a,e,f,urgent=generate_state(k,info,width,rho)
    size=oldnative.dll.open_case((B/info['file']).read_bytes(),array(d.old),len(d.old),urgent,e,f,(ct.c_int*len(d.due))(*d.due))
    assert size==open_case(v,d,e,f)==sum(map(len,d.jobs))
    return d,a,e,f,urgent,size

i32=ct.c_int;i64=ct.c_longlong;pt=ct.POINTER(i32)

NOTIFY=ct.CFUNCTYPE(i32,pt,i32,i32,i32)

def library12(name):
    v=ct.CDLL(str(OUT/(name+'.dll')))
    v.open10.argtypes=[ct.c_char_p,pt,i32,i32,i32,pt];v.open10.restype=i32
    v.failure10.restype=ct.c_char_p;v.time10.restype=i64
    v.search12.argtypes=[i32,pt,i32,i64,i64,i32,i32,ct.POINTER(i64),i64,NOTIFY];v.search12.restype=i32
    a=clock();b=v.time10();c=clock();assert a<=b<=c
    return v

def codes(w):return {m:('N' if not w.x and m!='R' else m) for m in ARMS}

def limit(cap):return cap-min(2000,cap//10)

def packet(y,times,p):
    s=json.dumps([list(y),times,packed(p)],separators=(',',':'))
    return hashlib.sha256(s.encode('ascii')).hexdigest(),s

def decode_receipt(item):
    assert hashlib.sha256(item['packet'].encode('ascii')).hexdigest()==item['hash']
    y,tt,p=json.loads(item['packet']);assert len(p)==len(unpack(p))
    return y,tt,unpack(p)

class Receiver(Timed):
    def __init__(self,d,e,f,size,seed,cap):
        self.start=clock()
        self.ledger=[];self.rejected=0;self.fault=None;self.proof=None;self.stages=[]
        self.seed=seed;self.d=d;self.cap=cap;self.aim=limit(cap);self.w=window(d,e,f);self.alias=codes(self.w)
        self.lb=simple_lower(d,f)
        # Standing rule is simulated and checked even when it remains the only usable plan.
        self.p=fallback(d,f);self.y=list(loss(d,self.p));assert audit(d,self.p,hard(d,e,f,0),f)
        self.initial_cost=self.y[0];self.sig=0;self.mask=0;self.source='append'
        self.app_stamp=self.now()
        x=native(d,size,0,seed,1000000,0)
        assert x and x[0]==0 and x[2]==loss(d,x[1])[0]
        self.init=x[2];self.initial=x[1]
        if self.init<=self.y[0]:self.improve(x[1],'R','insert',cap,self.init,0)
        self.init_stamp=self.now();self.base=self.y[0]
    def improve(self,p,kind,tag,deadline,expected=None,mask=None):
        start=self.now()
        if start>=self.cap:self.rejected+=1;return False
        y,tt=replay(self.d,self.w.e,self.w.f,p,'R')
        assert expected is None or expected==y[0]
        bits=sum(1<<m for m,t in enumerate(tt) if t<self.w.f)
        assert mask is None or mask==bits
        if y[0]>self.y[0] or (tag!='insert' and y[0]==self.y[0]):return False
        assert y[0]>=self.lb
        h,raw=packet(y,tt,p)
        rec=dict(source=tag,begin=start,hash=h,packet=raw,stamp=0)
        self.ledger.append(rec)
        end=rec['stamp']=self.now()
        if end>=self.cap:
            self.ledger.pop();self.rejected+=1;return False
        self.sig=end;self.mask=bits;self.p=p;self.y=y;self.source=tag
        return True
    def post(self,data,size,cost,mask):
        # Synchronous callback from the native solver. Copy whole input before
        # returning an acknowledgement. No temporary C++ references survive.
        try:
            if self.now()>=self.cap:self.rejected+=1;return 0
            raw=data[:size*5]
            p={(raw[j],raw[j+1]):(raw[j+2],raw[j+3],raw[j+4]) for j in range(0,len(raw),5)}
            assert len(p)==size and cost<self.y[0]
            return int(self.improve(p,'R','native',self.cap,cost,mask))
        except BaseException as err:
            self.fault=err;return -1
    def solve(self,v,m):
        info={}
        if not self.solved() and self.now()<self.aim:
            if m=='R':self.stage('R',self.aim)
            else:
                a=array(self.p);z=(ct.c_longlong*20)();cb=NOTIFY(self.post)
                n=v.search12(ord(m),a,len(self.p),self.start,self.aim,self.seed,self.y[0],z,self.cap,cb)
                if self.fault is not None:raise self.fault
                assert n==len(self.p),v.failure10()
                info=dict(zip(SKEY,z))
                assert info['price']==self.y[0] and info['mask']==self.mask
                assert info['updates']==sum(r['source']=='native' for r in self.ledger)
        self.solved();self.compute_end=self.now()
        # All individual receipt bytes and digests already in Python. No input
        # copying, conversion, calendar building or serialization remains.
        return dict(m=m,codes=self.alias,proof=self.proof,lb=self.lb,stages=self.stages,stats=info,app=self.initial_cost,app_us=self.app_stamp,
                    init=self.init,init_us=self.init_stamp,base=self.base,rejected=self.rejected,events=self.ledger,
                    y=self.y,mask=self.mask,source=self.source,ack=self.sig,compute_end=self.compute_end)

def deliver(v,d,e,f,n,seed,cap,m):
    obj=Receiver(d,e,f,n,seed,cap)
    r=obj.solve(v,m)
    r['returned']=obj.now()
    # Used only to check equality of starting solutions across methods.
    r['initial_sha']=sign(packed(obj.initial))
    return r

def check(d,e,f,cap,q):
    m=q['m'];fees=q['app'];t=0;who='append';bits=0
    assert q['app_us']<=q['init_us']<=q['compute_end']<=q['returned']
    assert q['lb']==simple_lower(d,f)
    base=q['app'];first=0
    for ix,r in enumerate(q['events']):
        y,tt,p=decode_receipt(r);tag=r['source']
        assert t<=r['begin']<=r['stamp']<cap
        assert (y,tt)==replay(d,e,f,p,'R')
        assert y[0]>=q['lb']
        bits=sum(1<<k for k,s in enumerate(tt) if s<f)
        if tag=='insert':
            assert ix==0 and y[0]==q['init']<=fees and not bits and r['stamp']<=q['init_us']
            base=y[0];first=1
        else:
            assert r['begin']>=q['init_us'] and y[0]<fees
            if m=='R':assert tag=='R1'
            else:assert tag=='native'
        if m=='N':assert not bits
        t=r['stamp'];fees=y[0];who=tag
    assert (fees,t,bits,who,base)==(q['y'][0],q['ack'],q['mask'],q['source'],q['base'])
    assert 0<=t<cap and t<=q['compute_end']
    if q['events']:assert q['y']==json.loads(q['events'][-1]['packet'])[0]
    else:assert q['y']==list(loss(d,fallback(d,f)))
    if q['init_us']<cap and q['init']<=q['app']:assert first
    if q['stats']:
        info=q['stats']
        assert m!='R' and info['entry']>=q['init_us'] and info['price']==fees
        assert (info['mask'],info['updates'])==(bits,len(q['events'])-first)
        if m=='K':assert info['firstmask']==bits
        if m in 'AU':assert info['tried']<=1
        assert info['firstprice']>=fees and info['firstprice']<=base
    for st in q['stages']:
        assert m=='R' and st['kind']=='R' and st['until']==limit(cap)
        if 'lower' in st:assert st['lower']<=fees and st['returned']<=q['compute_end']
    if q['proof']:
        tag,pt,bd=q['proof'];assert t<=pt<cap and fees==bd
        if tag=='lower':assert bd==q['lb']
        else:
            assert m=='R' and tag=='R1' and len(q['stages'])==1
            st=q['stages'][0];assert st['returned']==pt<limit(cap) and st['lower']==fees
def pin(core):
    f=ct.WinDLL('kernel32',use_last_error=True)
    f.GetCurrentProcess.restype=ct.c_void_p
    f.SetProcessAffinityMask.argtypes=[ct.c_void_p,ct.c_size_t]
    f.SetPriorityClass.argtypes=[ct.c_void_p,ct.c_ulong]
    me=f.GetCurrentProcess()
    assert f.SetPriorityClass(me,0x4000) and f.SetProcessAffinityMask(me,1<<core)
    assert f.GetCurrentProcessorNumber()==core
    return f
def combinations12(seq):
    states=list(itertools.product((1,4,8),(2,3)))
    random.Random(BASESEED+seq).shuffle(states)
    for width,rho in states:
        seed=121577+seq*59+width*4+rho
        budgets=[10000,50000,200000]
        random.Random(529+seed).shuffle(budgets)
        runs=[]
        for cap in budgets:
            order=list(ARMS)
            random.Random(seed+cap).shuffle(order)
            runs.append((cap,order))
        yield width,rho,seed,runs

def trial(v,d,e,f,n,seed,cap,order):
    code=codes(window(d,e,f));items={}
    for m in order:
        if code[m]!=m:continue
        gc.disable()
        try:q=deliver(v,d,e,f,n,seed,cap,m)
        finally:gc.enable()
        items[m]=q;check(d,e,f,cap,q)
        assert q['codes']==code and q['m']==m
    assert len({r['initial_sha'] for r in items.values()})==1
    best=min(r['y'][0] for r in items.values())
    assert all(r['y'][0]==best for r in items.values() if r['proof'])
    return items

def writezip(path,info):
    blob=zlib.compress(json.dumps(info,separators=(',',':')).encode(),1)
    temp=path.with_suffix('.working')
    with temp.open('xb') as f:f.write(blob)
    temp.rename(path)

def readzip(p):return json.loads(zlib.decompress(p.read_bytes()))
def physical(d,e,f):
    # Independent direct formulation for the reduced no-setup model.
    # No window graph or search code. Each old launch before f must
    # be retained unless its own command cancels a permitted crossing.
    n=len(d.jobs)-1
    pre={a:v for a,v in d.old.items() if v[1]<f}
    xs={m:(u,s) for u,(m,s,b) in pre.items() if e<=s and b>f}
    assert len(xs)==sum(e<=s<f<b for m,s,b in d.old.values())
    avail=sum(1<<m for m in xs)
    jobs=d.jobs;due=d.due
    assert d.weights==[1]*n+[8] and d.m==10
    count=sum(map(len,jobs))
    def validate(tt,p):
        assert len(p)==count and len(tt)==d.m
        denied=set();mask=0
        for m,c in enumerate(tt):
            assert type(c)==int and e<=c<=f
            if c<f:
                u,s=xs[m];assert c==s
                denied.add(u);mask|=1<<m
        occ=[[] for _ in tt];late=[]
        for j,row in enumerate(jobs):
            t=0
            for i,modes in enumerate(row):
                u=j,i;act=p[u];k,s,b=act
                assert type(k)==type(s)==type(b)==int and s>=t and b==s+modes[k] and b>s
                if u in pre and u not in denied:
                    assert act==pre[u] and s<tt[k]
                else:assert s>=f
                occ[k].append((s,b));t=b
            late.append(max(t-due[j],0))
        for mach in occ:
            t=0
            for a,b in sorted(mach):assert a>=t;t=b
        normal=sum(late[:n]);urgent=late[n]*8
        return [normal+urgent,normal,urgent],mask
    return validate,avail,len(pre)-sum(v[1]<e for v in pre.values())

def verify_inputs(k,d,a,e,f,u,width,rho):
    n=len(d.jobs)-1;old=d.old;work=sum(t-s for _,s,t in old.values())
    assert d.due[:-1]==[old[j,len(tasks)-1][2] for j,tasks in enumerate(d.jobs[:-1])]
    def nearest(v):return math.floor(v+Fraction(1,2))
    assert a==nearest(Fraction(3*max(d.due[:-1]),5))
    assert e==a+max(1,nearest(Fraction(work,10*len(old))))
    assert f==e+max(1,nearest(Fraction(work*width,4*len(old))))
    digest=lambda t:int.from_bytes(hashlib.sha256((t+k).encode()).digest(),'big')
    prev=digest('MF04.20261229.')%n
    assert (u-prev)%n==digest('MF12.20261230.')%(n-1)+1 and prev!=u
    l=sum(min(m.values()) for m in d.jobs[u])
    assert d.jobs[u]==d.jobs[n] and d.due[n]==a+math.ceil(l*rho/2)
    return l
