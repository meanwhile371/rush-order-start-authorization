#pragma once
#include "engine5.hpp"
#include "special5.hpp"

namespace frame5 {
using namespace dyn;
struct Meter {
    online::Stats common;
    Op kernel;
    chain::Stats job;
};
template<Obj G> Cost checked(const Shop& d,const VI& due,const Plan& p,const Plan& hard,int at){
    auto t=liveAudit(d,p,hard,-1,d.n-1,at,due);
    if constexpr(G==TWT)return t;
    else return obj<G>(d,due,p);
}

template<Obj G,bool SD> struct Optim {
    const Shop& d;
    const VI& due;
    const Plan& hard;
    int at;
    Tick begin;
    Meter& ct;
    Scratch& scratch;
    char method;
    bool useChain;
    bool commit(Result& best,Result trial,LL limit){
        if(trial.cost>=best.cost)return false;
        require(checked<G>(d,due,trial.plan,hard,at)==trial.cost,"candidate");
        Result previous=move(best);
        best=move(trial);
        best.stamp=micros(begin);
        if(best.stamp>=limit){best=move(previous);++ct.common.expired;return false;}
        return true;
    }
    void descend(Result& best,LL limit){
        if(!best.cost||micros(begin)>=limit)return;
        Plan p=canonical(d,best.plan,hard);
        int h=int(hard.size());
        chain::rebuild(d,p,h,at);
        Cost val=obj<G>(d,due,p);
        require(val<=best.cost,"compact");
        bool changed=val<best.cost;
        while(val&&micros(begin)<limit){
            Scan<G,SD> scan(d,due,p,h,at,scratch,ct.kernel,method);
            Insert step=scan.choose({},begin,limit);
            require(scan.base==val,"pricing state");
            if(!step.x)break;
            require(step.cost<val,"progress");
            auto& y=p[step.x-1];
            ++ct.common.repaired;
            ct.common.ordinaryMoves+=y.j<ordinary;
            ct.common.crossMachine+=step.k!=y.k;
            auto y1=scratch.pm[step.x];
            ct.common.internal+=y.j<ordinary&&y1>h&&p[y1-1].end==y.start&&step.k!=y.k;
            p=scan.apply(step);
            val=step.cost;changed=true;
        }
        if(changed){
            require(checked<G>(d,due,p,hard,at)==val,"applied");
            LL done=micros(begin);
            if(done<limit+30)best={move(p),val,done,-1};
        }
    }
    void improve(Result& best,LL limit,mt19937& rng){
        int h=int(hard.size());
        if(h==int(best.plan.size())||!best.cost)return;
        VI active;
        if(useChain){
            VI fixed(d.n);
            for(auto& a:hard)++fixed[a.j];
            for(int t=0;t<d.n;++t)if(fixed[t]<int(d.jobs[t].size()))active.push_back(t);
        }
        int cursor=0;
        Result work=best;
        bool restart=true;
        while(micros(begin)<limit-100&&best.cost){
            if(restart){
                descend(work,limit-110);
                commit(best,work,limit);
                if(micros(begin)>=limit-100||!best.cost)break;
                if(useChain){
                    auto finish=completion(d,best.plan);
                    auto rank=[&](int t){return wt<G>(t)*fun<G>(finish[t],dueDate<G>(due,t));};
                    stable_sort(active.begin(),active.end(),[&](int a,int b){return rank(a)>rank(b);});
                }
                cursor=0;restart=false;
            }
            if(cursor<min(6,int(active.size()))){
                Result trial;
                int t=active[cursor++];
                if(full5::Single<G>::repair(d,due,hard,best.plan,t,at,1,begin,limit-90,ct.job,trial)&&
                   commit(best,move(trial),limit)){
                    work=best;restart=true;++ct.common.chainWins;
                }
                continue;
            }
            Plan p=canonical(d,best.plan,hard);
            int count=1+int(rng()%3);
            for(int i=0;i<count;++i){
                int index=h+int(rng()%(p.size()-h)),lo=index,hi=index;
                Act a=p[index];
                while(lo>h&&p[lo-1].j!=a.j)--lo;
                while(hi+1<int(p.size())&&p[hi+1].j!=a.j)++hi;
                const auto& opts=d.opts[d.jobs[a.j][a.o]];
                a.k=opts[rng()%opts.size()].first;
                int pos=lo+int(rng()%(hi-lo+1));
                p.erase(p.begin()+index);p.insert(p.begin()+pos,a);
            }
            chain::rebuild(d,p,h,at);
            Cost val=obj<G>(d,due,p);
            work={move(p),val,0,-1};
            ++ct.common.escapes;
            bool won=commit(best,work,limit);
            descend(work,limit-110);
            won=commit(best,work,limit)||won;
            if(won){work=best;restart=true;}
        }
    }
};
template<Obj G,bool SD> Trace play(const Shop& d,const VI& due,int f,const Result& front,
            int seed,char method,bool useChain,int ms,Meter& ct,Scratch& scratch){
    Tick start=Clock::now();
    Trace z;
    z.history.reserve(9);
    z.history.push_back({f,0,0,front});
    if constexpr(G!=TWT)z.history[0].dispatch.cost=obj<G>(d,due,front.plan);
    mt19937 rng(seed);
    auto& count=ct.common;
    for(int slot=1;slot<=8;++slot){
        int limit=ms*125*slot,cut=f+online::delta(slot);
        if(micros(start)>=limit){++count.skipped;continue;}
        Result best=z.history.back().dispatch;
        if(!best.cost){count.zero=9-slot;break;}
        ++count.visited;
        Plan hard=fixedAt(d,best.plan,cut);
        Optim<G,SD> opt{d,due,hard,cut,start,ct,scratch,method,useChain};
        opt.improve(best,limit-50,rng);
        if(best.cost<z.history.back().dispatch.cost){
            LL ready=best.stamp;
            require(ready<limit-50&&ready>=limit-ms*125,"budget");
            z.history.push_back({cut,0,int(hard.size()),move(best),ready});
            ++count.staged;
        }
        if(micros(start)>=limit)++count.overrun;
        if(slot<8)while(micros(start)<limit){}
    }
    z.elapsed=micros(start);
    require(count.visited+count.skipped+count.zero==8,"slots");
    auto& op=ct.kernel;
    count.rounds=op.rounds;count.dom=op.candidates;count.scanned=op.scanned;
    count.gaps=op.probes;count.evals=op.price;count.upper=op.pruned;
    count.proved=op.cert;count.expires=op.interrupted;
    count.kSkip=op.skip;count.kRepair=op.patch;count.lb=op.bounds;
    require(op.moves==count.repaired&&op.rounds==op.moves+op.interrupted+op.cert,"moves");
    return z;
}
template<Obj G> Trace run(const Shop& d,const VI& due,int f,const Result& first,int seed,char method,char variant,
                        bool sd,int ms,Meter& ct,Scratch& space){
    if(variant=='V'){
        require(!sd&&G==TWT&&d.n<=48&&d.m<=16,"legacy");
        return online::play(d,due,f,d.n-1,first,seed,method,false,ms,ct.common);
    }
    require(variant=='H'||variant=='L',"outer");
    if(sd)return play<G,true>(d,due,f,first,seed,method,variant=='H',ms,ct,space);
    return play<G,false>(d,due,f,first,seed,method,variant=='H',ms,ct,space);
}
template<Obj G> Cost regular(const Shop& d,const Plan& p,const VI& due){
    VI end=completion(d,p);
    Cost reg=0;
    for(int j=0;j<ordinary;++j)reg+=fun<G>(end[j],dueDate<G>(due,j));
    return reg;
}
}
