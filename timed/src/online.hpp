#pragma once
#include "order.hpp"
#include "dispatch.hpp"
#include <new>
namespace online {
using cr::Insert;
struct Stats : cr::Counters {
    LL expires=0,expired=0,complete=0,staged=0,visited=0,skipped=0,overrun=0,zero=0;
    LL kSkip=0,kRepair=0,lb=0;
    void emit(ostream& os)const{
        print(os);
        for(LL t:{expires,expired,complete,staged,visited,skipped,overrun,zero,kSkip,kRepair,lb})os<<','<<t;
    }
};
inline bool inTime(LL timestamp,int budget,int slot){
    return timestamp>=0 && timestamp<LL(budget)*125*slot;
}
inline int delta(int slot){return 5*slot+2;}
struct Step {
    Insert move;
    Plan p;
    bool whole;
};
// All iterations use the same storage, cleared by constructors. R retains
// its original vector allocations. One state, one kernel, one worker.
alignas(32) inline unsigned char arena[sizeof(cone::Bounds)];
template<char M> __declspec(noinline) Step scan(const Shop& d,const VI& due,const Plan& p,
          int h,int at,Cost val,Tick start,LL limit,Stats& count,bool steep){
    using G=conditional_t<M=='R',cr::Graph,conditional_t<M=='G',cone::Bounds,cone::Engine>>;
    static_assert(sizeof(G)<=sizeof(arena)&&alignof(G)<=32);
    cr::mode=M=='R'?'C':M;
    G& g=*new(arena) G(d,due,p,h,at);
    require(val==g.base,"start cost");
    VI ids=g.priority();
    ++count.rounds;count.mutableOps+=g.N-h;count.dom+=ids.size();
    if(!ids.empty()){
        if constexpr(M=='G')g.buildG();
        if constexpr(M=='K')g.buildK();
        if constexpr(M=='I')g.prepare(false);
    }
    Insert best;best.cost=val;
    bool whole=true;
    for(int x:ids){
        if(micros(start)>=limit){whole=false;++count.expires;break;}
        if constexpr(M=='K')g.local(x,best);
        if constexpr(M=='G')g.filtering(x,best);
        if constexpr(M=='I')g.incremental(x,best);
        if constexpr(M=='R')g.template visit<false>(x,best,count,[](auto){});
        if(best.cost<val&&!steep){whole=x==ids.back();break;}
    }
    if constexpr(M!='R'){
        auto& z=g.op;
        count.scanned+=z.scanned+z.skipped;count.kSkip+=z.skipped;
        count.gaps+=z.legalProbes;count.evals+=M=='K'?z.exact:z.checks;
        count.upper+=z.dropped+z.skipped;count.kRepair+=z.repairs;count.lb+=z.lower;
    }
    count.complete+=whole;
    Plan next;
    if(best.x){
        auto& y=p[best.x-1];
        ++count.repaired;count.ordinaryMoves+=(y.j<ordinary);
        count.crossMachine+=best.k!=y.k;
        count.internal+=(y.j<ordinary&&g.pm[best.x]>h&&p[g.pm[best.x]-1].end==y.start&&best.k!=y.k);
        next=g.apply(best);
    }else if(whole)++count.proved;
    g.~G();
    return {best,move(next),whole};
}
inline Step nextStep(char method,const Shop& d,const VI& due,const Plan& p,int h,int at,
                         Cost val,Tick start,LL limit,Stats& count,bool steep){
    switch(method){
        case 'K':return scan<'K'>(d,due,p,h,at,val,start,limit,count,steep);
        case 'R':return scan<'R'>(d,due,p,h,at,val,start,limit,count,steep);
        case 'G':return scan<'G'>(d,due,p,h,at,val,start,limit,count,steep);
        case 'I':return scan<'I'>(d,due,p,h,at,val,start,limit,count,steep);
        default:throw runtime_error("unknown");
    }
}
struct Search {
    const Shop& d;
    const VI& due;
    const Plan& hard;
    int at;
    Tick start;
    Stats& count;
    char method;
    bool steep;
    bool descend(Result& best,LL limit){
        if(!best.cost||micros(start)>=limit)return false;
        Plan p=canonical(d,best.plan,hard);
        int h=int(hard.size());
        chain::rebuild(d,p,h,at);
        Cost val=twt(due,completion(d,p),d.n-1);
        require(val<=best.cost,"compact");
        bool changed=val<best.cost;
        while(val&&micros(start)<limit){
            auto s=nextStep(method,d,due,p,h,at,val,start,limit,count,steep);
            if(!s.move.x)break;
            p=move(s.p);val=s.move.cost;changed=true;
        }
        if(changed){
            require(liveAudit(d,p,hard,-1,d.n-1,at,due)==val,"graph");
            LL t=micros(start);
            if(t<limit+30){best={move(p),val,t,-1};return true;}
        }
        return false;
    }
};
#include "outer.hpp"
Trace play(const Shop& d,const VI& due,int f,int j,const Result& first,int seed,
           char method,bool steep,int ms,Stats& count){
    Tick start=Clock::now();
    Trace z;
    z.history.reserve(9);
    z.history.push_back({f,0,0,first});
    mt19937 rng(seed);
    for(int slot=1;slot<=8;++slot){
        int limit=ms*125*slot,cut=f+delta(slot);
        if(micros(start)>=limit){++count.skipped;continue;}
        Result best=z.history.back().dispatch;
        if(!best.cost){count.zero=9-slot;break;}
        ++count.visited;
        Plan hard=fixedAt(d,best.plan,cut);
        Optimize opt{d,due,j,cut,start,count,method,steep,{}};
        opt.improve(hard,best,limit-50,rng);
        if(best.cost<z.history.back().dispatch.cost){
            // Staged buffer. Timer sends the last valid incumbent at the boundary.
            LL ready=best.stamp;
            require(inTime(ready,ms,slot)&&ready>=limit-ms*125,"time");
            z.history.push_back({cut,0,int(hard.size()),move(best),ready});
            ++count.staged;
        }
        if(micros(start)>=limit)++count.overrun;
        if(slot<8)while(micros(start)<limit){}
    }
    z.elapsed=micros(start);
    require(count.visited+count.skipped+count.zero==8,"slots");
    return z;
}
}
