#pragma once
#include "check.hpp"
namespace stream12 {
using namespace dyn;using frame5::checked;using frame5::Meter;
template<Obj G,bool SD,bool Quick> struct Opt {
    const Shop& d;
    const VI& due;
    const Plan& hard;
    int at;
    Tick begin;
    Meter& ct;
    Scratch& scratch;
    char method;
    bool useChain;
    function<void(const Plan&,Cost)> send;
    bool commit(Result& best,Result trial,LL limit){
        if(trial.cost>=best.cost)return false;
        require(checked<G>(d,due,trial.plan,hard,at)==trial.cost,"candidate");
        send(trial.plan,trial.cost);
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
        if(changed)send(p,val);
        while(val&&micros(begin)<limit){
            typename conditional<Quick,fold10::Core<G,SD>,dyn::Scan<G,SD>>::type scan(d,due,p,h,at,scratch,ct.kernel,method);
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
            val=step.cost;changed=true;send(p,val);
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
}
