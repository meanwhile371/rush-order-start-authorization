#pragma once
#include "relocate.hpp"
namespace cr {
struct Optimize {
    const Shop& d;
    const VI& due;
    int j,at;
    Tick begin;
    Counters& ct;
    chain::Stats stats;
    // Timed accept. A local trajectory may be perturbed, the staged incumbent never is.
    bool commit(Result& best,Result trial,const Plan& hard,LL limit){
        if(trial.cost>=best.cost)return false;
        require(liveAudit(d,trial.plan,hard,-1,j,at,due)==trial.cost,"candidate");
        trial.stamp=micros(begin);
        if(trial.stamp>=limit)return false;
        best=move(trial);
        return true;
    }
    void improve(const Plan& hard,Result& best,LL limit,mt19937& rng){
        int h=int(hard.size());
        if(h==int(best.plan.size())||!best.cost)return;
        Search search{d,due,hard,at,begin,ct};
        VI fixed(d.n);
        for(auto& a:hard)++fixed[a.j];
        VI active;
        for(int t=0;t<d.n;++t)if(fixed[t]<int(d.jobs[t].size()))active.push_back(t);
        int cursor=0;
        Result work=best;
        bool restart=true;
        while(micros(begin)<limit-100&&best.cost){
            if(restart){
                if(mode!='H')search.descend(work,limit-110);
                commit(best,work,hard,limit);
                if(mode=='S')break;
                if(micros(begin)>=limit-100||!best.cost)break;
                auto finish=completion(d,best.plan);
                auto rank=[&](int t){return weight(t,j)*max(0,finish[t]-due[t]);};
                stable_sort(active.begin(),active.end(),[&](int a,int b){return rank(a)>rank(b);});
                cursor=0;
                restart=false;
            }
            if(cursor<min(6,int(active.size()))){
                Result trial;
                int t=active[cursor++];
                if(chain::repair(d,due,hard,best.plan,t,at,1,begin,limit-90,stats,trial)&&
                   commit(best,move(trial),hard,limit)){
                    work=best;restart=true;++ct.chainWins;
                }
                continue;
            }
            // Kick within the operation's job interval, resample one eligible machine.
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
            Cost val=twt(due,completion(d,p),j);
            work={move(p),val,0,-1};
            ++ct.escapes;
            bool won=commit(best,work,hard,limit);
            if(mode!='H')search.descend(work,limit-110);
            won=commit(best,work,hard,limit)||won;
            if(won){work=best;restart=true;}
        }
    }
};
struct Initial {
    pw::Mask mask=0;
    Result base,backup,first;
    LL early=0,elapsed=0,mark=0;
    int fallback=0;
    Cost alt=-1;
    Counters count;
};
Initial front(const Shop& d,const VI& due,const Plan& prior,int j,int e,int f,bool allow,bool novel,int seed){
    Tick begin=Clock::now();
    Initial out;
    pw::Driver driver(d,prior,due,j,e,f,begin);
    const auto& win=driver.win;
    if(!novel){
        driver.early(allow);
        auto& r=driver.v;
        out.backup=r.first;
        out.mark=r.early;
        driver.polish();
        out.mask=r.mask;
        out.base=move(r.base);
        out.first=move(r.first);
        out.early=r.early;
        out.elapsed=r.elapsed;
        out.alt=r.restoreBest;
    }else{
        auto init=packetAt(d,prior,j,f,due,begin);
        out.base=move(init.best);
        out.base.stamp=init.us<10000?init.us:0;
        mt19937 gen(seed+1907);
        Optimize opt{d,due,j,f,begin,out.count,{}};
        Result repaired;
        if(driver.repair(win.ordinaryPlan,prior,j,2350,repaired))
            opt.commit(out.base,move(repaired),win.ordinaryPlan,4700);
        Result alt;
        pw::Mask chosen=0;
        if(allow&&win.machines&&out.base.cost&&micros(begin)<2850){
            Result free;
            if(driver.repair(win.pinned,prior,j,3000,free)){
                auto candidate=pw::certify(win,due,j,move(free));
                if(candidate.mask){
                    chosen=candidate.mask;
                    alt=move(candidate.valid);
                }else opt.commit(out.base,move(candidate.valid),win.ordinaryPlan,4700);
            }
        }
        if(chosen){
            auto hard=win.prefix(chosen);
            LL share=(micros(begin)+4770)/2;
            opt.improve(hard,alt,share,gen);
            out.alt=alt.cost;
            opt.improve(win.ordinaryPlan,out.base,4770,gen);
            if(alt.cost<out.base.cost&&micros(begin)<4850){
                require(audit(d,alt.plan,hard,-1,j,f,due)==alt.cost,"held packet");
                out.backup=move(alt);
                out.mark=micros(begin);
                if(out.mark<5000){out.mask=chosen;out.backup.stamp=out.mark;}
            }
        }else opt.improve(win.ordinaryPlan,out.base,4770,gen);
        if(!out.mask)out.backup=out.base;
        out.early=micros(begin);
        out.first=out.backup;
        auto frozen=win.prefix(out.mask);
        opt.improve(frozen,out.first,9910,gen);
        out.elapsed=micros(begin);
    }
    // A zero stamp is the legacy sentinel for a menu which missed 10 ms.
    if(!out.first.stamp&&out.elapsed>=10000){
        require(!out.mask,"no staged hold");
        auto guard=schedule(d,prior,-1,j,f,due,rules()[0]);
        guard=canonical(d,guard,win.ordinaryPlan);
        out.first={guard,audit(d,guard,win.ordinaryPlan,-1,j,f,due),0,-1};
        out.backup=out.base=out.first;
        out.fallback=1;
    }
    require(!out.mask||(allow&&out.mark<5000&&out.backup.cost<out.base.cost),"late hold");
    require(out.first.cost<=out.backup.cost&&out.first.stamp<10000,"menu rollback");
    auto hard=win.prefix(out.mask);
    require(audit(d,out.first.plan,hard,-1,j,f,due)==out.first.cost,"first delivery");
    return out;
}
Trace tail(const Shop& d,const VI& due,int f,int j,const Result& first,int seed,Counters& count){
    Tick start=Clock::now();
    Trace z;
    z.history.reserve(9);
    z.history.push_back({f,0,0,first});
    mt19937 rng(seed);
    for(int slot=1;slot<=8;++slot){
        int limit=5000*slot,cut=f+5*slot+2;
        if(micros(start)>=limit)continue;
        Result best=z.history.back().dispatch;
        if(!best.cost)break;
        Plan hard=fixedAt(d,best.plan,cut);
        Optimize opt{d,due,j,cut,start,count,{}};
        opt.improve(hard,best,limit-50,rng);
        if(best.cost<z.history.back().dispatch.cost){
            require(best.stamp<limit,"timing");
            LL t=best.stamp;
            z.history.push_back({cut,0,int(hard.size()),move(best),t});
        }
        if(slot<8)while(micros(start)<limit){}
    }
    z.elapsed=micros(start);
    return z;
}
}
