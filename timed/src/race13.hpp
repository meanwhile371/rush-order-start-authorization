#pragma once
#include "rank13.hpp"
namespace race13 {
using namespace hold10;
// Stage keys before commitment, before first delivery and for the remainder of the wave.
inline char frontKey(char arm){return arm=='B'||arm=='C'?'X':arm;}
inline char preKey(char arm){
    if(arm=='Y')return 'I';
    if(arm=='Z')return 'G';
    return frontKey(arm);
}
inline char earlyEngine(char pk){return pk=='I'||pk=='G'?pk:'K';}
inline char packetEngine(char fk){return fk=='I'||fk=='G'?fk:'K';}
inline char backend(char arm){return arm=='B'?'I':arm=='C'?'G':packetEngine(arm);}
struct Branch {
    Mask mask=0;
    Plan hard;
    Result init,best;
    Price price;
    int checked=0,pruned=0,turn=-1;
    LL lbtime=0,begin=0,limit=0,stop=0,moves=0,rounds=0;
    Cost against=-1;
    mt19937 rng;
    Branch(Mask m,Plan h,Result x,int seed):mask(m),hard(move(h)),init(move(x)),best(init),rng(seed){}
};
struct Pre{
    int id=-1,requested=0,selected=0,expired=0;
    LL stamp=0,elapsed=0,seedTime=0,priceTime=0;
    vector<Branch> a;
};
struct First {
    cr::Initial z;
    int id=-1,pre=-1,reused=0;
    LL moves=0,rounds=0;
};
struct Select {
    const Shop& d;const VI& due;const Plan& old;
    int j,e,f,seed;Space& mem;
    void stages(Pre& pre,char kind){
        cr::mode='R';Tick start=Clock::now();
        bool race=kind!='R';
        char engine=earlyEngine(kind);
        Solver common{d,due,old,j,e,f,seed,'K',mem};
        pw::Driver driver(d,old,due,j,e,f,start);
        auto& win=driver.win;
        auto pool=packetAt(d,old,j,f,due,start);
        Result q=move(pool.best);q.stamp=pool.us<10000?pool.us:0;
        Result r;
        if(driver.repair(win.ordinaryPlan,old,j,1900,r))
            common.save(q,move(r),win.ordinaryPlan,start,1900);
        auto& a=pre.a;
        a.reserve(d.m+1);a.emplace_back(0,win.ordinaryPlan,move(q),seed);
        vector<pair<int,int>> choices;
        for(auto [m,p]:d.opts[d.jobs[j][0]])if(win.machines&pw::bit(m))choices.emplace_back(p,m);
        sort(choices.begin(),choices.end());
        pre.requested=int(choices.size());
        Cost ub=a[0].init.cost;
        LL seedLimit=race?2500:4800;
        for(auto [duration,m]:choices){
            if(!a[0].init.stamp||!ub||micros(start)>=seedLimit)break;
            auto mask=pw::bit(m);
            Plan hard=win.prefix(mask),s=canonical(d,old,hard);
            Act head{j,0,m,-1,-1,-1,-1,f,f+duration};
            s.insert(s.begin()+hard.size(),head);hard.push_back(head);
            chain::rebuild(d,s,int(hard.size()),f);
            Result offer;
            if(d.jobs[j].size()==1){
                offer.cost=dyn::obj<TWT>(d,due,s);offer.plan=move(s);
            }else if(!full5::Single<TWT>::repair(d,due,hard,s,j,f,1,start,seedLimit,driver.v.init,offer))break;
            hard.pop_back();
            require(liveAudit(d,offer.plan,hard,-1,j,f,due)==offer.cost,"initial hold");
            if(!race&&offer.cost>=ub)continue;
            a.emplace_back(mask,move(hard),move(offer),seed);
            LL done=micros(start);
            if(done>=(race?seedLimit:4950)){a.pop_back();break;}
            a.back().init.stamp=a.back().best.stamp=done;
            ub=min(ub,a.back().init.cost);
        }
        pre.seedTime=micros(start);
        int n=int(a.size());
        if(race&&n>1&&ub){
            Assign engine0(d);
            for(auto& b:a){
                LL begin=micros(start);
                if(begin>=3200)break;
                b.price=engine0.run(due,b.hard,f,start,3200);
                b.lbtime=micros(start)-begin;b.checked=1;
                require(b.price.lb<=b.init.cost,"bad lower bound");
            }
            pre.priceTime=micros(start)-pre.seedTime;
            // One round. Recompute the number of surviving turns after each signed improvement.
            int offset=seed%n;
            for(int step=0;step<n;++step){
                Branch& b=a[(step+offset)%n];
                b.against=ub;b.turn=step;
                if(b.price.lb>=ub){b.pruned=1;continue;}
                int left=0;
                for(int t=step;t<n;t++)left+=a[(t+offset)%n].price.lb<ub;
                LL begin=micros(start);if(begin>=4800)continue;
                b.begin=begin;
                b.limit=begin+(4800-begin)/left;
                frame5::Meter ct;
                frame5::Optim<TWT,false> opt{d,due,b.hard,f,start,ct,mem.kernel,engine,true};
                if(b.limit>begin+120)opt.improve(b.best,b.limit,b.rng);
                b.moves=ct.kernel.moves;b.rounds=ct.kernel.rounds;
                if(b.best.cost<b.init.cost){
                    require(b.best.stamp>=begin&&b.best.stamp<b.limit,"slice signature");
                    ub=min(ub,b.best.cost);
                }
                b.stop=micros(start);
            }
        }
        int pick=0;
        for(int t=1;t<n;++t)if(a[t].best.cost<a[pick].best.cost)pick=t;
        require(a[pick].best.cost==ub,"race result");
        pre.selected=pick;
        LL signedAt=micros(start);
        if(pick&&race&&signedAt>=5000){
            pre.expired=1;pre.selected=0;
        }else if(pick)pre.stamp=race?signedAt:a[pick].best.stamp;
        pre.elapsed=micros(start);
    }
    void finish(const Pre& pre,First& out,char fk){
        Tick tic=Clock::now()-chrono::microseconds(pre.elapsed);
        auto& winner=pre.a[pre.selected];
        auto& z=out.z;
        z.base=pre.a[0].best;z.backup=winner.best;z.first=z.backup;
        z.mask=winner.mask;z.early=pre.elapsed;z.mark=pre.stamp;
        if(micros(tic)<9850&&z.first.cost&&z.first.stamp>0){
            auto gen=winner.rng;
            frame5::Meter ct;
            frame5::Optim<TWT,false> opt{d,due,winner.hard,f,tic,ct,mem.kernel,packetEngine(fk),true};
            opt.improve(z.first,9950,gen);
            out.moves=ct.kernel.moves;out.rounds=ct.kernel.rounds;
        }
        z.elapsed=micros(tic);
        if(!z.first.stamp&&z.elapsed>=10000)Solver{d,due,old,j,e,f,seed,'K',mem}.fallback(z);
        require(z.elapsed>=z.early&&z.first.stamp<10000&&z.first.cost<=z.backup.cost,"finish");
        require(!z.mask||(z.mark<5000&&z.backup.stamp<5000&&z.backup.cost<z.base.cost),"hold");
    }
};
}
