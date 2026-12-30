#pragma once
#include "closure.hpp"
namespace pw {
struct Output {
    Result base,menu,first,raw,restored;
    chain::Stats init;
    Mask mask=0,all=0;
    int window=0,conflicts=0,early=0,late=0,valid=0,elapsed=0;
    int tried=0,cut=0,changes=0,affected=0,proofFree=0,proofLock=0;
    Cost seven=0,lateSeven=-1,rawBest=-1,restoreBest=-1,backup=0;
};
struct Driver {
    const Shop& d;
    const Plan& old;
    const VI& due;
    const int j,e,f;
    const Tick begin;
    Window win;
    Output v;
    Candidate candidate;
    static constexpr LL endEarly=4950, endFirst=9950;
    Driver(const Shop& data,const Plan& p,const VI& dates,int last,int early,int first,Tick b):
        d(data),old(p),due(dates),j(last),e(early),f(first),begin(b),win(data,p,early,first){}
    void verify(const Result& r,const Plan& hard){
        require(audit(d,r.plan,hard,-1,j,f,due)==r.cost,"invalid first packet");
    }
    // Record only an already checked complete incumbent. A later failed improvement
    // cannot withdraw an earlier reservation or release a previously frozen action.
    void offer(Result& best,Result r,const Plan& hard,LL limit){
        if(r.cost>=best.cost)return;
        verify(r,hard);
        LL t=micros(begin);
        if(t>=limit){++v.cut;return;}
        r.stamp=t;
        best=move(r);
        ++v.changes;
    }
    void consider(Result r){
        v.tried++;
        auto q=certify(win,due,j,move(r));
        if(!q.mask){
            offer(v.base,move(q.valid),win.ordinaryPlan,5000);
            return;
        }
        if(!candidate.mask||make_pair(q.valid.cost,cardinality(q.mask))<
                make_pair(candidate.valid.cost,cardinality(candidate.mask))){
            candidate=move(q);
        }
    }
    bool repair(const Plan& hard,const Plan& original,int focus,LL limit,Result& r){
        if(micros(begin)>=limit)return false;
        return chain::repair(d,due,hard,original,focus,f,1,begin,limit,v.init,r);
    }
    // Search over interleavings that preserve the residual serial order.
    bool exact(const Plan& hard,Result& warm,LL limit){
        if(!warm.cost||micros(begin)>=limit)return false;
        auto q=canonical(d,warm.plan,hard);
        q.erase(remove_if(q.begin()+hard.size(),q.end(),[&](const Act& x){return x.j==j;}),q.end());
        chain::rebuild(d,q,int(hard.size()),f);
        ++v.init.invoked;
        auto before=warm.cost;
        chain::Proof proof{d,due,hard,j,f,begin,limit,v.init,warm};
        bool finished=proof.visit(q,0);
        v.init.exact+=finished;
        v.init.won+=warm.cost<before;
        return finished;
    }
    VI near(const Plan& plan){
        VI jobs;
        vector<bool> seen(d.n);
        auto finish=completion(d,plan);
        auto before=completion(d,old);
        for(auto& r:win.rows)if(!seen[r.j]){jobs.push_back(r.j);seen[r.j]=true;}
        auto harm=[&](int x){return weight(x,j)*(max(0,finish[x]-due[x])-max(0,before[x]-due[x]));};
        stable_sort(jobs.begin(),jobs.end(),[&](int x,int y){return harm(x)>harm(y);});
        return jobs;
    }
    void early(bool flexible){
        v.all=win.machines;
        v.window=int(win.rows.size());
        Menu initial=packetAt(d,old,j,f,due,begin);
        v.valid=initial.valid;
        v.base=move(initial.best);
        v.seven=v.base.cost;
        v.base.stamp=initial.us<10000?initial.us:0;
        Result r;
        if(repair(win.ordinaryPlan,old,j,endEarly,r))offer(v.base,move(r),win.ordinaryPlan,5000);
        if(flexible&&win.machines&&v.base.cost&&micros(begin)<endEarly){
            Result free;
            if(repair(win.pinned,old,j,endEarly,free)){
                consider(free);
                auto jobs=near(free.plan);
                for(int x:jobs){
                    if(micros(begin)>=endEarly)break;
                    Result step;
                    if(!repair(win.pinned,free.plan,x,endEarly,step))continue;
                    consider(step);
                    if(step.cost<free.cost)free=move(step);
                }
                // Half the remaining time is reserved for the locked comparison.
                if(micros(begin)<endEarly){
                    auto before=free.cost;
                    v.proofFree=exact(win.pinned,free,(micros(begin)+endEarly)/2);
                    if(before>free.cost)consider(move(free));
                }
            }
        }
        if(micros(begin)<endEarly){
            auto jobs=near(v.base.plan);
            for(int x:jobs){
                if(micros(begin)>=endEarly)break;
                if(repair(win.ordinaryPlan,v.base.plan,x,endEarly,r))offer(v.base,move(r),win.ordinaryPlan,5000);
            }
        }
        if(micros(begin)<endEarly){
            auto trial=v.base;
            // Leave enough time to audit and stage any chosen alternate.
            v.proofLock=exact(win.ordinaryPlan,trial,(micros(begin)+endEarly)/2);
            offer(v.base,move(trial),win.ordinaryPlan,5000);
        }
        v.first=v.base;
        if(candidate.mask){
            v.rawBest=candidate.proposal.cost;
            v.restoreBest=candidate.valid.cost;
        }
        if(candidate.mask&&candidate.valid.cost<v.base.cost&&micros(begin)<5000){
            auto hard=win.prefix(candidate.mask);
            verify(candidate.valid,hard);
            v.raw=move(candidate.proposal);
            v.restored=move(candidate.valid);
            v.first=v.restored;
            v.mask=candidate.mask;
            v.conflicts=candidate.conflicts;
            v.affected=int(win.ordinaryPlan.size()-hard.size());
        }
        v.early=int(micros(begin));
        if(v.mask&&v.early>=5000){
            v.mask=0;
            v.conflicts=v.affected=0;
            v.first=v.base;
            v.cut++;
        }
        if(v.mask)v.first.stamp=v.early;
        v.backup=v.first.cost;
    }
    void polish(){
        auto hard=win.prefix(v.mask);
        if(v.mask&&micros(begin)<endFirst){
            VI holds(d.m);
            for(int k=0;k<d.m;k++)holds[k]=int(bool(v.mask&bit(k)));
            int n=0;
            auto alt=hm::delay(d,old,e,f,holds,n);
            require(n==v.affected,"inconsistent propagation");
            auto m=packetAt(d,alt,j,f,due,begin);
            if(m.us<10000){
                v.lateSeven=m.best.cost;
                offer(v.first,move(m.best),hard,10000);
            }
        }else if(!v.mask)v.lateSeven=v.seven;
        VI fixed(d.n);
        for(const auto& x:hard)fixed[x.j]++;
        bool improved=true;
        while(improved&&v.first.cost&&micros(begin)<endFirst){
            improved=false;
            auto ends=completion(d,v.first.plan);
            VI ids;
            for(int x=0;x<d.n;x++)if(fixed[x]<int(d.jobs[x].size()))ids.push_back(x);
            auto rank=[&](int x){return weight(x,j)*max(0,ends[x]-due[x]);};
            stable_sort(ids.begin(),ids.end(),[&](int x,int y){return rank(x)>rank(y);});
            for(int x:ids){
                if(micros(begin)>=endFirst)break;
                Result post;
                if(!repair(hard,v.first.plan,x,endFirst,post))continue;
                Cost was=v.first.cost;
                offer(v.first,move(post),hard,10000);
                if(v.first.cost<was)improved=true;
            }
        }
        if(micros(begin)<endFirst&&v.first.cost){
            Result trial=v.first;
            exact(hard,trial,endFirst);
            offer(v.first,move(trial),hard,10000);
        }
        v.elapsed=int(micros(begin));
        v.late=v.elapsed>=10000;
        require(v.first.stamp>=0&&v.first.stamp<10000,"late stored packet");
        require(v.first.cost<=v.backup&&v.backup<=v.base.cost,"packet not monotone");
        if(v.mask)require(v.early<5000&&v.backup<v.base.cost,"unnecessary or late reservation");
    }
};
Output make(const Shop& d,const Plan& old,const VI& due,int j,int e,int f,bool p,Tick start){
    Driver driver(d,old,due,j,e,f,start);
    driver.early(p);
    driver.polish();
    return move(driver.v);
}
}
