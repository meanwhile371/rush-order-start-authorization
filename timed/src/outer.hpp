
struct Optimize {
    const Shop& d;
    const VI& due;
    int j,at;
    Tick begin;
    Stats& ct;
    char method;
    bool steep;
    chain::Stats stats;
    // Timed accept. A local trajectory may be perturbed, the staged incumbent never is.
    bool commit(Result& best,Result trial,const Plan& hard,LL limit){
        if(trial.cost>=best.cost)return false;
        require(liveAudit(d,trial.plan,hard,-1,j,at,due)==trial.cost,"candidate");
        // Record the time only once validation and buffer transfer are complete.
        Result previous=move(best);
        best=move(trial);
        best.stamp=micros(begin);
        if(best.stamp>=limit){best=move(previous);++ct.expired;return false;}
        return true;
    }
    void improve(const Plan& hard,Result& best,LL limit,mt19937& rng){
        int h=int(hard.size());
        if(h==int(best.plan.size())||!best.cost)return;
        Search search{d,due,hard,at,begin,ct,method,steep};
        VI fixed(d.n);
        for(auto& a:hard)++fixed[a.j];
        VI active;
        for(int t=0;t<d.n;++t)if(fixed[t]<int(d.jobs[t].size()))active.push_back(t);
        int cursor=0;
        Result work=best;
        bool restart=true;
        while(micros(begin)<limit-100&&best.cost){
            if(restart){
                search.descend(work,limit-110);
                commit(best,work,hard,limit);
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
            search.descend(work,limit-110);
            won=commit(best,work,hard,limit)||won;
            if(won){work=best;restart=true;}
        }
    }
};
