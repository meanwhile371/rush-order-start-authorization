#define main previous_multi_main
#include "multi.cpp"
#undef main
#include "moves.hpp"
#include "heads.hpp"

Menu packetAt(const Shop& d,const Plan& prev,int j,int fp,const VI& due,Tick tic,bool offline=false){
    Menu m;
    m.hard=fixedAt(d,prev,fp);
    auto reserve=canonical(d,schedule(d,prev,-1,j,fp,due,rules()[0]),m.hard);
    auto reserveCost=audit(d,reserve,m.hard,-1,j,fp,due);
    m.best={move(reserve),reserveCost,0,-1};
    auto base=canonical(d,prev,m.hard);
    sort(base.begin()+m.hard.size(),base.end(),[](auto& a,auto& b){
        return tie(a.start,a.end,a.j)<tie(b.start,b.end,b.j);
    });
    VI seq;
    for(int i=int(m.hard.size());i<int(base.size());i++)seq.push_back(base[i].j);
    for(int at:{0,int(seq.size()/2),int(seq.size())})for(int penalty:{0,2}){
        auto jobs=seq;
        jobs.insert(jobs.begin()+at,d.jobs[j].size(),j);
        auto trial=priorityPlan(d,m.hard,fp,jobs,penalty);
        auto val=audit(d,trial,m.hard,-1,j,fp,due);
        auto when=micros(tic);
        if(offline||when<10000){
            ++m.valid;
            if(val<m.best.cost)m.best={move(trial),val,when,-2};
        }
    }
    m.us=micros(tic);
    if(!offline&&m.us>=10000){
        auto p=canonical(d,schedule(d,prev,-1,j,fp,due,rules()[0]),m.hard);
        m.best={move(p),reserveCost,0,-1};
    }
    return m;
}


struct Moment{
    int cutoff,attempt,locked;
    Result dispatch;
    LL ready=0;
    int repaired=0;
};
struct Trace{
    vector<Moment> history;
    chain::Stats stats;
    LL attempts=0,elapsed=0,expired=0;
};
void consume(VI& order,VI remove){
    int next=0;
    for(int j:order){
        if(remove[j])remove[j]--;
        else order[next++]=j;
    }
    order.resize(next);
    require(accumulate(remove.begin(),remove.end(),0)==0,"prefix removal");
}

// mode 0 G, 1 D, 2 C, 3 R, 4 B5
Trace solve(const Shop& d,const VI& due,int f,int rush,const Result& packet,int seed,int lag,int mode,bool tabu,int method,int unit){
    Tick begin=Clock::now();
    mt19937 rng(seed);
    Trace out;
    chain::OperatorChoice mix;
    mt19937 extra(seed+2026);
    out.history.reserve(96);
    out.history.push_back({f,0,0,packet});
    VI ord,bestOrder;
    Plan hard;
    Cost incumbent=packet.cost;
    int it=0,cutoff=f;
    array<pair<int,int>,7> memory;
    memory.fill({-1,-1});
    bool stream=mode==0;
    VI limits;
    if(mode==0)limits={40000};
    if(mode==1)limits={5000,40000};
    if(mode==2||mode==3)for(int i=1;i<=8;i++)limits.push_back(i*5000);
    if(mode==4)limits={5000};
    auto synchronize=[&](int c,bool reset){
        auto& published=out.history.back().dispatch;
        auto fresh=fixedAt(d,published.plan,c);
        if(reset){
            auto plan=canonical(d,published.plan,fresh);
            sort(plan.begin()+fresh.size(),plan.end(),[](auto& x,auto& y){
                return tie(x.start,x.end,x.j)<tie(y.start,y.end,y.j);
            });
            ord.clear();
            for(size_t i=fresh.size();i<plan.size();i++)ord.push_back(plan[i].j);
            bestOrder=ord;
            incumbent=published.cost;
            it=0;
            memory.fill({-1,-1});
        }else{
            VI remove(d.n);
            for(auto& x:fresh)remove[x.j]++;
            for(auto& x:hard)remove[x.j]--;
            require(*min_element(remove.begin(),remove.end())>=0,"withdrawal");
            consume(ord,remove);consume(bestOrder,remove);
        }
        hard.swap(fresh);cutoff=c;
    };
    for(int limit:limits){
        int first=stream?f+lag/1000+1:f+unit*((limit+lag+999)/1000);
        synchronize(first,limit==limits[0]||mode==3);
        size_t old=out.history.size();
        auto test=[&](const VI& seq,int penalty){
            auto trial=priorityPlan(d,hard,cutoff,seq,penalty);
            auto val=twt(due,completion(d,trial),rush);
            out.attempts++;
            if(val<out.history.back().dispatch.cost){
                require(val==liveAudit(d,trial,hard,-1,rush,cutoff,due),"candidate audit");
                VI next=seq;
                out.history.push_back({cutoff,int(out.attempts),int(hard.size()),{move(trial),val,0,-1}});
                LL when=micros(begin);
                if((!stream||when+lag<(cutoff-f)*1000LL)&&when<limit){
                    auto& z=out.history.back();
                    z.dispatch.stamp=stream?when:limit-1;
                    z.ready=when;
                    bestOrder.swap(next);
                    if(!stream&&out.history.size()>old+1){
                        out.history[old]=move(z);out.history.pop_back();
                    }
                }else{
                    out.history.pop_back();
                    out.expired++;
                }
            }
            return val;
        };

        auto refine=[&](){
            LL deadline=limit-50;
            auto& stats=out.stats;
            VI focus;
            VI left(d.n);
            for(auto& x:hard)left[x.j]++;
            for(int j=0;j<d.n;j++)if(left[j]<int(d.jobs[j].size()))focus.push_back(j);
            if(focus.empty())return;
            auto finish=completion(d,out.history.back().dispatch.plan);
            stable_sort(focus.begin(),focus.end(),[&](int x,int y){
                auto rank=[&](int j){
                    return pair<int,int>{int(j==rush),weight(j,rush)*max(0,finish[j]-due[j])};
                };
                return rank(x)>rank(y);
            });
            size_t stale=0,round=0;
            while(stale<focus.size()&&micros(begin)<deadline){
                int target=focus[round++%focus.size()];
                auto& current=out.history.back().dispatch;
                if(!current.cost)break;
                Result trial;
                bool ok=false;
                int op=method==3?mix.pick(extra):method==1?0:method==2?1:3;
                if(op==2&&focus.size()<2)op=0;
                if(op==0)ok=chain::repair(d,due,hard,current.plan,target,cutoff,1,begin,deadline,stats,trial);
                if(op==3)ok=chain::prove(d,due,hard,current.plan,target,cutoff,begin,deadline,stats,trial);
                if(op==1){
                    int firstOp=left[target],span=int(d.jobs[target].size())-firstOp;
                    int offset=method==3?int(extra()%span):0;
                    for(int p=0;p<span&&micros(begin)<deadline;p++){
                        Result step;
                        int o=firstOp+(p+offset)%span;
                        if(chain::single(d,due,hard,current.plan,target,o,cutoff,begin,deadline,stats,step)){
                            if(!ok||step.cost<trial.cost)trial=move(step);
                            ok=true;
                        }
                    }
                }
                if(op==2){
                    int other=focus[(round+extra()%(focus.size()-1))%focus.size()];
                    ok=chain::pairRepair(d,due,hard,current.plan,target,other,cutoff,begin,deadline,stats,trial);
                }
                if(method==3)mix.update(op,current.cost,ok?trial.cost:current.cost);
                if(!ok)break;
                stale++;
                if(trial.cost>=current.cost)continue;
                stats.improved++;
                require(liveAudit(d,trial.plan,hard,-1,rush,cutoff,due)==trial.cost,"chain audit");
                VI next;
                next.reserve(trial.plan.size()-hard.size());
                for(size_t i=hard.size();i<trial.plan.size();i++)next.push_back(trial.plan[i].j);
                trial.stamp=limit-1;
                out.history.push_back({cutoff,int(out.attempts),int(hard.size()),move(trial),0,1});
                LL when=micros(begin);
                if(when<limit){
                    auto& z=out.history.back();
                    z.ready=when;
                    if(out.history.size()>old+1){
                        out.history[old]=move(z);
                        out.history.pop_back();
                    }
                    bestOrder.swap(next);
                    ++stats.changes;stale=0;
                }else{
                    out.history.pop_back();++out.expired;
                    break;
                }
            }
        };
        int searchEnd=method==0?limit:limit-2500;
        bool tried=method==0;
        while(true){
            LL e=micros(begin);
            if(e>=searchEnd-50){
                if(tried)break;
                refine();
                tried=true;searchEnd=limit;
                continue;
            }
            if(stream){
                int c=f+int((e+lag)/1000)+1;
                if(c>cutoff)synchronize(c,false);
            }
            if(ord.size()<2){test(ord,int(rng()%3));continue;}
            if(tabu){
                int penalty=int(rng()%3);
                pair<int,int> winner{-1,-1};
                Cost best=numeric_limits<Cost>::max();
                VI chosen;
                for(int j=0;j<16 && micros(begin)<searchEnd-50;j++){
                    int x=int(rng()%ord.size()),y=int(rng()%(ord.size()-1));
                    if(y>=x)y++;
                    pair<int,int> moveKey=minmax(ord[x],ord[y]);
                    bool forbidden=find(memory.begin(),memory.end(),moveKey)!=memory.end();
                    auto trial=ord;swap(trial[x],trial[y]);
                    auto aspiration=out.history.back().dispatch.cost;
                    Cost val=test(trial,penalty);
                    if(val<best&&(!forbidden||val<aspiration)){
                        best=val;winner=moveKey;chosen.swap(trial);
                    }
                }
                if(!chosen.empty()){ord.swap(chosen);incumbent=best;}
                memory[it%7]=winner;it++;
                continue;
            }
            int count=min(int(ord.size()),1+int(rng()%3)),penalty=int(rng()%3);
            VI moved,partial=ord;
            for(int k=0;k<count;k++){
                int pos=int(rng()%partial.size());
                moved.push_back(partial[pos]);partial.erase(partial.begin()+pos);
            }
            Cost cur=incumbent;
            for(int k=0;k<count;k++){
                int pos=0;
                Cost best=1000000000;
                int tries=min(24,int(partial.size())+1);
                for(int t=0;t<tries;t++){
                    if(micros(begin)>=searchEnd-50)break;
                    int at=t==0?0:(t==1?int(partial.size()):(tries==int(partial.size()+1)?t-1:int(rng()%(partial.size()+1))));
                    VI seq=partial;seq.insert(seq.begin()+at,moved[k]);seq.insert(seq.end(),moved.begin()+k+1,moved.end());
                    Cost val=test(seq,penalty);
                    if(val<best){best=val;pos=at;}
                }
                partial.insert(partial.begin()+pos,moved[k]);
                cur=best;
            }
            double temp=max(1.0,double(incumbent)*.02);
            if(cur<=incumbent||generate_canonical<double,32>(rng)<exp(double(incumbent-cur)/temp)){
                ord=move(partial);incumbent=cur;
            }
            if(++it%10==0){ord=bestOrder;incumbent=out.history.back().dispatch.cost;}
        }
        if(limit!=limits.back())while(micros(begin)<limit){}
    }
    out.elapsed=micros(begin);
    if(mode==4){
        if(out.elapsed>=5000)out.history.resize(1);
        else if(out.history.size()>1)out.history.back().dispatch.stamp=out.elapsed;
    }
    return out;
}
