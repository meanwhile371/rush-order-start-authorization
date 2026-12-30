#pragma once
#include "calendar.hpp"

namespace chain {
bool single(const Shop& d,const VI& due,const Plan& hard,const Plan& inc,int j,int op,int t,
            Tick start,LL until,Stats& stats,Result& best,bool cross=false){
    auto p=canonical(d,inc,hard);
    const int h=int(hard.size());
    auto pos=find_if(p.begin()+h,p.end(),[&](const Act& a){return a.j==j&&a.o==op;});
    if(pos==p.end())return false;
    p.erase(pos);
    int next=-1;
    for(int i=h;i<int(p.size());++i)if(p[i].j==j&&p[i].o==op+1)next=i;
    bool found=false;
    ++stats.starts;++stats.singles;
    for(int vehicle=-1;vehicle<(next<0?0:d.a);vehicle++){
        if(micros(start)>=until){++stats.timed;break;}
        if(next>=0){
            p[next].v=vehicle;
            p[next].depart=p[next].load=p[next].drop=-1;
        }
        if(next>=0&&vehicle<0&&d.a&&d.proc[d.jobs[j][op]][p[next].k]<0)continue;
        rebuild(d,p,h,t);
        Profile prof(d,due,p,j,h,t,op);
        Labels choice(1);
        bool done=prof.extend(0,op,choice,start,until,stats,cross);
        if(!choice.list.empty()){
            auto v=choice.list[0];
            if(!found||v.score<best.cost){
                auto full=p;
                full.insert(full.begin()+v.position,v.op);
                rebuild(d,full,h,t);
                require(v.score==twt(due,completion(d,full),j),"single score");
                best={move(full),v.score,0,-1};
                found=true;
            }
        }
        if(!done){++stats.timed;break;}
    }
    if(found)++stats.complete;
    return found;
}

struct Proof {
    const Shop& d;
    const VI& due;
    const Plan& hard;
    int focus,at;
    Tick begin;
    LL deadline;
    Stats& stats;
    Result& best;

    Cost lower(const Plan& p,int op){
        // All decisions up to and including the last selected operation are irrevocable within this branch.
        int edge=int(hard.size());
        for(int i=edge;i<int(p.size());i++)if(p[i].j==focus)edge=i+1;
        State st(d);
        for(int i=0;i<edge;i++)st.commit(d,p[i]);
        int finish=st.ready[focus];
        for(int i=edge;i<int(p.size());++i){
            auto& x=p[i];
            int j=x.j,m=x.k,c=d.jobs[j][x.o];
            int r=max(at,st.ready[j]);
            if(x.v>=0){
                int u=max(r,st.free_at[x.v]);
                st.free_at[x.v]=r=u+d.tr[st.loc[j]][m+1];
            }
            st.ready[j]=st.available[m]=max(st.available[m],r)+d.proc[c][m];
            st.loc[j]=m+1;
        }
        st.ready[focus]=max(finish,at)+d.tail[focus][op];
        return twt(due,st.ready,focus);
    }

    bool visit(const Plan& p,int op){
        if(micros(begin)>=deadline)return false;
        ++stats.nodes;
        Cost lb=lower(p,op);
        if(lb>=best.cost){++stats.cuts;return true;}
        Profile prof(d,due,p,focus,int(hard.size()),at);
        bool last=op+1==int(d.jobs[focus].size());
        Labels all(last?1:0);
        if(!prof.extend(0,op,all,begin,deadline,stats,false))return false;
        if(!last)sort(all.list.begin(),all.list.end());
        for(auto& v:all.list){
            if(micros(begin)>=deadline)return false;
            if(lb>=best.cost){++stats.cuts;return true;}
            if(last&&v.score>=best.cost)continue;
            if(weight(focus,focus)*max(0,v.finish-due[focus])>=best.cost){++stats.cuts;continue;}
            auto full=p;
            full.insert(full.begin()+v.position,v.op);
            rebuild(d,full,int(hard.size()),at);
            if(last){
                require(v.score==twt(due,completion(d,full),focus),"exact score");
                best={move(full),v.score,0,-1};
            }else if(!visit(full,op+1))return false;
        }
        return true;
    }
};

bool prove(const Shop& d,const VI& due,const Plan& hard,const Plan& inc,int j,int t,Tick start,LL until,
           Stats& stats,Result& best){
    ++stats.invoked;
    if(!repair(d,due,hard,inc,j,t,1,start,until,stats,best))return false;
    auto q=canonical(d,inc,hard);
    int o=0;
    for(auto& x:hard)o+=x.j==j;
    auto ref=twt(due,completion(d,q),j);
    if(ref<best.cost)best={q,ref,0,-1};
    Cost warm=best.cost;
    q.erase(remove_if(q.begin()+hard.size(),q.end(),[j](const Act& a){return a.j==j;}),q.end());
    rebuild(d,q,int(hard.size()),t);
    Proof search{d,due,hard,j,t,start,until,stats,best};
    stats.exact+=search.visit(q,o);
    stats.won+=best.cost<warm;
    return true;
}

struct OperatorChoice {
    array<double,3> credit{1,1,1};
    array<int,3> visits{};
    int pick(mt19937& rng){
        for(int i=0;i<3;i++)if(!visits[i])return i;
        array<double,3> w;
        for(int i=0;i<3;i++)w[i]=credit[i]/(visits[i]+1);
        return discrete_distribution<int>(w.begin(),w.end())(rng);
    }
    void update(int k,Cost old,Cost after){
        visits[k]++;
        credit[k]+=max(0.0,double(old-after))/max(1.0,double(old));
    }
};

// Destroy two jobs and reinsert both, allowing the first repair to worsen the incomplete schedule.
bool pairRepair(const Shop& d,const VI& due,const Plan& hard,const Plan& inc,int j,int second,int t,
                Tick start,LL until,Stats& stats,Result& best){
    ++stats.pairs;
    auto p=canonical(d,inc,hard);
    auto last=remove_if(p.begin()+hard.size(),p.end(),[second](const Act& x){return x.j==second;});
    p.erase(last,p.end());
    // An unfinished second job has zero contribution in the partial solve.
    auto partialDue=due;
    partialDue[second]=1000000000;
    Result a;
    if(!repair(d,partialDue,hard,p,j,t,1,start,until,stats,a))return false;
    return repair(d,due,hard,a.plan,second,t,1,start,until,stats,best);
}
}
