#pragma once
// Single-operation deletion and reinsertion for FJSP without setup times or travel.
namespace cr {
inline char mode='R';
constexpr int INF=100000000;
struct Counters {
    LL rounds=0,mutableOps=0,dom=0,scanned=0,gaps=0,evals=0,repaired=0,ordinaryMoves=0,crossMachine=0;
    LL internal=0,upper=0,proved=0,chainWins=0,escapes=0;
    void print(ostream& o)const{
        for(LL v:{rounds,mutableOps,dom,scanned,gaps,evals,repaired,ordinaryMoves,crossMachine,
            internal,upper,proved,chainWins,escapes})o<<','<<v;
    }
};
struct Insert {
    int x=0,k=-1,a=0,b=0,q=0;
    Cost cost=INF;
};
struct Graph {
    const Shop& d;
    const VI& due;
    const Plan& p;
    int now,h,N,J;
    VI pj,pm,sj,sm,last,len,end,dom,depth,potential;
    Matrix order;
    VI c,from,to,th,cap,weightV;
    Cost base=0;
    Graph(const Shop& s,const VI& dates,const Plan& plan,int fixed,int floor):
        d(s),due(dates),p(plan),now(floor),h(fixed),N(int(p.size())),J(d.n),
        pj(N+1),pm(N+1),sj(N+1),sm(N+1),last(J),len(N+1),end(N+1),dom(N+1),depth(N+1),
        potential(N+1),order(d.m),c(N+1),from(N+1),to(N+1),th(mode=='N'?N+1:(N+2)*J),cap(J),weightV(J){
        VI prev(d.m);
        for(int i=1;i<=N;++i){
            auto& y=p[i-1];
            int j=y.j,k=y.k;
            len[i]=y.end-y.start;
            end[i]=y.end;
            pj[i]=last[j];pm[i]=prev[k];
            if(pj[i])sj[pj[i]]=i;
            if(pm[i])sm[pm[i]]=i;
            order[k].push_back(i);
            last[j]=prev[k]=i;
            if(i<=h)continue;
            const int a=pj[i],b=pm[i];
            const int s0=max({end[a],end[b],now});
            require(s0==y.start,"non-compact incumbent");
            if(mode!='C'&&s0>now){
                int u=end[a]==s0&&a>h?a:0;
                int v=end[b]==s0&&b>h?b:0;
                dom[i]=end[a]==end[b]?lca(u,v):end[a]>end[b]?u:v;
            }
            depth[i]=depth[dom[i]]+1;
        }
        for(int j=0;j<J;++j){
            weightV[j]=weight(j,J-1);
            int tardy=max(end[last[j]]-due[j],0);
            base+=Cost(tardy)*weightV[j];
            if(tardy&&last[j]>h)potential[last[j]]+=weightV[j];
        }
        if(mode=='C'){
            // The union of all tight ancestors, weighted once per reachable tardy job.
            require(J<64,"critical union bit width");
            uint64_t ordinaryMask=(uint64_t(1)<<ordinary)-1;
            vector<uint64_t> paths(N+1);
            for(int i=N;i>h;--i){
                if(potential[i])paths[i]|=uint64_t(1)<<p[i-1].j;
                auto v=paths[i];
                potential[i]=int(__popcnt64(v&ordinaryMask)+8*__popcnt64(v&~ordinaryMask));
                for(int b:{pj[i],pm[i]})if(b>h&&end[b]==p[i-1].start)paths[b]|=v;
            }
        }else for(int i=N;i>h;--i)potential[dom[i]]+=potential[i];
        if(mode!='N')fill_n(th.data(),J,INF);
    }
    int lca(int u,int v)const{
        while(u!=v){
            if(depth[u]<depth[v])v=dom[v];
            else u=dom[u];
        }
        return u;
    }
    VI priority()const{
        VI out;
        for(int i=h+1;i<=N;++i)if(potential[i])out.push_back(i);
        sort(out.begin(),out.end(),[&](int x,int y){
            int u=len[x]*potential[x],v=len[y]*potential[y];
            return u!=v?u>v:x<y;
        });
        return out;
    }
    int* row(int i){return th.data()+J*i;}
    // For the deleted graph, record release labels and the two disjoint cycle tests.
    Cost erase(int x){
        int first=sj[x],before=pj[x];
        for(int i=1;i<=h;++i){c[i]=end[i];from[i]=0;}
        for(int i=h+1;i<=N;++i)if(i!=x){
            int a=pj[i]==x?before:pj[i],b=pm[i]==x?pm[x]:pm[i];
            c[i]=max({now,c[a],c[b]})+len[i];
            from[i]=(i==first)|from[a]|from[b];
        }
        Cost z=0;
        for(int j=0;j<J;++j){
            int finish=c[last[j]==x?before:last[j]];
            cap[j]=max(due[j],finish);
            z+=Cost(cap[j]-due[j])*weightV[j];
        }
        return z;
    }
    // row(i)[j] is the latest arrival at i before adding tardiness to terminal j.
    void thresholds(int x){
        for(int i=N;i>h;--i)if(i!=x){
            int a=sj[i]==x?sj[x]:sj[i],b=sm[i]==x?sm[x]:sm[i];
            to[i]=(i==pj[x])|to[a]|to[b];
            int *r=row(i),*u=row(a),*v=row(b);
            for(int j=0;j<J;++j)r[j]=min(u[j],v[j])-len[i];
            if(!a){
                int t=p[i-1].j;
                r[t]=min(r[t],cap[t]-len[i]);
            }
        }
        if(!sj[x]){
            int *dummy=row(N+1);
            fill_n(dummy,J,INF);
            dummy[p[x-1].j]=cap[p[x-1].j];
        }
    }
    Cost score(int x,int b,int q,Cost del){
        int *u=row(sj[x]?sj[x]:N+1),*v=row(b);
        Cost sum=del;
        for(int j=0;j<J;++j)sum+=weightV[j]*max(0,q-min(u[j],v[j]));
        return sum;
    }
    template<bool full,class F>
    void visit(int x,Insert& best,Counters& stats,F notify){
        auto& a=p[x-1];
        ++stats.scanned;
        Cost z=erase(x);
        if(!full&&z>=best.cost){++stats.upper;return;}
        thresholds(x);
        int ready=max(now,c[pj[x]]);
        for(auto [k,duration]:d.opts[d.jobs[a.j][a.o]]){
            const auto& list=order[k];
            int prev=0;
            for(int pos=0;pos<=int(list.size());++pos){
                int b=pos<int(list.size())?list[pos]:0;
                if(b==x)continue;
                if(b&&b<=h){prev=b;continue;}
                ++stats.gaps;
                int q=max(ready,c[prev])+duration;
                bool cycle=from[prev]||to[b];
                if constexpr(full){
                    Cost val=cycle?-1:score(x,b,q,z);
                    notify(Insert{x,k,prev,b,q,val});
                    if(!cycle&&val<best.cost)best={x,k,prev,b,q,val};
                }else{
                    if(from[prev])break;
                    if(to[b]||(b&&c[b]<=ready)){prev=b;continue;}
                    // A later gap cannot decrease the completion of the moved job's successor.
                    if(score(x,0,q,z)>=best.cost)break;
                    ++stats.evals;
                    Cost val=score(x,b,q,z);
                    if(val<best.cost)best={x,k,prev,b,q,val};
                }
                prev=b;
            }
        }
    }
    // A single forward pass per gap, including every job and all machines.
    // Only the deleted DAG and cycle flags are shared, not the reverse terminal profiles.
    template<class F> void naive(int x,Insert& best,Counters& stats,F observe){
        ++stats.scanned;
        erase(x);
        for(int i=N;i>h;--i)if(i!=x){
            int a=sj[i]==x?sj[x]:sj[i],b=sm[i]==x?sm[x]:sm[i];
            to[i]=(i==pj[x])|to[a]|to[b];
        }
        auto& item=p[x-1];
        for(int i=0;i<=h;++i)th[i]=end[i];
        for(auto [k,duration]:d.opts[d.jobs[item.j][item.o]]){
            int a=0;
            for(int pos=0;pos<=int(order[k].size());++pos){
                int b=pos==int(order[k].size())?0:order[k][pos];
                if(b==x)continue;
                if(b&&b<=h){a=b;continue;}
                ++stats.gaps;
                int q=max({now,c[a],c[pj[x]]})+duration;
                if(from[a]||to[b]){
                    observe(Insert{x,k,a,b,q,-1});
                }else{
                    ++stats.evals;
                    th[x]=q;
                    for(int i=h+1;i<=N;++i)if(i!=x){
                        int u=pj[i],v=pm[i]==x?pm[x]:pm[i];
                        th[i]=max({now,th[u],th[v],i==b?q:0})+len[i];
                    }
                    Cost v=0;
                    for(int j=0;j<J;++j)v+=weightV[j]*max(0,th[last[j]]-due[j]);
                    observe(Insert{x,k,a,b,q,v});
                    if(v<best.cost)best={x,k,a,b,q,v};
                }
                a=b;
            }
        }
    }
    Plan apply(const Insert& choice){
        int x=choice.x;
        Plan q=p;
        Act& y=q[x-1];
        y.k=choice.k;y.end=choice.q;
        y.start=y.end-d.proc[d.jobs[y.j][y.o]][y.k];
        for(int i=1;i<=h;++i)c[i]=end[i];
        for(int i=h+1;i<=N;++i)if(i!=x){
            int u=pj[i]==x?pj[x]:pj[i],v=pm[i]==x?pm[x]:pm[i];
            auto& z=q[i-1];
            z.start=max({now,c[u],c[v],(i==choice.b||i==sj[x])?choice.q:0});
            c[i]=z.end=z.start+len[i];
        }
        sort(q.begin()+h,q.end(),[](auto& a,auto& b){return tie(a.start,a.j)<tie(b.start,b.j);});
        return q;
    }
};
struct Search {
    const Shop& d;
    const VI& due;
    const Plan& hard;
    int at;
    Tick start;
    Counters& count;
    // A complete pass without a strict improvement certifies single-move optimality.
    bool descend(Result& best,LL limit){
        if(!best.cost||micros(start)>=limit)return false;
        Plan p=canonical(d,best.plan,hard);
        int h=int(hard.size());
        chain::rebuild(d,p,h,at);
        Cost val=twt(due,completion(d,p),d.n-1);
        require(val<=best.cost,"compact cost");
        bool changed=val<best.cost;
        while(val&&micros(start)<limit){
            Graph g(d,due,p,h,at);
            auto ids=g.priority();
            ++count.rounds;count.mutableOps+=p.size()-h;count.dom+=ids.size();
            Insert step;
            step.cost=val;
            bool finished=true;
            for(int x:ids){
                if(micros(start)>=limit){finished=false;break;}
                if(mode=='N')g.naive(x,step,count,[](const Insert&){});
                else g.visit<false>(x,step,count,[](const Insert&){});
                if(step.cost<val)break;
            }
            if(step.cost>=val){count.proved+=finished;break;}
            auto& r=p[step.x-1];
            ++count.repaired;count.ordinaryMoves+=r.j<ordinary;
            count.crossMachine+=step.k!=r.k;
            count.internal+=(r.j<ordinary&&g.pm[step.x]>h&&p[g.pm[step.x]-1].end==r.start&&step.k!=r.k);
            p=g.apply(step);
            val=step.cost;
            changed=true;
        }
        if(changed){
            require(liveAudit(d,p,hard,-1,d.n-1,at,due)==val,"graph score");
            LL t=micros(start);
            if(t<limit+30){best={move(p),val,t,-1};return true;}
        }
        return false;
    }
};
}
