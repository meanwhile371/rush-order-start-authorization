#pragma once
#include <functional>
#include <queue>
#include <set>
#include <intrin.h>

namespace chain {
struct Stats {
    LL starts=0, complete=0, trials=0, improved=0, timed=0, changes=0, proof=0;
    LL exact=0,nodes=0,cuts=0,invoked=0,won=0,singles=0,pairs=0;
};

int setup(const Shop& d,int k,int c,int before){
    int s=before<0?d.initial[k][c]:d.change[k][before][c];
    require(s>=0,"unavailable transition");
    return s;
}

// A serial order specifies the three resource predecessor lists.
void rebuild(const Shop& d,Plan& p,int head,int cutoff){
    State st(d);
    for(int i=0;i<int(p.size());i++){
        Act& x=p[i];
        if(i>=head){
            int j=x.j,m=x.k,c=d.jobs[j][x.o],src=st.loc[j];
            int t=max(st.ready[j],cutoff);
            if(x.v>=0){
                x.depart=max(t,st.free_at[x.v]);
                x.load=x.depart+d.tr[st.vehicle_loc[x.v]][src];
                t=x.drop=x.load+d.tr[src][m+1];
            }
            x.start=max(t,st.available[m]);
            x.end=x.start+setup(d,m,c,st.last[m])+d.proc[c][m];
        }
        st.commit(d,x);
    }
}
Cost otherCost(const Shop& d,const VI& due,const Plan& p,int focus){
    Cost v=0;
    for(auto& x:p)if(x.j!=focus&&x.o+1==int(d.jobs[x.j].size()))
        v+=weight(x.j,focus)*max(0,x.end-due[x.j]);
    return v;
}

struct Node {
    int pj=-1,pm=-1,pv=-1,sj=-1,sm=-1,sv=-1;
    int src=0,cls=0,job_weight=0;
    int stamp=-1,end=0,drop=0;
};
struct Pick {
    Cost score;
    int finish,position,parent;
    Act op;
    bool operator<(const Pick& r)const {
        return tie(score,finish,position,op.k,op.v,parent)<tie(r.score,r.finish,r.position,r.op.k,r.op.v,r.parent);
    }
};

struct Labels {
    vector<Pick> list;
    int width;
    explicit Labels(int w):width(w){list.reserve(w?w+1:128);}
    void offer(const Pick& x){
        if(!width){list.push_back(x);return;}
        if(int(list.size())==width&&!(x<list.back()))return;
        auto it=lower_bound(list.begin(),list.end(),x);
        list.insert(it,x);
        if(int(list.size())>width)list.pop_back();
    }
};

struct Profile {
    const Shop& d;
    const VI& due;
    const Plan& p;
    int j,head,at,first,prev;
    Cost base;
    vector<Node> a;
    VI prefixM,prefixV,nextM,nextV;
    array<unsigned long long,64> masks{};
    unsigned long long queue_mask=0;
    int stamp=0,successor=-1,cap=0;

    Profile(const Shop& shop,const VI& dates,const Plan& plan,int focus,int fixed,int release,int op=-1):
        d(shop),due(dates),p(plan),j(focus),head(fixed),at(release),first(fixed),prev(-1),
        base(otherCost(shop,dates,plan,focus)),a(p.size()),prefixM(d.m,-1),prefixV(d.a,-1),
        nextM(d.m,-1),nextV(d.a,-1){
        VI jobs(d.n,-1),m(d.m,-1),v(d.a,-1);
        require(p.size()<=4096,"agenda bound");
        for(int i=0;i<int(p.size());i++){
            auto& x=p[i];auto& g=a[i];
            g.cls=d.jobs[x.j][x.o];
            if(x.o+1==int(d.jobs[x.j].size()))g.job_weight=weight(x.j,j);
            g.pj=jobs[x.j];g.pm=m[x.k];
            if(g.pj>=0){a[g.pj].sj=i;g.src=p[g.pj].k+1;}
            if(g.pm>=0)a[g.pm].sm=i;
            if(x.v>=0){
                g.pv=v[x.v];
                if(g.pv>=0)a[g.pv].sv=i;
                v[x.v]=i;
            }
            jobs[x.j]=m[x.k]=i;
        }
        prev=jobs[j];
        cap=int(p.size());
        if(op>=0&&op+1<int(d.jobs[j].size())){
            base+=weight(j,j)*max(0,p[prev].end-due[j]);
            for(int i=head;i<int(p.size());++i)if(p[i].j==j&&p[i].o==op+1){
                cap=successor=i;
                prev=a[i].pj;
                break;
            }
            require(successor>=0,"missing successor");
        }
        first=max(first,prev+1);
        for(int i=0;i<int(p.size());i++){
            auto& x=p[i];
            if(i<first){prefixM[x.k]=i;if(x.v>=0)prefixV[x.v]=i;}
            else{
                if(nextM[x.k]<0)nextM[x.k]=i;
                if(x.v>=0&&nextV[x.v]<0)nextV[x.v]=i;
            }
        }
    }
    int adjusted(int u)const{
        return u<0?0:(a[u].stamp==stamp?a[u].end:p[u].end);
    }
    int unload(int u)const{
        return u<0?0:(a[u].stamp==stamp?a[u].drop:p[u].drop);
    }
    void push(int u){
        if(u<0||a[u].stamp==stamp)return;
        a[u].stamp=stamp;
        masks[u>>6]|=1ULL<<(u&63);
        queue_mask|=1ULL<<(u>>6);
    }

    Cost propagate(const Act& z,int nm,int nv){
        ++stamp;
        push(nm);push(nv);push(successor);
        Cost value=base;
        while(queue_mask){
            unsigned long cell,bit;
            _BitScanForward64(&cell,queue_mask);
            _BitScanForward64(&bit,masks[cell]);
            int u=int((cell<<6)+bit);
            masks[cell]&=masks[cell]-1;
            if(!masks[cell])queue_mask&=queue_mask-1;
            auto& g=a[u];auto& x=p[u];
            int ready=u==successor?z.end:max(at,adjusted(g.pj));
            g.drop=-1;
            if(x.v>=0){
                int when=u==nv?z.drop:unload(g.pv);
                int origin=u==successor?z.k+1:g.src;
                int location=u==nv?z.k+1:(g.pv<0?0:p[g.pv].k+1);
                int travel=(u==nv||u==successor)?d.tr[location][origin]+d.tr[origin][x.k+1]:x.drop-x.depart;
                g.drop=max(ready,when)+travel;
                ready=g.drop;
                if(g.drop!=x.drop)push(g.sv);
            }
            int avail=u==nm?z.end:adjusted(g.pm);
            int run=u==nm?setup(d,x.k,g.cls,d.jobs[j][z.o])+d.proc[g.cls][x.k]:x.end-x.start;
            g.end=max(ready,avail)+run;
            if(g.end!=x.end){
                push(g.sj);push(g.sm);
                value+=g.job_weight*(max(0,g.end-due[x.j])-max(0,x.end-due[x.j]));
            }
        }
        return value;
    }

    bool extend(int label,int o,Labels& dest,Tick begin,LL stop,Stats& stats,bool cross){
        int c=d.jobs[j][o],src=prev<0?0:p[prev].k+1;
        int earliest=max(at,prev<0?0:p[prev].end);
        require(prev<0?o==0:p[prev].o+1==o,"layer mismatch");
        for(auto [m,dur]:d.opts[c]){
            if(successor>=0&&bool(d.a&&m!=p[successor].k)!=(p[successor].v>=0))continue;
            bool travels=d.a && m+1!=src;
            for(int v=travels?0:-1;v<(travels?d.a:0);v++){
                int pm=prefixM[m],pv=v<0?-1:prefixV[v],nm=nextM[m],nv=v<0?-1:nextV[v];
                for(int pos=first;;){
                    Act z{j,o,m,v,-1,-1,-1,0,0};
                    int ready=earliest;
                    if(v>=0){
                        z.depart=max(ready,pv<0?0:p[pv].drop);
                        z.load=z.depart+d.tr[pv<0?0:p[pv].k+1][src];
                        z.drop=z.load+d.tr[src][m+1];
                        ready=z.drop;
                    }
                    z.start=max(ready,pm<0?0:p[pm].end);
                    z.end=z.start+dur+setup(d,m,c,pm<0?-1:a[pm].cls);
                    int finish=z.end+d.tail[j][o+1];
                    Cost own=successor>=0?0:weight(j,j)*max(0,finish-due[j]);
                    bool reject=false;
                    if(successor<0&&nv<0&&dest.width&&int(dest.list.size())==dest.width&&
                       !(Pick{base+own,finish,pos,label,z}<dest.list.back())){
                        // Only one directly changed incoming arc. A later finish cannot advance descendants.
                        reject=nm<0||max(z.end,p[nm].start)+setup(d,m,a[nm].cls,c)+d.proc[a[nm].cls][m]>=p[nm].end;
                    }
                    Cost other=reject&&!cross?base:propagate(z,nm,nv);
                    if(cross){
                        Plan full=p;
                        full.insert(full.begin()+pos,z);
                        rebuild(d,full,head,at);
                        require(full[pos].key()==z.key(),"insert replay");
                        require((successor<0?otherCost(d,due,full,j):twt(due,completion(d,full),j))==other,"other cost");
                        if(reject)require(other>=base,"monotone screen failed");
                        for(int i=pos;i<int(p.size());++i){
                            require(full[i+1].end==adjusted(i),"adjusted end");
                            require(full[i+1].drop==unload(i),"adjusted vehicle");
                        }
                        ++stats.proof;
                    }
                    if(!reject)dest.offer({other+own,finish,pos,label,z});
                    if((++stats.trials&7LL)==0 && micros(begin)>=stop)return false;
                    if(nm<0&&nv<0)break;
                    int u=nm<0?nv:nv<0?nm:min(nm,nv);
                    if(u>=cap)break;
                    pos=u+1;
                    if(u==nm){pm=u;nm=a[u].sm;}
                    if(u==nv){pv=u;nv=a[u].sv;}
                }
            }
        }
        return true;
    }
};

bool repair(const Shop& d,const VI& due,const Plan& hard,const Plan& inc,int focus,int now,
            int width,Tick start,LL deadline,Stats& stats,Result& best,bool cross=false){
    const int head=int(hard.size());
    int offset=0;
    for(auto& x:hard)if(x.j==focus)++offset;
    if(offset>=int(d.jobs[focus].size()))return false;
    ++stats.starts;
    auto p=canonical(d,inc,hard);
    p.erase(remove_if(p.begin()+head,p.end(),[focus](const Act& x){return x.j==focus;}),p.end());
    rebuild(d,p,head,now);
    vector<Plan> layer;
    layer.push_back(move(p));
    for(int o=offset;o<int(d.jobs[focus].size());o++){
        bool last=o+1==int(d.jobs[focus].size());
        Labels selected(last?1:width);
        for(int k=0;k<int(layer.size());k++){
            if(micros(start)>=deadline){++stats.timed;return false;}
            Profile prof(d,due,layer[k],focus,head,now);
            if(!prof.extend(k,o,selected,start,deadline,stats,cross)){
                ++stats.timed;return false;
            }
        }
        require(!selected.list.empty(),"no legal continuation");
        vector<Plan> fresh;
        fresh.reserve(selected.list.size());
        for(auto& pick:selected.list){
            auto v=layer[pick.parent];
            v.insert(v.begin()+pick.position,pick.op);
            rebuild(d,v,head,now);
            if(last){
                auto value=twt(due,completion(d,v),focus);
                require(value==pick.score,"terminal cost inconsistent");
                best={move(v),value,0,-1};
                ++stats.complete;
                return true;
            }
            fresh.emplace_back(move(v));
        }
        layer.swap(fresh);
    }
    return false;
}

// Enumerate every operation interleaving and all selected resources without slot compression.
void exhaustive(const Shop& d,const Plan& hard,const VI& due,int at,int focus,int o,int pos,
                const Plan& base,Cost& best,LL& leaves){
    if(o==int(d.jobs[focus].size())){
        Plan trial=base;
        rebuild(d,trial,int(hard.size()),at);
        auto value=liveAudit(d,trial,hard,-1,focus,at,due);
        best=min(best,value);leaves++;
        return;
    }
    int src=0;
    for(auto& x:base)if(x.j==focus)src=x.k+1;
    for(int i=pos;i<=int(base.size());i++){
        for(auto opt:d.opts[d.jobs[focus][o]]){
            int m=opt.first;
            bool move_needed=d.a&&src!=m+1;
            for(int v=move_needed?0:-1;v<(move_needed?d.a:0);v++){
                auto p=base;
                p.insert(p.begin()+i,Act{focus,o,m,v,-1,-1,-1,0,0});
                exhaustive(d,hard,due,at,focus,o+1,i+1,p,best,leaves);
            }
        }
    }
}
} // namespace chain
