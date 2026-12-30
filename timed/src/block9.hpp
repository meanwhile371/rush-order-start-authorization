#pragma once
#include "states7.hpp"
// Frozen prefix, same machine. All indices in the source calendar are one-based.
namespace block9 {
using namespace state7;
using Mask=uint64_t;
constexpr int K=8,B=8,ROOT=9,WIDTH=10;
inline Mask bit(int m){return 1ull<<m;}
inline unsigned low(unsigned x){unsigned long r=0;_BitScanForward(&r,x);return r;}
struct Meters{
    LL considered=0,screened=0,models=0,independent=0,nodes=0,leaves=0;
    LL bounds=0,ready=0,dominated=0,cut=0,optimal=0,improved=0,effort=0;
    LL widths[9]{},anti[9]{};
};
struct Move{
    int machine=-1,len=0;
    array<int,K> perm{};
    Cost cost=0;
};
// A single scan constructs the DAG and two machine masks per operation.
struct Graph{
    const Shop& d;const VI& dates;const Plan& p;
    const int h,f,n;
    int pj[NMAX],pm[NMAX],end[NMAX],cls[NMAX],dur[NMAX],proc[NMAX];
    int last[JMAX],list[MMAX][K+1],lev[MMAX],wid[MMAX],anti[MMAX],head[MMAX];
    int profit[MMAX];
    Mask may[NMAX],reach[NMAX],active;
    Cost cost;
    Graph(const Shop& data,const VI& due,const Plan& plan,int fixed,int at):
        d(data),dates(due),p(plan),h(fixed),f(at),n(int(plan.size())){}
    template<bool SD>void build(){
        require(n<NMAX&&d.m<64&&d.n<=JMAX&&h<=n,"block size");
        int tail[MMAX]{};
        memset(last,0,d.n*sizeof(int));memset(lev,0,d.m*sizeof(int));
        memset(head,0,d.m*sizeof(int));memset(profit,0,d.m*sizeof(int));
        memset(anti,0,d.m*sizeof(int));
        end[0]=cls[0]=0;may[0]=reach[0]=active=0;cost=0;
        for(int v=1;v<=n;++v){
            const auto& a=p[v-1];int j=a.j,m=a.k,x=pj[v]=last[j],y=pm[v]=tail[m];
            last[j]=tail[m]=v;end[v]=a.end;dur[v]=a.end-a.start;cls[v]=d.jobs[j][a.o];
            proc[v]=SD?d.proc[cls[v]][m]:dur[v];
            if(v<=h){may[v]=reach[v]=0;head[m]=v;continue;}
            Mask tag=bit(m);int rank=lev[m]++;
            if(rank<=K)list[m][rank]=v;
            if(rank<K&&rank==anti[m]&&!(reach[x]&tag))++anti[m];
            reach[v]=reach[x]|reach[y]|tag;
            Mask possible=0;
            if(a.start>f){
                Mask job=(a.start==end[x])?may[x]:~Mask(0);
                Mask machine=(a.start==end[y])?may[y]:~Mask(0);
                if(!SD&&rank>0&&rank<K)machine|=tag;
                possible=job&machine;
            }
            if(SD&&rank<=K)possible|=tag;
            may[v]=possible;
        }
        for(int m=0;m<d.m;++m)wid[m]=min(lev[m],K);
        for(int j=0;j<d.n;++j){
            int v=last[j];int z=max(0,end[v]-dates[j])*wt<TWT>(j);
            cost+=z;if(!z)continue;
            Mask w=may[v];active|=w;
            while(w){
                unsigned long k;_BitScanForward64(&k,w);
                profit[k]+=z;w&=w-1;
            }
        }
    }
    // Decode independently from the pruned expressions, with a topological DFS.
    Plan materialize(const Move& a)const{
        require(a.machine>=0&&a.len>=1&&a.len<=wid[a.machine],"change");
        int m=a.machine,prior=head[m],pred[NMAX];
        memcpy(pred,pm,(n+1)*sizeof(int));
        unsigned used=0;
        for(int i=0;i<a.len;++i){
            int u=a.perm[i];require(0<=u&&u<a.len&&!(used&(1u<<u)),"permutation");
            used|=1u<<u;int v=list[m][u];pred[v]=prior;prior=v;
        }
        if(lev[m]>a.len)pred[list[m][a.len]]=prior;
        Plan out=p;int seen[NMAX]{};
        auto go=[&](auto&& visit,int i)->int{
            if(i<=h)return end[i];
            if(seen[i]>0)return seen[i];
            require(!seen[i],"cycle in solution");seen[i]=-1;
            auto& t=out[i-1];int y=pred[i],k=t.k;
            int z=y?d.change[k][cls[y]][cls[i]]:d.initial[k][cls[i]];
            t.start=max(f,max(visit(visit,pj[i]),visit(visit,y)));
            t.end=t.start+proc[i]+z;return seen[i]=t.end;
        };
        for(int v=h+1;v<=n;++v)go(go,v);
        sort(out.begin()+h,out.end(),[](auto& a0,auto& b0){return tie(a0.start,a0.j)<tie(b0.start,b0.j);});
        return out;
    }
};
struct alignas(32) Terms {
    int v[K]; // longest distance from each block completion
};
struct Extras {
    int b,c; // from machine successor / from exogenous releases
};
struct Packed {
    Terms q[NMAX];Extras z[NMAX];
};
struct Row {
    int add[9],constant;
};
struct Label {
    int t;
    int c[8];
};
struct Cache {
    Label record[256][8];
    unsigned version[256][8]{},serial=0;
    void next(){
        if(++serial==0){memset(version,0,sizeof(version));serial=1;}
    }
};
struct Memory{Packed data;Cache cache;};
// Materialize an arbitrary block, using a max-plus elimination of all other nodes.
struct Model {
    const Graph& g;const int m,k,all;
    const int* line;
    const int b,a,start;
    int pred[9],load[9],dur[10][9];
    Row gate[9],targets[JMAX];int unmapped[JMAX],w[JMAX],size;
    Cost fixed=0;
    Model(const Graph& graph,int machine,int length):
        g(graph),m(machine),k(length),all((1<<length)-1),line(g.list[m]),
        b(g.lev[m]>k?line[k]:0),a(g.head[m]),start(max(g.f,g.end[a])){}
    inline int node(int u)const{return u==B?b:line[u];}
    inline int duration(int p,int u)const{
        int x=(p==ROOT?a:line[p]),v=node(u);
        int setup=x?g.d.change[m][g.cls[x]][g.cls[v]]:g.d.initial[m][g.cls[v]];
        return setup+g.proc[v];
    }
    void build(Packed& space){
        require(k>0&&k<=g.wid[m],"window");
        const int first=line[0];
        __m256i none=_mm256_set1_epi32(NEG);
        auto readRow=[&](int v,Row& r){
            if(v<first){
                _mm256_storeu_si256((__m256i*)r.add,none);r.add[B]=NEG;r.constant=g.end[v];
            }else{
                _mm256_storeu_si256((__m256i*)r.add,_mm256_load_si256((const __m256i*)space.q[v].v));
                r.add[B]=space.z[v].b;r.constant=space.z[v].c;
            }
        };
        int next=0;
        for(int v=first;v<=g.n;++v){
            int x=g.pj[v],y=g.pm[v];
            if((next<k&&v==line[next])||v==b){
                int u=(v==b?B:next++);
                readRow(x,gate[u]);gate[u].constant=max(g.f,gate[u].constant);
                int prev=0;
                for(int t=0;t<k;++t)if(gate[u].add[t]>=0)prev|=1<<t;
                pred[u]=prev;
                _mm256_store_si256((__m256i*)space.q[v].v,none);
                if(u!=B)space.q[v].v[u]=0;
                space.z[v]={u==B?0:NEG,NEG};
            }else{
                bool q=x>=first,l=y>=first;
                auto z=_mm256_max_epi32(q?_mm256_load_si256((const __m256i*)space.q[x].v):none,
                                       l?_mm256_load_si256((const __m256i*)space.q[y].v):none);
                int d=g.dur[v];
                _mm256_store_si256((__m256i*)space.q[v].v,_mm256_add_epi32(z,_mm256_set1_epi32(d)));
                int r=max(q?space.z[x].c:g.end[x],l?space.z[y].c:g.end[y]);
                space.z[v]={max(q?space.z[x].b:NEG,l?space.z[y].b:NEG)+d,max(g.f,r)+d};
            }
        }
        require(next==k,"block traversal");
        for(int u=0;u<=B;++u)if(u<k||(u==B&&b)){
            int mini=BAD;
            for(int prev=0;prev<k;++prev)if(prev!=u){
                int v=dur[prev][u]=duration(prev,u);
                mini=min(mini,v);
            }
            if(u!=B)mini=min(mini,dur[ROOT][u]=duration(ROOT,u));
            load[u]=mini;
        }
        size=0;fixed=0;
        for(int j=0;j<g.d.n;++j){
            Row& r=targets[j];readRow(g.last[j],r);bool active=r.add[B]>=0;
            for(int u=0;u<k;++u)active|=r.add[u]>=0;
            if(active){unmapped[size]=j;w[size++]=wt<TWT>(j);}
            else fixed+=Cost(wt<TWT>(j))*max(0,r.constant-g.dates[j]);
        }
    }
    __forceinline int rowval(const Row& t,const int* c)const{
        auto a1=_mm256_loadu_si256((const __m256i*)t.add);
        auto b1=_mm256_loadu_si256((const __m256i*)c);
        auto v=_mm256_add_epi32(a1,b1);
        auto q=_mm_max_epi32(_mm256_castsi256_si128(v),_mm256_extracti128_si256(v,1));
        q=_mm_max_epi32(q,_mm_shuffle_epi32(q,0x4e));q=_mm_max_epi32(q,_mm_shuffle_epi32(q,0xb1));
        return max(t.constant,max(_mm_cvtsi128_si32(q),c[B]+t.add[B]));
    }
    __forceinline int ready(int u,const int* c)const{
        int q=gate[u].constant;
        for(unsigned p=pred[u];p;p&=p-1){
            int t=low(p);q=max(q,c[t]+gate[u].add[t]);
        }
        return q;
    }
    inline int finish(int prev,int u,int t,const int* c)const{
        return max(t,ready(u,c))+dur[prev][u];
    }
    Cost charge(const int* c,Cost maxcost)const{
        Cost v=fixed;
        for(int z=0;z<size&&v<maxcost;++z){
            int j=unmapped[z];v+=Cost(w[z])*max(0,rowval(targets[j],c)-g.dates[j]);
        }
        return v;
    }
    bool evaluate(const array<int,K>& perm,int* c,Cost& cost)const{
        int t=start,p=ROOT;unsigned used=0;
        fill(c,c+9,0);
        for(int i=0;i<k;++i){
            int u=perm[i];
            if(u<0||u>=k||((1<<u)&used)||(pred[u]&~used))return false;
            t=c[u]=finish(p,u,t,c);p=u;used|=1<<u;
        }
        if(b)c[B]=finish(p,B,t,c);
        cost=charge(c,BAD);
        return true;
    }
};

// Search optional successor b as a boundary, not a fixed-duration arc.
// Completion-time floors are used only to reject permutations, never as reported costs.
struct Search {
    Model& d;Memory& memo;Meters& log;
    const Graph& g;int k;
    int c[9]{},z[9]{},readyAt[9]{},caps[9]{};
    int minwork[256],packed[256];int floorJob[JMAX]{};
    array<int,K> perm{};
    Move best;
    Tick t0;LL deadline=0;bool expired=false;
    Search(Model& data,Memory& bag,Meters& stats,Cost threshold,Tick begin={},LL limit=0):
        d(data),memo(bag),log(stats),g(data.g),k(data.k),t0(begin),deadline(limit){
        best.cost=threshold;best.len=k;
    }
    bool timeup(){
        if(deadline>0&&micros(t0)>=deadline){expired=true;return true;}
        return false;
    }
    // Old order is topological on the remaining job dependencies.
    // For every r, a suffix machine must do all tasks with release >= r after r.
    int floors(int mask,int t,int prev){
        int total=0,finish=t;
        for(int i=0;i<k;++i){
            if(mask&(1<<i)){
                int r=readyAt[i]=max(t,d.ready(i,z));
                z[i]=r+d.load[i];total+=d.load[i];finish=max(finish,z[i]);
            }else z[i]=c[i];
        }
        finish=max(finish,t+total);
        if(d.b){
            for(unsigned l=mask;l;l&=l-1){
                int i=low(l),r=readyAt[i];if(r<=t)continue;
                int q=r;
                for(unsigned u=mask;u;u&=u-1){int j=low(u);if(readyAt[j]>=r)q+=d.load[j];}
                finish=max(finish,q);
            }
            z[B]=max(finish,d.ready(B,z))+(mask?d.load[B]:d.dur[prev][B]);
        }else z[B]=0;
        return finish;
    }
    // Root energetic bound. For every terminal and subset of remaining operations,
    // the release of the first + workload + shortest transfer to this terminal
    // is necessary. Threshold pairs enumerate maximal such subsets.
    int energy(int j)const{
        auto& r=d.targets[j];
        int base=d.rowval(r,z),best0=base;
        unsigned open=0;
        for(int u=0;u<k;++u)if(r.add[u]>=0)open|=1u<<u;
        if((open&(open-1))==0)return base;
        for(unsigned a=open;a;a&=a-1){
            int i=low(a);int rel=readyAt[i];
            unsigned subset=0;int s=0;
            for(unsigned b=open;b;b&=b-1){
                int u=low(b);
                if(readyAt[u]>=rel){subset|=1u<<u;s+=d.load[u];}
            }
            for(unsigned b=subset;b;b&=b-1){
                int l=r.add[low(b)];
                if(rel+s+l<=best0)continue;
                int x=rel+l;
                for(unsigned q=subset;q;q&=q-1){
                    int u=low(q);if(r.add[u]>=l)x+=d.load[u];
                }
                best0=max(best0,x);
            }
        }
        return best0;
    }
    Cost root(){
        floors(d.all,d.start,ROOT);
        Cost bound=d.fixed;
        for(int l=0;l<d.size;++l){
            int j=d.unmapped[l];floorJob[j]=max(g.dates[j],energy(j));
            bound+=Cost(d.w[l])*(floorJob[j]-g.dates[j]);
        }
        fill(caps,caps+9,BAD);
        if(bound>=best.cost)return bound;
        for(int l=0;l<d.size;++l){
            int j=d.unmapped[l];int deadlineJ=floorJob[j]+int((best.cost-1-bound)/d.w[l]);
            for(int i=0;i<=B;++i)if(d.targets[j].add[i]>=0)caps[i]=min(caps[i],deadlineJ-d.targets[j].add[i]);
        }
        return bound;
    }
    Cost bound(int mask,int prev,int t){
        floors(mask,t,prev);
        if(d.b&&z[B]>caps[B])return best.cost;
        Cost lb=d.fixed;
        for(int l=0;l<d.size&&lb<best.cost;++l){
            int j=d.unmapped[l];
            lb+=Cost(d.w[l])*(max(floorJob[j],d.rowval(d.targets[j],z))-g.dates[j]);
        }
        return lb;
    }
    bool dominated(int mask,int prev,int t){
        auto& s=memo.cache;
        auto& tag=s.version[mask][prev];auto& a=s.record[mask][prev];
        if(tag==s.serial&&a.t<=t){
            bool prior=true;
            for(unsigned p=d.all^mask;p;p&=p-1){
                int i=low(p);
                if(a.c[i]>c[i]){prior=false;break;}
            }
            if(prior)return true;
        }
        // Replacing the stored label discards only a pruning opportunity.
        if(tag!=s.serial||t<a.t){
            tag=s.serial;a.t=t;
            memcpy(a.c,c,sizeof(a.c));
        }
        return false;
    }
    void visit(int mask,int prev,int t,int depth){
        ++log.nodes;
        if((log.nodes&15)==0&&timeup())return;
        if(!mask){
            ++log.leaves;
            if(d.b)c[B]=d.finish(prev,B,t,c);
            Cost v=d.charge(c,best.cost);
            if(v<best.cost){
                best.machine=d.m;best.cost=v;best.perm=perm;
            }
            return;
        }
        if(depth){
            if(depth>=3&&__popcnt(mask)>=2&&dominated(mask,prev,t)){++log.dominated;return;}
            if(bound(mask,prev,t)>=best.cost){++log.bounds;return;}
        }
        for(unsigned left=mask;left&&!expired;left&=left-1){
            int v=low(left);
            if(d.pred[v]&mask)continue;
            int done=d.finish(prev,v,t,c);
            if(done>caps[v]){++log.ready;continue;}
            c[v]=done;perm[depth]=v;
            visit(mask^(1<<v),v,done,depth+1);
            if(!best.cost)return;
        }
    }
    Move solve(){
        memo.cache.next();
        if(root()>=best.cost)++log.bounds;
        else visit(d.all,ROOT,d.start,0);
        if(expired)++log.cut;
        else ++log.optimal;
        if(best.machine>=0)++log.improved;
        return best;
    }
};
// A trigger visits the machines in potential-gain order. The incumbent on
// the first improving machine always comes from one complete block model.
inline Move pick(const Graph& g,Memory& work,Meters& met,bool antiOnly,bool certified,
                 Tick begin={},LL limit=0,bool allMachines=false){
    Move best;best.cost=g.cost;
    int order[MMAX],size=0;
    auto rank=[&](int m){
        int i=g.list[m][0];
        return make_tuple(-g.profit[m],g.p[i-1].start,m);
    };
    for(int m=0;m<g.d.m;++m){
        ++met.widths[g.wid[m]];++met.anti[g.anti[m]];
        int k=antiOnly?g.anti[m]:g.wid[m];
        if(k<(certified?3:2))continue;
        ++met.considered;
        if(!(g.active&bit(m))){++met.screened;continue;}
        order[size++]=m;
    }
    sort(order,order+size,[&](int x,int y){return rank(x)<rank(y);});
    for(int z=0;z<size;++z){
        if(limit&&micros(begin)>=limit){++met.cut;break;}
        int m=order[z],k=antiOnly?g.anti[m]:g.wid[m];
        Model a(g,m,k);
        a.build(work.data);
        ++met.models;met.independent+=g.anti[m]>=k;
        Search solver(a,work,met,best.cost,begin,limit);
        Move hit=solver.solve();
        if(hit.machine>=0){
            best=hit;
            if(!allMachines||!best.cost)return best;
        }
        if(solver.expired)break;
    }
    return best;
}
} // namespace block9
