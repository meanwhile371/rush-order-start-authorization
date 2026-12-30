#pragma once
#include "frame5.hpp"
namespace pair7{
using namespace dyn;
struct Meter {
    LL anchors=0,discard=0,blocks=0,loops=0,packed=0,pruned=0,priced=0,negative=0,events=0;
    LL genuine=0,special=0,expired=0,simple=0;
};
struct Spot{
    int x=0,y=0,m=-1,a=0,b=0;
};
struct Choice {
    Spot fixed;
    int k=-1,a=0,b=0;
    Cost cost=BAD;
    bool pure=false;
};
struct Probe {
    int priority;
    Spot s;
};
struct Work{
    int parent[NMAX],dep[NMAX],floorP[NMAX];
    Bits remain[NMAX];
    bool solo[NMAX],joint[NMAX];
    int pm[NMAX],sm[NMAX],head[MMAX],dur[NMAX],ent[NMAX],end[NMAX],index[NMAX],topo[NMAX];
    unsigned char below[NMAX],above[NMAX],state[NMAX];
    int mass[NMAX],next[NMAX],label[NMAX],seen[NMAX];
    Probe list[NMAX];
};
template<bool SD> struct Engine {
    const Shop& d;
    const VI& due;
    const Plan& p;
    int h,at,n;
    Scratch& u;
    Work& w;
    Meter& t;
    Cost base,relaxed=0;
    int index=0,id=0;
    Spot z;
    Choice pick;
    bool cutoff=false;
    Tick tic{}; LL limit=0;
    Engine(Scan<TWT,SD>& scan,Work& workspace,Meter& stats):
        d(scan.d),due(scan.dates),p(scan.p),h(scan.h),at(scan.now),n(int(scan.p.size())),u(scan.u),w(workspace),t(stats),base(scan.base){
        pick.cost=base;
        for(int i=h+1;i<=n;++i){
            int len=u.proc[i];
            for(auto [m,dt]:d.opts[u.cls[i]])len=min(len,dt);
            w.floorP[i]=len;
        }
        memset(w.seen,0,sizeof(int)*(n+1));memset(w.state,0,n+1);
        for(int i=0;i<=h;++i){w.end[i]=u.end[i];w.below[i]=0;w.state[i]=2;}
    }
    __forceinline int cls(int i) const{return u.cls[i];}
    __forceinline int setup(int k,int a,int b)const{
        if constexpr(!SD)return 0;
        return a?d.change[k][cls(a)][cls(b)]:d.initial[k][cls(b)];
    }
    __forceinline int proc(int k,int i) const{return d.proc[cls(i)][k];}
    __forceinline int machine(int i) const{return i==z.x?z.m:u.mch[i];}
    __forceinline int wtj(int j)const{return j<ordinary?1:8;}
    __forceinline Cost cost(int j,int finish)const{return Cost(wtj(j))*max(0,finish-due[j]);}
    __forceinline bool stop(){
        if(limit&&micros(tic)>=limit){cutoff=true;++t.expired;return true;}
        return false;
    }
    __forceinline static bool any(const Bits& b){return (b.w[0]|b.w[1])!=0;}
    __forceinline int lca(int a,int b){
        if(a<0)return b;
        if(b<0)return a;
        while(a!=b){
            if(w.dep[a]>=w.dep[b])a=w.parent[a];else b=w.parent[b];
        }
        return a;
    }
    // Dominators in the surviving tight DAG, keeping frozen/external sources.
    // A terminal may be the second cut vertex itself.
    void cuts(int x){
        w.dep[0]=0;w.parent[0]=0;
        for(int i=h+1;i<=n;i++){
            w.remain[i].clear();
            int start=u.end[i]-u.dur[i],a=-1;
            if(i!=x){
                if(start==at)a=0;
                else for(int pred:{u.pj[i],u.pm[i]})if(u.end[pred]==start){
                    if(pred<=h)a=0;
                    else if(w.parent[pred]>=0)a=lca(a,pred);
                }
            }
            w.parent[i]=a;
            if(a>=0){
                w.dep[i]=w.dep[a]+1;
                int j=u.terminal[i];
                if(j>=0&&u.end[i]>due[j])w.remain[i].set(j);
            }
        }
        for(int i=n;i>h;--i){
            int a=w.parent[i];if(a>0)w.remain[a].join(w.remain[i]);
            w.joint[i]=((w.remain[i].w[0]&~u.must[i].w[0])|(w.remain[i].w[1]&~u.must[i].w[1]))!=0;
        }
    }
    __forceinline int left(int i,int x,int y)const{
        int a=u.pm[i];if(a==x||a==y)a=u.pm[a];if(a==x||a==y)a=u.pm[a];return a;
    }
    __forceinline int right(int i,int x,int y)const{
        int b=u.sm[i];if(b==x||b==y)b=u.sm[b];if(b==x||b==y)b=u.sm[b];return b;
    }
    Spot replace(int x,int y)const{return {x,y,u.mch[y],left(y,x,y),right(y,x,y)};}
    void detach(int i){
        int a=w.pm[i],b=w.sm[i];
        if(a)w.sm[a]=b;else w.head[u.mch[i]]=b;
        if(b)w.pm[b]=a;
        w.pm[i]=w.sm[i]=0;
    }
    void patch(int i){
        if(!i||i==z.y)return;
        int m=machine(i);
        w.dur[i]=proc(m,i)+setup(m,w.pm[i],i);
    }
    bool dfs(int i){
        if(w.state[i])return w.state[i]==2;
        w.state[i]=1;int a=u.pj[i],b=w.pm[i];
        if((w.state[a]!=2&&!dfs(a))||(w.state[b]!=2&&!dfs(b)))return false;
        w.state[i]=2;w.index[i]=++index;w.topo[index]=i;
        int start=max(at,max(w.end[a],w.end[b]));
        w.end[i]=start+w.dur[i];
        w.below[i]=i==z.y||w.below[a]||w.below[b];
        if constexpr(SD){
            w.ent[i]=start==at?0:w.end[a]==start?a:b;
            w.mass[i]=0;
        }
        return true;
    }
    // H retains y on its own job chain with the minimum eligible processing
    // time, and detaches y from all machines. No cycle is repaired by a gap.
    bool make(Spot s){
        ++t.blocks;
        z=s;int x=z.x,y=z.y;
        const size_t bytes=(n+1)*sizeof(int);
        memcpy(w.pm,u.pm,bytes);memcpy(w.sm,u.sm,bytes);memcpy(w.dur,u.dur,bytes);
        memcpy(w.head,u.first,d.m*sizeof(int));
        detach(x);detach(y);
        if(z.a)w.sm[z.a]=x;else w.head[z.m]=x;
        w.pm[x]=z.a;w.sm[x]=z.b;if(z.b)w.pm[z.b]=x;
        w.dur[y]=w.floorP[y];
        if constexpr(SD){patch(u.sm[x]);patch(u.sm[y]);patch(z.b);}
        patch(x);index=0;
        memset(w.state+h+1,0,n-h);
        for(int i=h+1;i<=n;++i)if(!w.state[i]&&!dfs(i)){++t.loops;return false;}
        relaxed=0;
        for(int j=0;j<d.n;++j){
            int v=u.last[j];relaxed+=cost(j,w.end[v]);
            if constexpr(SD)if(v>h&&w.end[v]>due[j])w.mass[v]=wtj(j);
        }
        return true;
    }
    // Mark ancestors of y. A single tight witness per job overestimates
    // the weight that a shortened successor can help, hence is safe.
    void prepare(){
        memset(w.above,0,n+1);w.above[z.y]=1;
        for(int r=index;r>=1;--r){
            int v=w.topo[r];
            if(w.above[v])w.above[u.pj[v]]=w.above[w.pm[v]]=1;
            if constexpr(SD)if(w.ent[v]>h)w.mass[w.ent[v]]+=w.mass[v];
        }
        w.above[0]=0;
    }
    __forceinline int read(int i)const{return w.seen[i]==id?w.label[i]:w.end[i];}
    __forceinline void put(Pending& q,int i){
        if(i)q.push(w.index[i]);
    }
    // Price by a signed update from the two changed rows, in H order.
    Cost real(int b,int finish,int db,Cost stopAt){
        ++t.priced;
        Pending q;q.reset();++id;
        int y=z.y;
        if(finish!=w.end[y])put(q,y);
        if(b)put(q,b);
        Cost val=relaxed;
        bool sign=SD&&b&&max(finish,w.end[u.pj[b]])+db<w.end[b];
        if(sign)++t.negative;
        while(q.top){
            int i=w.topo[q.pop()];++t.events;
            int f=i==y?finish:max(at,max(read(u.pj[i]),i==b?finish:read(w.pm[i])))+(i==b?db:w.dur[i]);
            if(f==w.end[i])continue;
            w.seen[i]=id;w.label[i]=f;
            int j=u.terminal[i];
            if(j>=0){
                val+=cost(j,f)-cost(j,w.end[i]);
                if(!sign&&val>=stopAt)return val;
            }
            put(q,u.sj[i]);put(q,w.sm[i]);
        }
        return val;
    }
    __forceinline Cost lb(int b,int finish,int db,int own)const{
        int relief=0;
        if constexpr(SD)if(b)relief=max(0,w.end[b]-max(finish,w.end[u.pj[b]])-db)*w.mass[b];
        // x may be downstream of y and use a different machine. This suffix
        // is recomputed in H with pure processing times only.
        return relaxed-relief+max<Cost>(0,cost(own,finish+suffix)-cost(own,w.end[u.last[own]]));
    }
    int suffix=0;
    void setupBound(){
        suffix=0;
        if(u.sj[z.y]){
            for(int i=u.sj[z.y];i;i=u.sj[i])suffix+=proc(machine(i),i);
        }
    }
    bool price(Spot s,bool pure=false){
        if(!make(s))return false;
        if(!SD&&relaxed>=pick.cost){++t.packed;return false;}
        prepare();setupBound();
        int y=s.y,own=u.job[y],r=max(at,w.end[u.pj[y]]);
        bool changed=false;
        for(auto [k,dt]:d.opts[cls(y)]){
            int a=u.tailFix[k],b=a?w.sm[a]:w.head[k];
            for(;;){
                if(w.below[a])break;
                if(!b||!w.above[b]){
                    int f=max(r,w.end[a])+setup(k,a,y)+dt;
                    int db=b?proc(k,b)+setup(k,y,b):0;
                    if(lb(b,f,db,own)>=pick.cost){
                        ++t.pruned;
                        if constexpr(!SD)break;
                    }else{
                        Cost val=real(b,f,db,pick.cost);
                        if(val<pick.cost){pick={s,k,a,b,val,pure};changed=true;}
                    }
                }
                if(!b)break;
                a=b;b=w.sm[b];
            }
        }
        return changed;
    }
    Plan decode(const Choice& c){
        require(make(c.fixed),"winner blocked");
        const auto& a=c.fixed;
        int y=a.y,b=c.b;
        int q=max(at,max(w.end[u.pj[y]],w.end[c.a]))+proc(c.k,y)+setup(c.k,c.a,y);
        int db=b?proc(c.k,b)+setup(c.k,y,b):0;
        require(real(b,q,db,BAD)==c.cost,"winner cost");
        Plan out=p;
        for(int i=h+1;i<=n;++i){
            Act& v=out[i-1];v.k=i==y?c.k:machine(i);
            v.end=read(i);v.start=v.end-(i==y?q-max(at,max(w.end[u.pj[y]],w.end[c.a])):i==b?db:w.dur[i]);
        }
        sort(out.begin()+h,out.end(),[](const Act& a0,const Act& a1){return tie(a0.start,a0.j)<tie(a1.start,a1.j);});
        return out;
    }
    template<class Fn> bool unhook(int x,int y,Fn callback){
        for(auto [k,dt]:d.opts[cls(x)]){
            int a=u.tailFix[k],b=a?u.sm[a]:u.first[k];
            for(;;){
                while(b==x||b==y)b=u.sm[b];
                if(callback(Spot{x,y,k,a,b}))return true;
                if(!b)break;
                a=b;b=u.sm[b];
            }
        }
        return false;
    }
    // Ranking alone is heuristic. No rejection is based on this score.
    __forceinline int rank(Spot s,int tx)const{
        int x=s.x,y=s.y;
        int hx=u.pj[x],hy=u.pj[y];
        int q=max(at,max(u.end[hx],u.end[s.a]))+tx+setup(s.m,s.a,x);
        int beg=max(at,u.end[hy]);
        int earlyY=beg+w.floorP[y];
        int benefit=(u.end[x]-q)*max(1,u.critical[x].count(ordinary,false));
        int before=x==u.pm[y]?u.end[x]:u.end[y];
        int freed=s.b?max(u.end[u.pj[s.b]],before)-max(u.end[u.pj[s.b]],q):0;
        if constexpr(SD)if(s.b)freed+=setup(s.m,y,s.b)-setup(s.m,x,s.b);
        int losing=max(0,q-beg);
        return benefit+freed+(u.end[y]-earlyY)*max(1,u.critical[y].count(ordinary,false))-losing;
    }
    bool solve(Tick begin,LL cap){
        tic=begin;limit=cap;
        if(!base||n-h<2)return false;
        VI order;order.reserve(n-h);
        for(int x=h+1;x<=n;++x)if(SD||u.priority[x])order.push_back(x);
        sort(order.begin(),order.end(),[&](int a,int b){
            return u.priority[a]!=u.priority[b]?u.priority[a]>u.priority[b]:a<b;
        });
        for(int x:order){
            if(stop())return false;
            ++t.anchors;
            if constexpr(!SD)cuts(x);
            int candidates=0;
            for(auto [k,dt]:d.opts[cls(x)]){
                for(int y=u.tailFix[k]?u.sm[u.tailFix[k]]:u.first[k];y;y=u.sm[y]){
                    if(y==x||u.sm[x]==y||u.pm[x]==y)continue;
                    if(!SD&&!any(u.must[x])&&!any(w.remain[y])){++t.discard;continue;}
                    Spot s=replace(x,y);
                    w.list[candidates++]={rank(s,dt),s};
                }
            }
            sort(w.list,w.list+candidates,[](const Probe& a,const Probe& b){
                return a.priority!=b.priority?a.priority>b.priority:a.s.y<b.s.y;});
            for(int i=0;i<candidates;++i){
                if(stop())return false;
                if(price(w.list[i].s))return true;
            }
            if constexpr(!SD){
                for(int y=x+1;y<=n;++y)if(w.joint[y]){
                    ++t.genuine;
                    if(unhook(x,y,[this](Spot s){
                        if(stop())return true;
                        ++t.special;
                        return price(s,true);
                    }))return !cutoff;
                }
            }
        }
        // For a noncritical x, y can dominate a late job, so its reverse
        // substitution must not be omitted when certifying this subspace.
        if constexpr(!SD){
            for(int y=h+1;y<=n;++y)if(any(u.must[y])){
                for(int x=h+1;x<=n;++x){
                    if(u.priority[x]||u.sm[x]==y||u.pm[x]==y)continue;
                    auto& options=d.opts[cls(x)];
                    if(!any_of(options.begin(),options.end(),[&](auto k){return k.first==u.mch[y];}))continue;
                    if(stop())return false;
                    ++t.simple;
                    if(price(replace(x,y)))return true;
                }
            }
        }
        return false;
    }
};
}
