#pragma once
#define NOMINMAX
#define WIN32_LEAN_AND_MEAN
#include "online.hpp"
#include <windows.h>
#include <memory>
namespace dyn {
using cr::Insert;
using cone::Pending;
using cone::get;
using cone::put;
using cone::total;
constexpr int NMAX=1024,JMAX=112,MMAX=64,BAD=100000000,NEG=-BAD;
enum Obj {TWT,WC,NU,CT};
inline char code(Obj g){return "TCUF"[g];}
inline Obj goal(char a){
    switch(a){case 'T':return TWT;case 'C':return WC;case 'U':return NU;case 'F':return CT;}
    throw runtime_error("goal");
}
template<Obj G> inline int wt(int j){return G==CT||j<ordinary?1:8;}
template<Obj G> inline int dueDate(const VI& d,int j){return (G==WC||G==CT)?0:d[j];}
template<Obj G> inline int fun(int e,int u){return G==NU?int(e>u):max(0,e-u);}
template<Obj G> Cost obj(const Shop& d,const VI& due,const Plan& plan){
    auto a=completion(d,plan);
    Cost v=0;
    for(int j=0;j<d.n;++j)v+=Cost(wt<G>(j))*fun<G>(a[j],dueDate<G>(due,j));
    return v;
}
struct alignas(32) Profile{int e[JMAX];};
struct Bits {
    uint64_t w[2];
    void join(const Bits& b){w[0]|=b.w[0];w[1]|=b.w[1];}
    void set(int j){w[j>>6]|=1ULL<<(j&63);}
    void clear(){w[0]=w[1]=0;}
    int count(int ordinaryEnd,bool allone) const{
        int sum=int(__popcnt64(w[0])+__popcnt64(w[1]));
        if(allone||!sum)return sum;
        int big=ordinaryEnd<64?int(__popcnt64(w[0]>>ordinaryEnd)+__popcnt64(w[1])):int(__popcnt64(w[1]>>(ordinaryEnd-64)));
        return sum+7*big;
    }
};
struct Op {
    LL rounds=0,candidates=0,scanned=0,skip=0,deleted=0,changed=0,probes=0,price=0,pruned=0;
    LL signedGap=0,viaJob=0,pushed=0,initial=0,refresh=0,dirty=0,patch=0,cert=0;
    LL moves=0,interrupted=0,disrupt=0,bounds=0,shortcut=0;
    void emit(ostream& o)const{
        for(auto k:{rounds,candidates,scanned,skip,deleted,changed,probes,price,pruned,signedGap,viaJob,pushed,initial,refresh,dirty,patch,cert,moves,interrupted,disrupt,bounds,shortcut})
            o<<','<<k;
    }
};
struct alignas(32) Reach{uint16_t e[MMAX];};
struct Test{Cost bound;int k,a,b,q,db,seq;};
struct Scratch {
    Profile raw[NMAX],local[NMAX],lb[NMAX];
    Reach ancestors[NMAX];
    int flags[NMAX],marked[NMAX],cls[NMAX],pos[NMAX];
    uint64_t drop[NMAX*8];
    int pj[NMAX],sj[NMAX],pm[NMAX],sm[NMAX],mch[NMAX],job[NMAX],end[NMAX],dur[NMAX],proc[NMAX],due[JMAX];
    int priority[NMAX],tailJob[NMAX],terminal[NMAX],c[NMAX],qual[NMAX],version[NMAX],latest[NMAX];
    int bestM[MMAX],first[MMAX],tailFix[MMAX],last[JMAX];
    Bits critical[NMAX],must[NMAX];
    int dom[NMAX],depth[NMAX];
    Test tests[NMAX+MMAX];
    Profile cap,weights,baseCap,dummy;
    int stride;
};
struct Direction {
    // Valid only within a single descent with unchanged fixed prefix and jobs.
    bool warm=false;
    int seed[5]{};
};
template<Obj G,bool SD> struct Scan {
    const Shop& d;const VI& dates;const Plan& p;const int h,now,N,J,M,W;
    Scratch& u;Op& op;const char method;
    const bool K,D,I,R,A;
    int x=0,hx=0,lx=0,rx=0,cx=0,own=0,ready=0,cd=0,delta=0,stamp=0;
    Cost base=0,del=0;
    Scan(const Shop& data,const VI& due,const Plan& state,int fixed,int start,Scratch& workspace,Op& meter,char algorithm):
       d(data),dates(due),p(state),h(fixed),now(start),N(int(p.size())),J(d.n),M(d.m),W((J+7)&~7),
       u(workspace),op(meter),method(algorithm),K(method=='K'||method=='D'),D(method=='D'),
       I(method=='I'),R(method=='R'),A(method=='G'){
        require(N<NMAX&&J<=JMAX&&M<=MMAX&&N>=h&&(K||I||R||A),"dimension or arm");
    }
    __forceinline int setup(int m,int a,int b)const{
        if constexpr(!SD)return 0;
        return a?d.change[m][u.cls[a]][u.cls[b]]:d.initial[m][u.cls[b]];
    }
    __forceinline Cost price(int j,int t)const{
        return Cost(u.weights.e[j])*fun<G>(t,u.due[j]);
    }
    __forceinline int capacity(int j,int t)const{
        if constexpr(G==NU)return t>u.due[j]?BAD:u.due[j];
        return max(t,u.due[j]);
    }
    __forceinline bool path(int a,int b)const{
        return a&&b&&u.ancestors[b].e[u.mch[a]]>=a;
    }
    __forceinline int rawIndex(int i)const{return u.pos[i];}
    __forceinline const int* original(int i)const{return u.raw[rawIndex(i)].e;}
    __forceinline int jm(int i)const{return u.sj[i]==x?lx:u.sj[i];}
    __forceinline int mm(int i)const{return u.sm[i]==x?cx:u.sm[i];}
    __forceinline int preJ(int i)const{return u.pj[i]==x?hx:u.pj[i];}
    __forceinline int preM(int i)const{return u.pm[i]==x?rx:u.pm[i];}
    __forceinline int length(int i)const{return i==cx?cd:u.dur[i];}
    __forceinline int jobOf(int i)const{return u.job[i];}
    __forceinline bool cycle(int a,int b)const{return path(lx,a)||path(b,hx);}
    __forceinline bool affected(int i)const{
        return path(i,x)||(SD&&delta&&path(i,cx));
    }
    void prepare(){
        ++op.rounds;
        memset(u.last,0,J*sizeof(int));memset(u.bestM,0,M*sizeof(int));
        memset(u.first,0,M*sizeof(int));memset(u.tailFix,0,M*sizeof(int));
        memset(u.version,0,(N+1)*sizeof(int));memset(u.marked,0,(N+1)*sizeof(int));
        memset(u.flags,0,(N+1)*sizeof(int));memset(u.ancestors,0,sizeof(Reach));
        memset(u.critical,0,(N+1)*sizeof(Bits));
        if(!SD&&K)memset(u.must,0,(N+1)*sizeof(Bits));
        u.pos[0]=u.end[0]=u.dur[0]=u.tailJob[0]=u.dom[0]=u.depth[0]=u.proc[0]=u.mch[0]=0;
        u.sj[0]=u.sm[0]=u.pm[0]=u.pj[0]=0;
        int offset[JMAX];offset[0]=1;
        for(int j=1;j<J;++j)offset[j]=offset[j-1]+int(d.jobs[j-1].size());
        for(int i=1;i<=N;++i){
            const auto& z=p[i-1];int j=z.j,m=z.k;
            u.pos[i]=offset[j]+z.o;
            u.job[i]=j;u.mch[i]=m;u.cls[i]=d.jobs[j][z.o];
            u.end[i]=z.end;u.dur[i]=z.end-z.start;
            u.proc[i]=SD?d.proc[u.cls[i]][m]:u.dur[i];
            int a=u.pj[i]=u.last[j],b=u.pm[i]=u.bestM[m];
            if(a)u.sj[a]=i;
            if(b)u.sm[b]=i;else u.first[m]=i;
            u.sj[i]=u.sm[i]=0;
            u.last[j]=u.bestM[m]=i;
            for(int w=0;w<M;w+=16){
                auto s=_mm256_load_si256((const __m256i*)(u.ancestors[a].e+w));
                auto v=_mm256_load_si256((const __m256i*)(u.ancestors[b].e+w));
                _mm256_store_si256((__m256i*)(u.ancestors[i].e+w),_mm256_max_epu16(s,v));
            }
            u.ancestors[i].e[m]=uint16_t(i);
            if(i<=h){u.tailFix[m]=i;continue;}
            require(z.start==max(now,max(u.end[a],u.end[b])),"noncompact");
            if(!SD&&K){
                int w=0;
                if(z.start>now){
                    if(u.end[a]==u.end[b]){
                        if(a>h&&b>h){
                            while(a!=b){
                                if(u.depth[a]>=u.depth[b])a=u.dom[a];else b=u.dom[b];
                            }
                            w=a;
                        }
                    }else{int q=u.end[a]>u.end[b]?a:b;if(q>h)w=q;}
                }
                u.dom[i]=w;u.depth[i]=u.depth[w]+1;
            }
        }
        for(int j=0;j<W;++j){
            u.raw[0].e[j]=u.local[0].e[j]=u.lb[0].e[j]=u.dummy.e[j]=NEG;
            u.weights.e[j]=j<J?wt<G>(j):0;
            u.baseCap.e[j]=0;
            if(j>=J)continue;
            int t=u.last[j];
            u.due[j]=dueDate<G>(dates,j);
            u.baseCap.e[j]=capacity(j,u.end[t]);
            base+=price(j,u.end[t]);
            if(t>h&&u.end[t]>u.due[j]){
                u.critical[t].set(j);
                if(!SD&&K)u.must[t].set(j);
            }
        }
        for(int i=N;i>h;--i){
            u.tailJob[i]=u.proc[i]+u.tailJob[u.sj[i]];
            u.terminal[i]=u.sj[i]?-1:jobOf(i);
            int t=u.end[i]-u.dur[i];
            for(int a:{u.pj[i],u.pm[i]})if(a>h&&u.end[a]==t)u.critical[a].join(u.critical[i]);
            if(!SD&&K)u.must[u.dom[i]].join(u.must[i]);
            u.priority[i]=u.critical[i].count(ordinary,G==CT)*u.dur[i];
        }
    }
    VI order()const{
        VI ids;ids.reserve(N-h);
        for(int i=h+1;i<=N;++i)if(SD||u.priority[i]>0)ids.push_back(i);
        sort(ids.begin(),ids.end(),[&](int a,int b){
             return u.priority[a]!=u.priority[b]?u.priority[a]>u.priority[b]:a<b;});
        return ids;
    }
    // Inclusive duration profile. NEG is canonical, also for absent paths
    // in a dirty row, so unchanged rows can stop propagation by equality.
    template<bool check> __forceinline bool row(int *dest,const int *s,const int *m,int len,int term)const{
        auto change=_mm256_setzero_si256();
        auto minus=_mm256_set1_epi32(NEG),add=_mm256_set1_epi32(len);
        for(int j=0;j<W;j+=8){
            auto best=_mm256_max_epi32(get(s+j),get(m+j));
            auto v=_mm256_blendv_epi8(minus,_mm256_add_epi32(best,add),_mm256_cmpgt_epi32(best,minus));
            if(unsigned(term-j)<8U){
                auto b=_mm256_cmpeq_epi32(_mm256_set1_epi32(term-j),_mm256_setr_epi32(0,1,2,3,4,5,6,7));
                v=_mm256_blendv_epi8(v,add,b);
            }
            if constexpr(check)change=_mm256_or_si256(change,_mm256_xor_si256(v,get(dest+j)));
            put(dest+j,v);
        }
        if constexpr(check)return !_mm256_testz_si256(change,change);
        return true;
    }
    void profiles(const Direction& state){
        if(!(K||A))return;
        if(!SD&&K){
            int active=N-h;
            int stride=(active+63)>>6;
            u.stride=(stride>8?0:stride);
            if(u.stride){
                memset(u.drop,0,sizeof(uint64_t)*stride*active);
                for(int i=N;i>h;--i){
                    int a=u.dom[i];
                    if(!a)continue;
                    int k=i-h-1;
                    auto s=u.drop+k*stride,r=u.drop+(a-h-1)*stride;
                    r[k>>6]|=1ULL<<(k&63);
                    for(int w=k>>6;w<stride;++w)r[w]|=s[w];
                }
            }
        }
        bool change=D&&state.warm;
        if(change){
            memset(u.qual,0,(N+1)*sizeof(int));
            for(int s:state.seed)u.qual[s]=1;
        }
        for(int i=N;i>h;--i){
            int key=rawIndex(i);
            if(change&&!u.qual[key])continue;
            int *r=u.raw[key].e;
            auto a=original(u.sj[i]),b=original(u.sm[i]);
            if(change){
                ++op.refresh;
                if(row<true>(r,a,b,u.dur[i],u.terminal[i])){
                    ++op.dirty;
                    u.qual[rawIndex(u.pm[i])]=1;u.qual[rawIndex(u.pj[i])]=1;
                }
            }else{++op.initial;row<false>(r,a,b,u.dur[i],u.terminal[i]);}
        }
    }
    Direction advance(const Insert& v)const{
        Direction next;
        next.warm=D;
        if(D){
            int i=0;
            for(int k:{v.x,u.pm[v.x],v.a,SD?u.sm[v.x]:0,SD?v.b:0})
                next.seed[i++]=rawIndex(k);
        }
        return next;
    }
    void bind(int k){
        x=k;hx=u.pj[x];lx=u.sj[x];rx=u.pm[x];cx=u.sm[x];
        own=jobOf(x);ready=max(now,u.end[hx]);
        cd=cx?setup(u.mch[x],rx,cx)+u.proc[cx]:0;delta=cd-u.dur[cx];
    }
    bool enough(Cost target)const{
        if constexpr(SD)return true;
        int tmin=u.dur[x];
        for(auto [k,t]:d.opts[u.cls[x]])tmin=min(tmin,t);
        int s=max(now,u.end[rx]);
        if(cx&&u.pj[cx]&&!path(x,u.pj[cx]))s=max(s,u.end[u.pj[cx]]);
        Cost win=0;
        for(int q=0;q<(J+63)/64;++q){
            uint64_t bits=u.must[x].w[q];
            while(bits){
                unsigned long idx;_BitScanForward64(&idx,bits);bits&=bits-1;
                int j=64*q+int(idx);
                int job=ready+tmin+((!lx&&own==j)?0:original(lx)[j]);
                int t=max(job,s+original(cx)[j]);
                win+=price(j,u.end[u.last[j]])-price(j,max(0,t));
                if(win>base-target)return true;
            }
        }
        return false;
    }
    __forceinline void update(int j,int t){
        int before=u.end[u.last[j]];
        del+=price(j,t)-price(j,before);u.cap.e[j]=capacity(j,t);
    }
    void remove(){
        ++op.deleted;
        memcpy(u.c,u.end,(N+1)*sizeof(int));memcpy(u.cap.e,u.baseCap.e,W*sizeof(int));
        del=base;
        if(!lx){
            update(own,u.end[hx]);
            if(!I){fill_n(u.dummy.e,W,NEG);u.dummy.e[own]=0;}
        }
        if(!SD&&K&&u.stride){
            auto p0=u.drop+(x-h-1)*u.stride;
            for(int w=(x-h-1)>>6;w<u.stride;++w){
                uint64_t mask=p0[w];
                while(mask){
                    unsigned long pos;_BitScanForward64(&pos,mask);mask&=mask-1;
                    int i=h+1+(w<<6)+int(pos);
                    int t=max(now,max(u.c[preJ(i)],u.c[preM(i)]))+u.dur[i];
                    u.c[i]=t;++op.changed;
                    if(u.terminal[i]>=0)update(u.terminal[i],t);
                }
            }
            return;
        }
        Pending q;q.reset();
        if(lx)q.push(lx);
        if(cx)q.push(cx);
        while(q.top){
            int i=q.pop();
            int t=max(now,max(u.c[preJ(i)],u.c[preM(i)]))+length(i);
            if(t==u.end[i])continue;
            u.c[i]=t;++op.changed;
            if(u.terminal[i]>=0)update(u.terminal[i],t);
            if(u.sm[i])q.push(u.sm[i]);
            if(u.sj[i])q.push(u.sj[i]);
        }
    }
    // Across candidate gaps only b, the new machine successor, changes
    // duration again. A negative change can improve a previously untouched job.
    __forceinline int read(int i)const{return u.version[i]==stamp?u.latest[i]:u.c[i];}
    // Monotone special case shared by all incremental evaluators. Only
    // queue a child when its availability is strictly later.
    __forceinline void push(Pending& queue,int i,int at){
        if(!i)return;
        int t=at+length(i);
        if(t<=u.c[i])return;
        if(u.version[i]!=stamp){
            u.version[i]=stamp;u.latest[i]=t;queue.push(i);
        }else u.latest[i]=max(u.latest[i],t);
    }
    Cost increase(int b,int qtime,Cost cutoff){
        ++stamp;Pending heap;heap.reset();
        Cost cost=del;
        if(lx)push(heap,lx,qtime);else cost+=price(own,qtime)-price(own,u.c[hx]);
        if(b)push(heap,b,qtime);
        while(heap.top){
            int i=heap.pop(),t=u.latest[i];++op.pushed;
            int j=u.terminal[i];
            if(j>=0){
                cost+=price(j,t)-price(j,u.c[i]);
                if(cost>=cutoff)return cost;
            }
            push(heap,jm(i),t);push(heap,mm(i),t);
        }
        return cost;
    }
    Cost propagate(int b,int qtime,int db,Cost cutoff,bool sign){
        if(!SD||!b||db==length(b))return increase(b,qtime,cutoff);
        ++stamp;Pending heap;heap.reset();
        if(lx)heap.push(lx);
        if(b)heap.push(b);
        Cost cost=del;
        if(!lx)cost+=price(own,qtime)-price(own,u.c[hx]);
        while(heap.top){
            int i=heap.pop();++op.pushed;
            int a=i==lx?qtime:read(preJ(i)),m=i==b?qtime:read(preM(i));
            int t=max(now,max(a,m))+(i==b?db:length(i));
            if(t==u.c[i])continue;
            u.latest[i]=t;u.version[i]=stamp;
            int j=u.terminal[i];
            if(j>=0){
                cost+=price(j,t)-price(j,u.c[i]);
                if(!sign&&cost>=cutoff)return cost;
            }
            if(jm(i))heap.push(jm(i));
            if(mm(i))heap.push(mm(i));
        }
        return cost;
    }

const int* patch(int i){
        if(!affected(i))return original(i);
        if(u.marked[i]==x)return u.local[i].e;
        u.marked[i]=x;++op.patch;
        auto a=patch(jm(i)),b=patch(mm(i));
        row<false>(u.local[i].e,a,b,length(i),jm(i)?-1:jobOf(i));
        return u.local[i].e;
    }
    void allRows(){
        for(int i=N;i>h;--i)if(i!=x){
            ++op.patch;
            row<false>(u.local[i].e,u.local[jm(i)].e,u.local[mm(i)].e,length(i),jm(i)?-1:jobOf(i));
        }
    }
    // Lower tail for G. Terminals not reachable from x cannot lose an
    // old path. If i could reach c but not x, only a duration shift can
    // shorten a path. Otherwise use surviving boundary paths plus job order.
    const int* lower(int i){
        if(!affected(i))return original(i);
        if(u.flags[i]==x)return u.lb[i].e;
        ++op.bounds;u.flags[i]=x;
        auto *out=u.lb[i].e;auto v=original(i),removed=original(x);
        int a=jm(i),b=mm(i),t=length(i);
        auto source=[&](int s)->const int*{
            if(!affected(s))return original(s);
            if(s==cx||s==lx)return lower(s);
            return original(0);
        };
        auto ta=source(a),tb=source(b);
        bool via=path(i,x);
        auto nil=_mm256_set1_epi32(NEG),shift=_mm256_set1_epi32(min(0,delta));
        auto lenV=_mm256_set1_epi32(t);
        for(int j=0;j<W;j+=8){
            auto saved=via?_mm256_blendv_epi8(get(v+j),nil,_mm256_cmpgt_epi32(get(removed+j),nil)):
                           _mm256_max_epi32(nil,_mm256_add_epi32(get(v+j),shift));
            auto keep=_mm256_max_epi32(get(ta+j),get(tb+j));
            auto d0=_mm256_blendv_epi8(nil,_mm256_add_epi32(keep,lenV),_mm256_cmpgt_epi32(keep,nil));
            put(out+j,_mm256_max_epi32(d0,saved));
        }
        int j=jobOf(i);
        int chain=t+u.tailJob[a];
        if(j==own&&i!=hx&&path(i,x))chain-=u.proc[x];
        if(!a)chain=t;
        out[j]=max(out[j],chain);
        return out;
    }
    // Common score for all separable objectives, in the region where the
    // deletion graph gives a componentwise lower envelope.
    __forceinline Cost assess(const int* a,int q,const int* b,int time)const{
        auto x0=_mm256_set1_epi32(q),y0=_mm256_set1_epi32(time);
        auto zero=_mm256_setzero_si256(),acc=zero;
        for(int j=0;j<W;j+=8){
            auto top=_mm256_max_epi32(_mm256_add_epi32(get(a+j),x0),_mm256_add_epi32(get(b+j),y0));
            auto v=_mm256_sub_epi32(top,get(u.cap.e+j));
            if constexpr(G==NU)
                acc=_mm256_add_epi32(acc,_mm256_and_si256(_mm256_cmpgt_epi32(v,zero),get(u.weights.e+j)));
            else
                acc=_mm256_add_epi32(acc,_mm256_mullo_epi32(_mm256_max_epi32(v,zero),get(u.weights.e+j)));
        }
        return del+total(acc);
    }
    struct Release{int t;bool sign,hard;};
    __forceinline Release release(int b,int q,int db)const{
        if(!SD||!b||db==length(b))return {q,false,false};
        int adjusted=max(q,u.c[preJ(b)])+db-length(b);
        bool neg=adjusted<u.c[b]-length(b);
        bool ambiguous=b!=lx&&path(lx,b);
        return {adjusted,neg,ambiguous};
    }
    template<char Mode> const int* profile(int i){
        if constexpr(Mode=='K')return patch(i);
        else if constexpr(Mode=='G')return lower(i);
        else return u.local[i].e;
    }
    template<char Mode> Cost label(int b,int q,Release z){
        auto a=lx?profile<Mode>(lx):u.dummy.e;
        if(b==lx&&b!=0)return assess(a,z.t,original(0),0);
        auto t=profile<Mode>(b);
        return assess(a,q,t,z.t);
    }
    // Direct checks for all legal gaps, including gaps pruned in production.
    Cost inspect(int b,int q,int db){
        auto z=release(b,q,db);
        if(!z.sign&&!z.hard){
            Cost a=label<'K'>(b,q,z);
            require(a==propagate(b,q,db,BAD,false),"positive profile mismatch");
            require(label<'G'>(b,q,z)<=a,"lower exceeds exact");
            return a;
        }
        return propagate(b,q,db,BAD,z.sign);
    }
    void visit(int k0,Insert& best){
        ++op.scanned;bind(k0);
        if(K&&!enough(best.cost)){++op.skip;return;}
        remove();
        if(!SD&&del>=best.cost){++op.pruned;return;}
        if(R&&del<best.cost)allRows();
        int backlog=0;
        const int* firstLine=nullptr;
        if(!SD&&K)firstLine=lx?original(lx):u.dummy.e;
        for(auto [m,t]:d.opts[u.cls[x]]){
            int a=max(u.tailFix[m],int(u.ancestors[hx].e[m]));
            int b=a?u.sm[a]:u.first[m];
            for(;;){
                if(b==x)b=cx;
                if(path(lx,a))break;
                if(SD||!b||u.c[b]>ready){
                    int launch=max(ready,u.c[a]);
                    int q0=launch+t;
                    int lowest=q0+u.tailJob[lx];
                    if(price(own,lowest)>=best.cost)break;
                    int q=q0+setup(m,a,x);
                    int db=b?u.proc[b]+setup(m,x,b):0;
                    auto z=release(b,q,db);
                    ++op.probes;
                    if(z.sign||del<best.cost){
                        if(z.sign)++op.signedGap;
                        if(z.hard)++op.viaJob;
                        bool possible=true;
                        if(!z.sign){
                            int c0=lx?u.c[u.last[own]]:u.c[hx];
                            if(del+max<Cost>(0,price(own,q+u.tailJob[lx])-price(own,c0))>=best.cost){
                                if(!SD)break;
                                possible=false;
                            }
                            if(!SD&&K&&assess(firstLine,q,original(0),0)>=best.cost)break;
                        }
                        if(possible){
                            if(A){
                                Cost low=z.sign?0:(z.hard?del:label<'G'>(b,q,z));
                                if(low<best.cost){
                                    u.tests[backlog]={low,m,a,b,q,db,backlog};
                                    ++backlog;
                                }else ++op.pruned;
                            }else{
                                ++op.price;
                                Cost v;
                                if(I||z.sign||z.hard)v=propagate(b,q,db,best.cost,z.sign);
                                else if(K){
                                    if(!SD&&path(b,x)&&label<'G'>(b,q,z)>=best.cost)v=best.cost;
                                    else v=label<'K'>(b,q,z);
                                }else v=label<'R'>(b,q,z);
                                if(v<best.cost){
                                    best={x,m,a,b,q,v};
                                    if(z.sign)++op.shortcut;
                                }
                            }
                        }
                    }else ++op.pruned;
                }
                if(!b)break;
                a=b;b=u.sm[a];
            }
        }
        if(!backlog)return;
        sort(u.tests,u.tests+backlog,[](const Test& a,const Test& b){
            return a.bound!=b.bound?a.bound<b.bound:a.seq<b.seq;
        });
        int winner=-1;
        for(int k=0;k<backlog;++k){
            auto v=u.tests[k];
            if(v.bound>best.cost)break;
            bool tie=winner>=0&&v.seq<winner;
            if(!tie&&v.bound==best.cost)continue;
            ++op.price;
            auto z=release(v.b,v.q,v.db);
            Cost t=propagate(v.b,v.q,v.db,best.cost+int(tie),z.sign);
            if(t<best.cost||(tie&&t==best.cost)){
                best={x,v.k,v.a,v.b,v.q,t};winner=v.seq;
            }
        }
    }
    Insert choose(const Direction& state,Tick tic,LL limit){
        prepare();auto list=order();
        op.candidates+=list.size();
        Insert best;best.cost=base;
        if(base&&!list.empty()){
            profiles(state);
            for(int i:list){
                if(limit>0&&micros(tic)>=limit){++op.interrupted;return best;}
                visit(i,best);
                if(best.x){++op.moves;return best;}
            }
        }
        ++op.cert;
        return best;
    }
    Plan apply(const Insert& v){
        bind(v.x);
        Plan next=p;
        Act& a=next[x-1];
        a.k=v.k;a.end=v.q;
        a.start=a.end-d.proc[u.cls[x]][v.k]-setup(v.k,v.a,x);
        for(int i=0;i<=h;++i)u.c[i]=u.end[i];
        for(int i=h+1;i<=N;++i)if(i!=x){
            int j=i==lx?v.q:u.c[preJ(i)];
            int k=i==v.b?v.q:u.c[preM(i)];
            Act& y=next[i-1];
            y.start=max(now,max(j,k));
            int dur=i==v.b?u.proc[i]+setup(v.k,x,i):length(i);
            y.end=u.c[i]=y.start+dur;
        }
        sort(next.begin()+h,next.end(),[](const auto& a0,const auto& b0){
            return tie(a0.start,a0.j)<tie(b0.start,b0.j);
        });
        return next;
    }
};
}
