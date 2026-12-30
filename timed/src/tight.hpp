
#pragma once


#include "solver.hpp"
#include "witness.hpp"
#include "relocate.hpp"
#include <intrin.h>
#include <immintrin.h>
#include <cstring>
namespace cone {
using cr::Insert;
constexpr int MAXN=1024,MAXJ=48,MAXM=16,NEG=-100000000;
struct Counts {
    LL scanned=0,dropped=0,partial=0,delTouched=0,delChanged=0,legalProbes=0;
    LL monotone=0,exact=0,ancestor=0,guarded=0,repairs=0,repaired=0,columns=0;
    LL pushed=0,early=0,lower=0,checks=0,postponed=0,skipped=0;
    void print(ostream& o)const{
        for(LL k:{scanned,dropped,partial,delTouched,delChanged,legalProbes,monotone,exact,ancestor,
            guarded,repairs,repaired,columns,pushed,early,lower,checks,postponed,skipped})o<<","<<k;
    }
};
struct Pending {
    uint64_t word[MAXN/64];
    unsigned top;
    void reset(){top=0;}
    __forceinline void push(int u){
        int w=u>>6;
        uint64_t bit=1ULL<<(u&63);
        unsigned mark=1u<<w;
        if(top&mark)word[w]|=bit;
        else{word[w]=bit;top|=mark;}
    }
    __forceinline int pop(){
        unsigned long w,i;
        _BitScanForward(&w,top);
        uint64_t a=word[w];
        _BitScanForward64(&i,a);
        if(!(word[w]=a&(a-1)))top&=top-1;
        return int(64*w+i);
    }
};
struct alignas(32) Profile {int e[MAXJ];};
struct alignas(32) Reach {uint16_t e[MAXM];};
__forceinline __m256i get(const int* p){return _mm256_load_si256((const __m256i*)p);}
__forceinline void put(int* p,__m256i v){_mm256_store_si256((__m256i*)p,v);}
__forceinline int total(__m256i v){
    auto z=_mm_add_epi32(_mm256_castsi256_si128(v),_mm256_extracti128_si256(v,1));
    z=_mm_add_epi32(z,_mm_srli_si128(z,8));
    z=_mm_add_epi32(z,_mm_srli_si128(z,4));
    return _mm_cvtsi128_si32(z);
}

// once; construction, all resets and inverse reachability are timed per scan.
struct Base {
    const Shop& d;
    const VI& due;
    const Plan& p;
    int h,now,N,J;
    int pj[MAXN],pm[MAXN],sj[MAXN],sm[MAXN],len[MAXN],last[MAXJ],dom[MAXN],potential[MAXN],depth[MAXN];
    int headMachine[MAXM],frozenTail[MAXM],weightV[MAXJ];
    std::array<int,MAXN> end,c;
    Cost base=0;
    Base(const Shop& data,const VI& dates,const Plan& plan,int fixed,int at):
        d(data),due(dates),p(plan),h(fixed),now(at),N(int(plan.size())),J(d.n){
        require(N<MAXN&&J<=MAXJ&&d.m<=MAXM,"CR03 dimension");
        int prev[MAXM]={};
        memset(last,0,J*sizeof(int));
        memset(headMachine,0,d.m*sizeof(int));
        memset(frozenTail,0,d.m*sizeof(int));
        memset(potential,0,sizeof(int)*(N+1));
        depth[0]=len[0]=end[0]=0;
        sj[0]=sm[0]=dom[0]=0;
        for(int i=1;i<=N;++i){
            auto& y=p[i-1];
            int j=y.j,k=y.k;
            end[i]=y.end;
            len[i]=y.end-y.start;
            int a=pj[i]=last[j],b=pm[i]=prev[k];
            if(a)sj[a]=i;
            if(b)sm[b]=i;
            else headMachine[k]=i;
            sj[i]=sm[i]=0;
            prev[k]=last[j]=i;
            if(i<=h){frozenTail[k]=i;continue;}
            require(y.start==max(now,max(end[a],end[b])),"compact");
            int w=0;
            if(cr::mode=='K'&&y.start>now){
                if(end[a]==end[b]){
                    if(a>h&&b>h){
                        while(a!=b){
                            if(depth[a]>=depth[b])a=dom[a];
                            else b=dom[b];
                        }
                        w=a;
                    }
                }else{
                    int winner=end[a]>end[b]?a:b;
                    if(winner>h)w=winner;
                }
            }
            dom[i]=w;
            depth[i]=1+depth[w];
        }
        for(int j=0;j<J;++j){
            int t=last[j],w=weightV[j]=weight(j,J-1);
            if(end[t]>due[j]){
                base+=Cost(w)*(end[t]-due[j]);
                if(t>h)potential[t]+=w;
            }
        }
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
    }
    Plan apply(const Insert& choice){
        c[0]=0;int x=choice.x;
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
    VI priority()const{
        VI v;
        v.reserve(N-h);
        for(int i=h+1;i<=N;++i)if(potential[i]>0)v.push_back(i);
        sort(v.begin(),v.end(),[&](int x,int y){
            const int a=potential[x]*len[x],b=potential[y]*len[y];
            return a!=b?a>b:x<y;
        });
        return v;
    }
};
struct Engine : Base {
    Counts op;
    int width,x,own,hx,rx,lx,cx,ready;
    int tailJob[MAXN],terminal[MAXN],jidx[MAXN],mach[MAXN];
    int stamp[MAXN],late[MAXN];
    uint32_t version=0;
    Reach ancestors[MAXN];
    Profile init,limits,weights;
    Cost del;
    int marker[MAXN];
    Profile raw[MAXN],patched[MAXN],dummy;
    const int *lrow;
    bool hasTails;
    Engine(const Shop& shop,const VI& dates,const Plan& plan,int fixed,int at):
            Base(shop,dates,plan,fixed,at){
        require(N<MAXN&&J<=MAXJ&&d.m<=MAXM,"CR03 dimension");
        width=(J+7)&~7;
    }
    void prepare(bool tails){
        hasTails=tails;
        auto zero=_mm256_setzero_si256();
        _mm256_store_si256((__m256i*)ancestors[0].e,zero);
        memset(stamp,0,(N+1)*sizeof(int));
        memset(marker,0,(N+1)*sizeof(int));
        for(int j=0;j<width;++j){
            init.e[j]=j<J?max(due[j],end[last[j]]):0;
            weights.e[j]=j<J?weightV[j]:0;
            raw[0].e[j]=dummy.e[j]=NEG;
        }
        tailJob[0]=mach[0]=0;
        for(int i=1;i<=N;++i){
            int k=mach[i]=p[i-1].k;
            int j=jidx[i]=p[i-1].j;
            terminal[i]=last[j]==i?j:-1;
            auto a=_mm256_load_si256((const __m256i*)ancestors[pj[i]].e);
            auto b=_mm256_load_si256((const __m256i*)ancestors[pm[i]].e);
            _mm256_store_si256((__m256i*)ancestors[i].e,_mm256_max_epu16(a,b));
            ancestors[i].e[k]=uint16_t(i);
        }
        for(int i=N;i>0;--i){
            tailJob[i]=len[i]+tailJob[sj[i]];
            if(!tails)continue;
            auto v=_mm256_set1_epi32(len[i]);
            for(int j=0;j<width;j+=8)
                put(raw[i].e+j,_mm256_add_epi32(v,_mm256_max_epi32(get(raw[sj[i]].e+j),get(raw[sm[i]].e+j))));
            if(terminal[i]>=0)raw[i].e[terminal[i]]=len[i];
        }
    }
    // True including a zero-length path. An operation on k is a predecessor
    // exactly when it is no later than the latest reachable k-operation.
    __forceinline bool path(int a,int b)const{
        return a!=0&&ancestors[b].e[mach[a]]>=a;
    }
    __forceinline bool invalid(int a,int b)const{
        return path(lx,a)||path(b,hx);
    }
    __forceinline int jm(int i)const{return sj[i]==x?lx:sj[i];}
    __forceinline int mm(int i)const{return sm[i]==x?cx:sm[i];}
    void bind(int u){
        x=u;own=jidx[x];hx=pj[x];rx=pm[x];lx=sj[x];cx=sm[x];ready=max(now,end[hx]);
    }
    __forceinline void finish(int j,int completion){
        int k=max(due[j],completion);
        del+=Cost(k-limits.e[j])*weightV[j];
        limits.e[j]=k;
    }
    // Reconstruct the deletion baseline, only visiting the two initial
    // successors and the children of strictly earlier operations.
    void removeCurrent(){
        ++op.scanned;
        memcpy(c.data(),end.data(),sizeof(int)*(N+1));
        memcpy(limits.e,init.e,sizeof(int)*width);
        del=base;
        Pending q;q.reset();
        if(lx)q.push(lx);else finish(own,end[hx]);
        if(cx)q.push(cx);
        while(q.top){
            int i=q.pop();
            ++op.delTouched;
            int a=pj[i]==x?hx:pj[i],b=pm[i]==x?rx:pm[i];
            int t=max(now,max(c[a],c[b]))+len[i];
            if(t==end[i])continue;
            c[i]=t;++op.delChanged;
            if(terminal[i]>=0)finish(terminal[i],t);
            if(sj[i])q.push(sj[i]);
            if(sm[i])q.push(sm[i]);
        }
        if(hasTails){
            if(lx)lrow=raw[lx].e;
            else{
                for(int j=0;j<width;j+=8)put(dummy.e+j,_mm256_set1_epi32(NEG));
                dummy.e[own]=0;lrow=dummy.e;
            }
        }
    }
    __forceinline void signal(int i,int t,Pending& q){
        if(!i)return;
        int z=t+len[i];
        if(z<=c[i])return;
        if((uint32_t)stamp[i]!=version){
            stamp[i]=int(version);late[i]=z;q.push(i);
        }else if(z>late[i])late[i]=z;
    }
    // Propagate only actual delays. A peak which cannot beat 'cut' may
    // terminate immediately. For diagnostics pass a nonbinding cut.
    Cost increase(int b,int t,Cost cut){
        ++op.checks;
        ++version;
        Pending q;q.reset();
        Cost val=del;
        if(lx)signal(lx,t,q);
        else val+=Cost(weightV[own])*max(0,t-limits.e[own]);
        if(b)signal(b,t,q);
        while(q.top){
            int i=q.pop();
            ++op.pushed;
            int e=late[i],j=terminal[i];
            if(j>=0){
                val+=Cost(weightV[j])*max(0,e-limits.e[j]);
                if(val>=cut){++op.early;return val;}
            }
            signal(jm(i),e,q);
            signal(mm(i),e,q);
        }
        return val;
    }
    __forceinline Cost ownBound(int t)const{
        return del+Cost(weightV[own])*max(0,t+tailJob[lx]-limits.e[own]);
    }
    // The same machine order, release dominance, acyclicity and pure
    // job-chain bound for I, G and K. Only a monotone lower bound may break.
    template<class Action>
    void feasible(Insert& best,Action& take){
        if(del>=best.cost){++op.dropped;return;}
        auto& z=p[x-1];
        for(auto [k,duration]:d.opts[d.jobs[z.j][z.o]]){
            // All machine operations up to this point complete by job
            // readiness, or are frozen. This jump is common to K, I and G.
            int pred=max(frozenTail[k],int(ancestors[hx].e[k]));
            int b=pred?sm[pred]:headMachine[k];
            while(true){
                if(b==x)b=cx;
                if(!b||c[b]>ready){
                    if(path(lx,pred))break;
                    int t=max(ready,c[pred])+duration;
                    if(ownBound(t)>=best.cost){++op.monotone;break;}
                    ++op.legalProbes;
                    if(!take(k,pred,b,t,best))break;
                }
                if(!b)break;
                pred=b;b=sm[b];
            }
        }
    }
    void incremental(int u,Insert& best){
        bind(u);removeCurrent();
        auto run=[&](int k,int a,int b,int t,Insert& ans){
            Cost val=increase(b,t,ans.cost);
            if(val<ans.cost)ans={x,k,a,b,t,val};
            return true;
        };
        feasible(best,run);
    }
    // K kernels defined below.
    uint64_t protectedBy[MAXN];
    // Positive processing times imply that, after deleting x, the nodes
    // finishing strictly earlier are EXACTLY the strict dominator descendants.
    // Materialize this for at most eight 64-bit words. The sparse queue is
    // still available for larger inputs. No quadratic unbounded storage.
    uint64_t dropBits[MAXN*8];
    int stride;
    void buildDrop(){
        int n=N-h;
        stride=(n+63)>>6;
        if(!stride||stride>8){stride=0;return;}
        memset(dropBits,0,sizeof(uint64_t)*stride*n);
        for(int i=N;i>h;--i){
            int parent=dom[i];
            if(!parent)continue;
            int k=i-h-1;
            uint64_t *a=dropBits+stride*k,*b=dropBits+stride*(parent-h-1);
            b[k>>6]|=uint64_t(1)<<(k&63);
            for(int w=k>>6;w<stride;++w)b[w]|=a[w];
        }
    }
    void deleteMarked(){
        if(!stride){removeCurrent();return;}
        ++op.scanned;
        memcpy(c.data(),end.data(),sizeof(int)*(N+1));
        memcpy(limits.e,init.e,sizeof(int)*width);
        del=base;
        if(lx)lrow=raw[lx].e;
        else{
            finish(own,end[hx]);
            for(int j=0;j<width;j+=8)put(dummy.e+j,_mm256_set1_epi32(NEG));
            dummy.e[own]=0;lrow=dummy.e;
        }
        // Iterate marked descendants directly, in topological order.
        const auto *bits=dropBits+stride*(x-h-1);
        for(int k=(x-h-1)>>6;k<stride;++k){
            uint64_t row=bits[k];
            int count=int(__popcnt64(row));
            op.delChanged+=count;op.delTouched+=count;
            while(row){
                unsigned long b0;
                _BitScanForward64(&b0,row);
                row&=row-1;
                int i=h+1+k*64+int(b0);
                int u=pj[i]==x?hx:pj[i],v=pm[i]==x?rx:pm[i];
                c[i]=max(now,max(c[u],c[v]))+len[i];
                if(terminal[i]>=0)finish(terminal[i],c[i]);
            }
        }
    }
    void buildK(bool marked=true){
        prepare(true);
        if(marked)buildDrop();
        memset(protectedBy,0,(N+1)*sizeof(uint64_t));
        for(int j=0;j<J;++j)if(end[last[j]]>due[j]&&last[j]>h)
            protectedBy[last[j]]|=1ULL<<j;
        for(int i=N;i>h;--i)protectedBy[dom[i]]|=protectedBy[i];
    }
    // One mandatory path from each exit suffices for a safe savings cap.
    // Include an unaffected job predecessor of cx, when available.
    bool enough(Cost upper)const{
        auto& y=p[x-1];
        const auto& opts=d.opts[d.jobs[y.j][y.o]];
        int shortest=len[x];
        for(auto [k,t]:opts)shortest=min(shortest,t);
        int front=ready+shortest;
        int release=max(now,end[rx]);
        if(cx&&pj[cx]&&!path(x,pj[cx]))release=max(release,end[pj[cx]]);
        Cost credit=0;
        uint64_t bits=protectedBy[x];
        while(bits){
            unsigned long j;
            _BitScanForward64(&j,bits);
            bits&=bits-1;
            int viaJob=(!lx&&j==unsigned(own))?front:front+raw[lx].e[j];
            int viaMachine=release+raw[cx].e[j];
            int lo=max(due[j],max(viaJob,viaMachine));
            credit+=Cost(weightV[j])*max(0,end[last[j]]-lo);
            if(credit>base-upper)return true;
        }
        return false;
    }
    // A row is repaired only if a surviving gap asks for it. Recursion stops
    // at invariant nodes. SIMD lanes outside J_x are copied, never patched.
    const int* fix(int i){
        if(!path(i,x))return raw[i].e;
        if(marker[i]==x)return patched[i].e;
        marker[i]=x;
        ++op.repaired;
        int a=jm(i),b=mm(i);
        auto u=fix(a),v=fix(b);
        auto p0=_mm256_set1_epi32(len[i]);
        for(int j=0;j<width;j+=8){
            auto keep=get(raw[i].e+j);
            auto active=_mm256_cmpgt_epi32(get(raw[x].e+j),_mm256_setzero_si256());
            if(_mm256_testz_si256(active,active)){put(patched[i].e+j,keep);continue;}
            auto w=_mm256_add_epi32(p0,_mm256_max_epi32(get(u+j),get(v+j)));
            put(patched[i].e+j,_mm256_blendv_epi8(keep,w,active));
            op.columns+=__popcnt(_mm256_movemask_ps(_mm256_castsi256_ps(active)));
        }
        if(!a)patched[i].e[jidx[i]]=len[i];
        return patched[i].e;
    }
    // Use (cap_j-D) with cap_j computed after the deletion.
    // A missing path has length NEG plus a bounded shop processing sum.
    template<bool partial> __forceinline Cost evaluate(const int* v,int t)const{
        auto z=_mm256_setzero_si256(),cost=z;
        auto qt=_mm256_set1_epi32(t);
        for(int j=0;j<width;j+=8){
            auto u=get(lrow+j),r=get(v+j);
            if constexpr(partial){
                auto bad=_mm256_cmpgt_epi32(get(raw[x].e+j),z);
                r=_mm256_blendv_epi8(r,u,bad);
            }
            auto a=_mm256_max_epi32(u,r);
            auto delta=_mm256_sub_epi32(_mm256_add_epi32(qt,a),get(limits.e+j));
            cost=_mm256_add_epi32(cost,_mm256_mullo_epi32(get(weights.e+j),_mm256_max_epi32(z,delta)));
        }
        return del+total(cost);
    }
    __forceinline Cost costK(int b,int t){
        if(path(b,x))return evaluate<false>(fix(b),t);
        return evaluate<false>(raw[b].e,t);
    }
    template<char versionK='K'> void local(int u,Insert& best){
        bind(u);
        if constexpr(versionK!='W'){
            if(!enough(best.cost)){++op.skipped;return;}
        }
        if constexpr(versionK=='W'||versionK=='Y')removeCurrent();
        else deleteMarked();
        bool used=false;
        auto run=[&](int k,int a,int b,int t,Insert& ans){
            if(evaluate<false>(lrow,t)>=ans.cost){++op.monotone;return false;}
            const int* v=raw[b].e;
            if(path(b,x)){
                ++op.ancestor;
                if(evaluate<true>(v,t)>=ans.cost){++op.guarded;return true;}
                if constexpr(versionK!='J'){
                    op.repairs+=!used;used=true;
                    v=fix(b);
                }
            }
            ++op.exact;
            Cost val;
            if constexpr(versionK=='J')val=increase(b,t,ans.cost);
            else val=evaluate<false>(v,t);
            if(val<ans.cost)ans={x,k,a,b,t,val};
            return true;
        };
        feasible(best,run);
    }
};
void plain(cr::Graph& g,int x,Insert& best,cr::Counters& stats){
    ++stats.scanned;
    Cost del=g.erase(x);
    if(del>=best.cost){++stats.upper;return;}
    g.thresholds(x);
    auto& d=g.d;
    auto& m=g.p[x-1];
    int r=max(g.now,g.c[g.pj[x]]);
    for(auto [k,duration]:d.opts[d.jobs[m.j][m.o]]){
        int a=0;
        auto& list=g.order[k];
        for(int pos=0;pos<=int(list.size());++pos){
            int b=pos<int(list.size())?list[pos]:0;
            if(b==x)continue;
            if(b&&b<=g.h){a=b;continue;}
            ++stats.gaps;
            if(!g.from[a]&&!g.to[b]){
                int q=max(r,g.c[a])+duration;
                ++stats.evals;
                Cost z=g.score(x,b,q,del);
                if(z<best.cost)best={x,k,a,b,q,z};
            }
            a=b;
        }
    }
}
}
