
#pragma once
#include "tight.hpp"
namespace cone {
// C&IE 212 (2026) 111696, Secs 4 and 8. This is a local TWT adaptation.
// Eqs. (13)-(22) with exact reachability. Internal tails INCLUDE the
// current operation. New heads also use the available deletion lower labels.
// A terminal is the original last operation of each job, even if it is x.
struct Bounds : Engine {
    using Engine::Engine;
    int newA,newB,duration,qtime,tag;
    int hm[MAXN],tm[MAXN],head[MAXN];
    Profile tail[MAXN],scratch;
    struct Test {Cost lb;int k,a,b,q,number;};
    Test checks[MAXN+MAXM];
    void buildG(){
        prepare(true);
        tag=0;
        memset(hm,0,sizeof(int)*(N+1));
        memset(tm,0,sizeof(int)*(N+1));
    }
    __forceinline int lenNew(int i)const{return i==x?duration:len[i];}
    __forceinline int nextNew(int i)const{return i==x?newB:i==newA?x:mm(i);}
    __forceinline int prevNew(int i)const{return i==x?newA:i==newB?x:pm[i]==x?rx:pm[i];}
    // Eqs. 13/14. Exact insertion time and deletion labels strengthen
    // the old negative-shift estimates for this common-deletion setting.
    int head13(int i){
        if(i<=h)return end[i]-len[i];
        if(i==x)return qtime-duration;
        if(hm[i]==tag)return head[i];
        int a=pj[i],b=prevNew(i);
        int t=max(c[i]-len[i],max(head14(a)+lenNew(a),head14(b)+lenNew(b)));
        hm[i]=tag;
        return head[i]=max(now,t);
    }
    int head14(int i){
        if(i<=h)return end[i]-len[i];
        if(i==x||i==lx||i==cx)return head13(i);
        int d0=0,lo=c[i]-len[i];
        for(int s:{lx,cx})if(path(s,i)){
            auto z=head13(s);
            d0=min(d0,z-(end[s]-len[s]));   // (15)
            lo=max(lo,z+len[s]);             // (16)
        }
        return max(lo,end[i]-len[i]+d0);
    }
    // Eq. 18: compute the auxiliary inclusive tail, including eqs. 19-20.
    const int* tail18(int i,Profile& target){
        if(!i)return raw[0].e;
        if(i==x||i==hx||i==rx)return tail17(i);
        bool u=path(i,hx),v=path(i,rx);
        if(!u&&!v)return raw[i].e;
        int r0=u?hx:rx,r1=(u&&v&&hx!=rx)?rx:0;
        const int* z0=tail17(r0);
        const int* z1=r1?tail17(r1):raw[0].e;
        const int *o0=raw[r0].e,*o1=raw[r1].e;
        // Negative lengths represent undefined tails. If any old reference
        // path disappears, the shifted term is invalid; the certain path
        // term can still give a lower bound. D includes len[i] here.
        auto zero=_mm256_setzero_si256();
        auto k=_mm256_set1_epi32(len[i]);
        auto neg=_mm256_set1_epi32(NEG);
        for(int j=0;j<width;j+=8){
            auto a=get(o0+j),b=get(o1+j),a1=get(z0+j),b1=get(z1+j);
            auto goodA=_mm256_cmpgt_epi32(a,zero),goodB=_mm256_cmpgt_epi32(b,zero);
            auto shiftA=_mm256_and_si256(goodA,_mm256_sub_epi32(a1,a));
            auto shiftB=_mm256_and_si256(goodB,_mm256_sub_epi32(b1,b));
            auto shift=_mm256_min_epi32(zero,_mm256_min_epi32(shiftA,shiftB));
            auto erased=_mm256_or_si256(_mm256_andnot_si256(_mm256_cmpgt_epi32(a1,zero),goodA),
                                        _mm256_andnot_si256(_mm256_cmpgt_epi32(b1,zero),goodB));
            auto corrected=_mm256_blendv_epi8(_mm256_add_epi32(get(raw[i].e+j),shift),neg,erased);
            auto certain=_mm256_add_epi32(k,_mm256_max_epi32(a1,b1));
            put(target.e+j,_mm256_max_epi32(corrected,certain));
        }
        return target.e;
    }
    const int* tail17(int i){
        if(!i)return raw[0].e;
        if(tm[i]==tag)return tail[i].e;
        Profile a,b;
        int suc=sj[i],other=nextNew(i);
        auto u=tail18(suc,a);
        auto v=other==suc?u:tail18(other,b);
        auto step=_mm256_set1_epi32(lenNew(i));
        for(int j=0;j<width;j+=8)
            put(tail[i].e+j,_mm256_add_epi32(step,_mm256_max_epi32(get(u+j),get(v+j))));
        if(terminal[i]>=0)tail[i].e[terminal[i]]=lenNew(i);
        tm[i]=tag;
        return tail[i].e;
    }
    Cost bound(int a,int b,int q,int p0){
        ++tag;++op.lower;
        newA=a;newB=b;qtime=q;duration=p0;
        // Sec. 4.3 (eq. 22). Include the common exact deletion completion
        // lower bounds, so an unchanged terminal is already covered.
        memcpy(scratch.e,limits.e,width*sizeof(int));
        int nodes[]={x,hx,rx,lx,cx,a,b};
        for(int i=0;i<7;++i){
            int v=nodes[i];
            if(!v)continue;
            bool repeat=false;
            for(int j=0;j<i;++j)repeat|=nodes[j]==v;
            if(repeat)continue;
            auto start=_mm256_set1_epi32(head13(v));
            auto remaining=tail17(v);
            for(int j=0;j<width;j+=8)
                put(scratch.e+j,_mm256_max_epi32(get(scratch.e+j),_mm256_add_epi32(start,get(remaining+j))));
        }
        if(!lx)scratch.e[own]=max(q,limits.e[own]);
        auto val=_mm256_setzero_si256();
        for(int j=0;j<width;j+=8){
            auto diff=_mm256_sub_epi32(get(scratch.e+j),get(limits.e+j));
            val=_mm256_add_epi32(val,_mm256_mullo_epi32(diff,get(weights.e+j)));
        }
        return del+total(val);
    }
    void filtering(int u,Insert& best){
        bind(u);removeCurrent();
        int n=0;
        auto run=[&](int k,int a,int b,int q,Insert& ans){
            int dur=q-max(ready,c[a]);
            Cost low=bound(a,b,q,dur);
            if(low<ans.cost){
                checks[n]={low,k,a,b,q,n};++n;
            }else ++op.guarded;
            return true;
        };
        feasible(best,run);
        if(!n)return;
        sort(checks,checks+n,[](const Test& a,const Test& b){
            return a.lb!=b.lb?a.lb<b.lb:a.number<b.number;
        });
        // Bound order is kept. A tie can replace only a later gap of this same x.
        int winner=-1;
        for(int k=0;k<n;++k){
            auto& z=checks[k];
            if(z.lb>best.cost){op.postponed+=n-k;break;}
            bool tieOK=winner>=0&&z.number<winner;
            if(z.lb==best.cost&&!tieOK){++op.postponed;continue;}
            Cost val=increase(z.b,z.q,best.cost+Cost(tieOK));
            if(val<best.cost||(tieOK&&val==best.cost)){
                best={x,z.k,z.a,z.b,z.q,val};winner=z.number;
            }
        }
    }
};
}
