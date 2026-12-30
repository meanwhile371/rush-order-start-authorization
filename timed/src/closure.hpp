#pragma once

namespace pw {
using Mask=unsigned long long;
inline Mask bit(int k){return Mask(1)<<k;}
int cardinality(Mask x){
    int n=0;
    while(x){x&=x-1; ++n;}
    return n;
}
struct Opening {
    int id,k,prior,j;
    Mask ancestors;
};
struct Window {
    const Shop& d;
    const Plan& old;
    int e,f;
    VI off;
    vector<Opening> rows;
    Plan pinned,ordinaryPlan;
    Mask machines=0;
    Window(const Shop& data,const Plan& p,int early,int first):
        d(data),old(p),e(early),f(first),off(data.n+1){
        require(d.a==0&&d.m<64&&e<f,"window scope");
        for(int j=0;j<d.n;j++)off[j+1]=off[j]+int(d.jobs[j].size());
        vector<Mask> jm(d.n),mm(d.m);
        VI previous(d.m,-1);
        for(const auto& x:p){
            if(x.start>=f)continue;
            ordinaryPlan.push_back(x);
            int i=off[x.j]+x.o;
            if(x.start<e)pinned.push_back(x);
            else{
                Mask g=jm[x.j]|mm[x.k]|bit(x.k);
                rows.push_back({i,x.k,previous[x.k],x.j,g});
                jm[x.j]=mm[x.k]=g;
                machines|=bit(x.k);
            }
            previous[x.k]=i;
        }
    }
    Plan prefix(Mask s)const{
        require(!(s&~machines),"unknown held machine");
        size_t k=0;
        Plan hard;
        hard.reserve(ordinaryPlan.size());
        for(auto& x:ordinaryPlan){
            if(x.start<e||!(rows[k++].ancestors&s))hard.push_back(x);
        }
        require(k==rows.size(),"ancestry count");
        return hard;
    }
    vector<Mask> conflicts(const Plan& source)const{
        VI machine(off.back(),-1),prev(off.back(),-1),last(d.m,-1);
        for(auto& x:source){
            int i=off[x.j]+x.o;
            machine[i]=x.k;
            prev[i]=last[x.k];
            last[x.k]=i;
        }
        vector<Mask> sets;
        for(auto& r:rows)if(machine[r.id]!=r.k||prev[r.id]!=r.prior)sets.push_back(r.ancestors);
        return sets;
    }
    static bool covers(Mask s,const vector<Mask>& sets){
        for(auto c:sets)if(!(c&s))return false;
        return true;
    }
    Mask shrink(const vector<Mask>& sets)const{
        Mask remaining=machines;
        for(int k=0;k<d.m;k++)if((remaining&bit(k))&&covers(remaining^bit(k),sets))remaining^=bit(k);
        return remaining;
    }
    Result restore(const Plan& source,Mask s,int j,const VI& due)const{
        auto hard=prefix(s);
        auto p=canonical(d,source,hard);
        chain::rebuild(d,p,int(hard.size()),f);
        return {p,twt(due,completion(d,p),j),0,-1};
    }
};
struct Candidate {
    Mask mask=0;
    int conflicts=0;
    Result proposal,valid;
};
Candidate certify(const Window& w,const VI& due,int j,Result r){
    auto sets=w.conflicts(r.plan);
    Mask s=w.shrink(sets);
    require(w.covers(s,sets),"incompatible prefix");
    for(int k=0;k<w.d.m;k++)if(s&bit(k))require(!w.covers(s^bit(k),sets),"unnecessary hold");
    Result next=w.restore(r.plan,s,j,due);
    require(next.cost<=r.cost,"restoring early operations increased objective");
    return {s,int(sets.size()),move(r),move(next)};
}
}
