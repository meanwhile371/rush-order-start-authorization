#pragma once
#include "feed10.hpp"
namespace race13 {
struct Price {
    Cost single=0,lb=0;
    int jobs=0,positions=0,columns=0,covered=0;
    LL relax=0;
};
// No transport or setups. Every hard predecessor and its exact completion are retained.
struct Assign {
    static constexpr int J=49,M=17,C=J+M;
    static constexpr LL INF=100000000000000LL;
    int freeAt[M],machine[C],slotOrder[C],cnt[M],left[M][J],loc[M][J];
    int t[J],lo[J],tail[J],due[J],w[J],mate[C],pre[C];
    LL dual[J],tariff[C],slack[C];
    bool used[C];
    pair<int,int> order[M][J];
    const Shop& d;
    explicit Assign(const Shop& data):d(data){}
    inline LL cost(int i,int col)const{
        int k=machine[col],r=slotOrder[col]-1;
        int z=loc[k][i];
        if(!z)return INF;
        int p=order[k][z].first;
        int ahead=z<=r?left[k][r+1]-p:left[k][r];
        int completion=max(lo[i],max(t[i],freeAt[k]+ahead)+p+tail[i]);
        return LL(w[i])*max(0,completion-due[i]);
    }
    Price run(const VI& dates,const Plan& fixed,int f,Tick start={},LL stop=0,int cap=1000){
        require(d.n<J&&d.m<M&&!d.a,"dimensions");
        Price p0;
        int ready[J]{},done[J]{};
        fill(freeAt,freeAt+d.m,f);
        fill(cnt,cnt+d.m,0);
        for(int m=0;m<d.m;m++)fill(loc[m],loc[m]+J,0);
        for(auto& h:fixed){
            ++done[h.j];ready[h.j]=max(ready[h.j],h.end);
            freeAt[h.k]=max(freeAt[h.k],h.end);
        }
        int n=0;
        for(int j=0;j<d.n;j++){
            int mass=j<ordinary?1:8;
            if(done[j]==int(d.jobs[j].size())){
                p0.single+=LL(mass)*max(0,ready[j]-dates[j]);
                continue;
            }
            int i=++n;
            int val=t[i]=max(f,ready[j]);
            due[i]=dates[j];w[i]=mass;
            tail[i]=d.tail[j][done[j]+1];
            for(int o=done[j];o<int(d.jobs[j].size());++o){
                int best=INT_MAX;
                for(auto [m,pt]:d.opts[d.jobs[j][o]]){
                    if(o==done[j])order[m][++cnt[m]]={pt,i};
                    best=min(best,pt+max(val,freeAt[m]));
                }
                val=best;
            }
            lo[i]=val;
            dual[i]=LL(mass)*max(0,val-due[i]);
            p0.single+=dual[i];
        }
        p0.jobs=n;p0.lb=p0.single;
        int b=0;
        auto expose=[&](int m,int r){
            if(r>cnt[m])return;
            ++b;this->machine[b]=m;this->slotOrder[b]=r;this->tariff[b]=this->mate[b]=0;
        };
        for(int m=0;m<d.m;++m){
            p0.positions+=cnt[m];left[m][0]=0;
            sort(order[m]+1,order[m]+1+cnt[m]);
            for(int k=1;k<=cnt[m];k++){
                auto [dur,i]=order[m][k];loc[m][i]=k;left[m][k]=left[m][k-1]+dur;
            }
            expose(m,1);
        }
        p0.columns=b;
        for(int i=1;i<=n;i++){
            // Stop only on a feasible dual certificate, never on an arbitrary partial primal.
            if(i>cap||(stop&&micros(start)>=stop))break;
            int col=0;mate[0]=i;
            fill(slack,slack+b+1,INF);
            fill(used,used+b+1,false);
            do{
                used[col]=true;
                int j=mate[col],next=-1;
                LL delta=INF;
                for(int k=1;k<=b;++k)if(!used[k]){
                    LL x=cost(j,k);++p0.relax;
                    if(x<INF){
                        LL v=x-dual[j]-tariff[k];
                        if(v<slack[k]){slack[k]=v;pre[k]=col;}
                    }
                    if(slack[k]<delta||(slack[k]==delta&&next>0&&mate[next]&&!mate[k])){
                        delta=slack[k];next=k;
                    }
                }
                require(delta>=0&&delta<INF&&next>0,"dual");
                if(delta){
                    for(int k=0;k<=b;k++){
                        if(used[k]){dual[mate[k]]+=delta;if(k)tariff[k]-=delta;}
                        else if(slack[k]!=INF)slack[k]-=delta;
                    }
                    p0.lb+=delta;
                }
                col=next;
            }while(mate[col]);
            int added=col;
            do{
                int before=pre[col];mate[col]=mate[before];col=before;
            }while(col);
            expose(machine[added],slotOrder[added]+1);
            p0.columns=b;p0.covered=i;
        }
        require(p0.columns<=n+d.m&&p0.columns<=p0.positions&&p0.lb>=p0.single,"rank");
        if(!stop){
            LL extra=0;
            for(int k=1;k<=b;k++){
                require(tariff[k]<=0&&(mate[k]||tariff[k]==0),"column price");
                for(int i=1;i<=n;++i){
                    auto x=cost(i,k);
                    require(x>=dual[i]+tariff[k],"infeasible dual");
                    if(mate[k]==i){require(x==dual[i]+tariff[k],"non-tight assignment");}
                }
                extra+=tariff[k];
            }
            LL check=p0.single+extra;
            for(int i=1;i<=n;++i)check+=dual[i]-LL(w[i])*max(0,lo[i]-due[i]);
            require(check==p0.lb,"dual total");
        }
        return p0;
    }
};
}
