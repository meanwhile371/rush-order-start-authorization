#pragma once
#include "matching.hpp"
namespace hm {
struct Decision {
    int window=0,eligible=0,chosen=0,early=0,miss=0,act=0,tag=0,affected=0;
    Num maxDelta=0,maxRaw=0,sumU=0,oldLoss=0,pred=0,restrictedLoss=0;
    VI holds;
};
Plan delay(const Shop& d,const Plan& prev,int e,int f,const VI& holds,int& affected){
    State st(d);
    Plan p=prev;
    affected=0;
    for(auto& x:p){
        int r=max(st.ready[x.j],st.available[x.k]);
        if(x.start>=e&&x.start<f&&holds[x.k])r=max(r,f);
        if(r>x.start){
            require(x.start>=e,"touched early work");
            x.end+=r-x.start;x.start=r;
        }
        st.commit(d,x);
    }
    for(int i=0;i<int(prev.size());i++)if(prev[i].start<f&&p[i].start>=f)affected++;
    return p;
}
Num lateness(const Shop& d,const Plan& p,int j,const VI& due){
    Num value=0;
    for(auto& x:p)if(x.o+1==int(d.jobs[x.j].size())&&x.j!=j)
        value+=Num(weight(x.j,j))*max(0,x.end-due[x.j]);
    return value;
}
void choose(const Shop& d,const Plan& prev,const VI& due,int j,int e,int f,bool all,Decision& info){
    require(d.a==0,"no vehicles in HM");
    int n=d.n,m=d.m;
    info.holds.assign(m,0);
    VI first(m,-1);
    State st(d);
    for(int i=0;i<int(prev.size());i++){
        auto& x=prev[i];
        if(x.start<e){st.commit(d,x);continue;}
        if(x.start>=f)continue;
        info.window++;
        if(first[x.k]<0)first[x.k]=i;
    }
    if(!info.window)return;
    VI old(m,-1);
    for(int k=0;k<m;k++)if(first[k]>=0){
        auto& x=prev[first[k]];
        if(st.next[x.j]==x.o){old[k]=x.j;info.eligible++;}
        if(all){info.holds[k]=1;info.chosen++;}
    }
    if(all||!info.eligible)return;
    auto fallback=schedule(d,prev,-1,j,f,due,rules()[0]);
    auto ends=completion(d,fallback);
    VI outside(n);
    for(int l=0;l<n;l++)outside[l]=weight(l,j)*max(0,ends[l]-due[l]);
    // Noneligible machines still busy before f use their actually committed state.
    State after(d);
    for(auto& x:prev)if(x.start<f)after.commit(d,x);
    Mat a(m,vector<Num>(n+m,oo));
    for(int k=0;k<m;k++){
        a[k][n+k]=0;
        int mc=old[k]<0?after.available[k]:st.available[k];
        int pc=old[k]<0?after.last[k]:st.last[k];
        for(int l=0;l<n;l++){
            int o=st.next[l];
            if(o>=int(d.jobs[l].size()))continue;
            // Already starts as a dependent operation before the packet.
            if(after.next[l]>o&&find(old.begin(),old.end(),l)==old.end())continue;
            int c=d.jobs[l][o];
            int dur=d.proc[c][k];
            if(dur<0)continue;
            int t=old[k]==l?prev[first[k]].start:max({f,mc,st.ready[l]});
            require(t>=mc&&t>=st.ready[l],"head release");
            int setup=pc<0?d.initial[k][c]:d.change[k][pc][c];
            require(setup>=0,"invalid setup");
            int finish=t+setup+dur+d.tail[l][o+1];
            a[k][l]=Num(weight(l,j))*max(0,finish-due[l])-outside[l];
        }
    }
    Match best(a);auto dist=best.paths(a);
    vector<Num> u(m);
    Mat priced=a;
    auto v0=lateness(d,prev,j,due);
    for(int k=0;k<m;k++){
        if(old[k]<0)continue;
        int l=old[k];
        auto delta=best.force(a,dist,k,l);
        auto red=a[k][l]-best.u[k]-best.v[l];
        require(red>=0&&delta>=red&&delta<oo,"force domain");
        info.maxDelta=max(info.maxDelta,delta);
        info.maxRaw=max(info.maxRaw,red);
        if(delta>0){
            VI mask(m);mask[k]=1;
            int changed=0;
            u[k]=lateness(d,delay(d,prev,e,f,mask,changed),j,due)-v0;
            require(u[k]>=0&&changed>0,"wait bound");
        }
        if(delta<=u[k]){
            for(int b=0;b<n+m;b++)if(b!=l)priced[k][b]=oo;
        }
    }
    Mat fixed=priced;
    for(int k=0;k<m;k++)if(old[k]>=0)
        for(int l=0;l<n+m;l++)if(l!=old[k])fixed[k][l]=oo;
    Match keep(fixed);
    for(int k=0;k<m;k++)for(int l=0;l<n+m;l++)if(priced[k][l]<oo){
        bool hold=old[k]>=0&&l!=old[k];
        priced[k][l]=(m+1)*(a[k][l]+(hold?u[k]:0))+Num(hold);
    }
    Match adjusted(priced);Num raw=0;
    for(int k=0;k<m;k++){
        int l=adjusted.selected[k];
        raw+=a[k][l];
        if(old[k]>=0&&l!=old[k]){
            info.chosen++;info.holds[k]=1;info.sumU+=u[k];
        }
    }
    info.pred=keep.value-raw-info.sumU;
    info.restrictedLoss=raw-best.value;
    require(info.pred>=0&&info.restrictedLoss>=0&&(!info.chosen||info.pred>0),"net release cost");
}
}
