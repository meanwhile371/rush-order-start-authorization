#pragma once
#include "brute7.hpp"
namespace state7{
using namespace dyn;
struct Instance{
    int at=0,h=0,idx=0,origCost=0;
    VI tpl,due;
    Plan p,hard;
    void fill(Shop& d){
        d.n=ordinary;d.jobs.resize(ordinary);d.tail.resize(ordinary);
        for(int j:tpl){
            require(j>=0&&j<ordinary,"template");
            d.jobs.push_back(d.jobs[j]);d.tail.push_back(d.tail[j]);++d.n;
        }
        require(d.n<=112&&d.m<64,"dimension");
    }
    void read(istream& is,Shop& d,bool compact){
        int r,n;
        require(bool(is>>idx>>r>>at>>origCost>>h)&&r>=1&&r<=3,"row");
        tpl.resize(r);for(int& j:tpl)is>>j;
        fill(d);
        due.resize(d.n);for(int& x:due)is>>x;
        is>>n;require(n>0&&n<1024&&h>=0&&h<=n,"size");
        p.clear();hard.clear();
        for(int i=0;i<n;++i){
            Act v{0,0,0,-1,-1,-1,-1,0,0};is>>v.j>>v.o>>v.k>>v.start>>v.end;p.push_back(v);
            if(v.start<at)hard.push_back(v);
        }
        require(bool(is)&&h==int(hard.size()),"prefix");
        require(obj<TWT>(d,due,p)==origCost,"row cost");
        if(compact){
            p=canonical(d,p,hard);
            chain::rebuild(d,p,h,at);
            require(obj<TWT>(d,due,p)<=origCost,"initial compact");
        }
        require(liveAudit(d,p,hard,-1,d.n-1,at,due)==obj<TWT>(d,due,p),"validation");
    }
    void write(ostream& out,const Shop& d)const{
        out<<idx<<' '<<tpl.size()<<' '<<at<<' '<<obj<TWT>(d,due,p)<<' '<<h;
        for(int i:tpl)out<<' '<<i;
        for(int v:due)out<<' '<<v;
        out<<' '<<p.size();
        for(auto& v:p)out<<' '<<v.j<<' '<<v.o<<' '<<v.k<<' '<<v.start<<' '<<v.end;
        out<<'\n';
    }
};
inline void reset(Shop& d,bool sd){
    ordinary=d.n;
    if(!sd){
        for(auto& y:d.initial)fill(y.begin(),y.end(),0);
        for(auto& a:d.change)for(auto& b:a)fill(b.begin(),b.end(),0);
    }
}
}
