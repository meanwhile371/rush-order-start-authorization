#pragma once
#include "front10.hpp"
namespace hold10 {
struct Item{
    string key,file;
    int ix=0;
    array<int,4> src{};
    bool read(istream& in){
        if(!(in>>key>>file>>ix))return false;
        for(int& i:src)in>>i;
        require(bool(in),"short manifest");
        return true;
    }
};
struct Event{
    Shop base;
    VI due;
    Plan old;
    int n,at,e,f;
    explicit Event(istream& in):base(in){
        ordinary=n=base.n;
        require(base.m<64&&!base.a&&n<=109,"jobs");
        for(auto& a:base.initial)fill(a.begin(),a.end(),0);
        for(auto& a:base.change)for(auto& b:a)fill(b.begin(),b.end(),0);
        old=schedule(base,{},-1,-1,0,VI(n),rules()[0]);
        due=completion(base,old);
        int horizon=*max_element(due.begin(),due.end());
        at=max(1,(15*horizon+50)/100);e=at+7;f=at+15;
    }
    Shop open(int x,int pressure,VI& dates){
        Shop d=base;
        ++d.n;d.jobs.push_back(base.jobs[x]);d.tail.push_back(base.tail[x]);
        dates=due;dates.push_back(at+pressure*d.tail[n][0]);
        return d;
    }
};
using Unit=array<uint32_t,5>;
struct Archive {
    map<vector<Unit>,int> seen;
    ofstream out;
    explicit Archive(const string& fn):out(fn,ios::binary){require(out.good(),"archive");}
    int id(const Plan& p){
        if(p.empty())return -1;
        vector<Unit> v;
        for(const auto& a:p){
            require(a.v<0&&a.j>=0&&a.o>=0&&a.k>=0&&a.start>=0&&a.start<a.end&&a.end<10000000,"compact");
            v.push_back({uint32_t(a.j),uint32_t(a.o),uint32_t(a.k),uint32_t(a.start),uint32_t(a.end)});
        }
        auto s=seen.emplace(v,int(seen.size()));
        if(s.second){
            int n=int(v.size());
            out.write((char*)&n,sizeof(n));out.write((char*)v.data(),sizeof(Unit)*n);
        }
        return s.first->second;
    }
};
inline vector<Plan> load(const string& file){
    ifstream in(file,ios::binary);require(bool(in),"archive");
    vector<Plan> all;
    for(int n;in.read((char*)&n,sizeof(n));){
        require(n>=1&&n<1024,"archive row");Plan p;
        for(int i=0;i<n;++i){
            Unit a;require(bool(in.read((char*)a.data(),sizeof(a))),"data");
            p.push_back({int(a[0]),int(a[1]),int(a[2]),-1,-1,-1,-1,int(a[3]),int(a[4])});
        }
        all.push_back(move(p));
    }
    require(in.eof()&&!all.empty(),"end");return all;
}
}
