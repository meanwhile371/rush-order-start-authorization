#include "race13.hpp"
#include <sstream>
using namespace race13;
namespace wall {
static unique_ptr<Shop> shop;
static unique_ptr<Space> space;
static Plan old;
static VI due;
static int e,f,n;
Plan unpack(const int* v,int len) {
    Plan q;q.reserve(len);
    for(int i=0;i<len;i++,v+=5)q.push_back({v[0],v[1],v[2],-1,-1,-1,-1,v[3],v[4]});
    return q;
}
void emit(int* v,const Plan& q) {
    for(auto& a:q){v[0]=a.j;v[1]=a.o;v[2]=a.k;v[3]=a.start;v[4]=a.end;v+=5;}
}
extern "C" __declspec(dllexport) int open_case(const char* buf,const int* records,int len,int tpl,int early,int release,const int* dates) {
    try{
        istringstream in(buf);
        shop=make_unique<Shop>(in);auto& d=*shop;
        n=ordinary=d.n;e=early;f=release;
        if(!space)space=make_unique<Space>();
        if(d.a||n>45||d.m>16||tpl>=n||tpl<0)return -1;
        d.jobs.push_back(d.jobs[tpl]);d.tail.push_back(d.tail[tpl]);d.n++;
        for(auto& a:d.initial)fill(a.begin(),a.end(),0);
        for(auto& a:d.change)for(auto& b:a)fill(b.begin(),b.end(),0);
        old=unpack(records,len);due.assign(dates,dates+n+1);
        cr::mode='R';
        return len+int(d.jobs[n].size());
    }catch(...){return -2;}
}
// mode 0 reconstruct the whole order after masking; mode 1 full calendar competition;
// mode 2 improve one complete fixed-prefix incumbent. No solver state is carried across arms.
extern "C" __declspec(dllexport) int policy(int mode,int seed,int budget,int mask,int* data,int len,int* metrics) {
    try{
        Tick tic=Clock::now();const Shop& d=*shop;
        pw::Driver dr(d,old,due,n,e,f,tic);auto& win=dr.win;
        mt19937 rng(seed);
        Plan hard=win.prefix(mask);Result best;
        LL limit=max(0,budget);int tried=0;
        auto attempt=[&](int h,Result& candidate,LL stop)->bool{
            auto ph=win.prefix(h);
            if(!dr.repair(ph,old,n,stop,candidate))return false;
            if(liveAudit(d,candidate.plan,ph,-1,n,f,due)!=candidate.cost)return false;
            return micros(tic)<stop;
        };
        if(mode==0){
            if(!attempt(mask,best,limit))return 0;
            tried=1;
        }else{
            best.plan=canonical(d,unpack(data,len),hard);
            best.cost=liveAudit(d,best.plan,hard,-1,n,f,due);best.stamp=0;
            if(mode==1){
                if(mask)return -4;
                vector<pair<pair<int,int>,int>> menu;
                auto all=win.machines;
                int ideal=0;
                for(auto& o:d.jobs[n]){
                    auto a=d.opts[o];sort(a.begin(),a.end(),[](auto x,auto y){return x.second<y.second;});
                    if(!a.empty())ideal|=1<<a.front().first;
                    if(pw::cardinality(ideal)>=3)break;
                }
                for(Mask h=all;h;h=(h-1)&all){
                    int score=4*pw::cardinality(h)-3*pw::cardinality(h&ideal);
                    menu.push_back({{score,int(h)},int(h)});
                }
                sort(menu.begin(),menu.end());
                LL cut=limit*45/100;
                for(auto& kv:menu){
                    if(!best.cost||micros(tic)>=cut-80)break;
                    Result candidate;int h=kv.second;
                    if(!attempt(h,candidate,cut))break;
                    ++tried;
                    if(candidate.cost<best.cost){
                        best=move(candidate);mask=h;
                    }
                }
                hard=win.prefix(mask);
            }
            if(best.cost && micros(tic)+175<limit){
                frame5::Meter stats;
                frame5::Optim<TWT,false> opt{d,due,hard,f,tic,stats,space->kernel,'K',true};
                opt.improve(best,limit,rng);
            }
        }
        if(int(best.plan.size())!=len)return -3;
        if(liveAudit(d,best.plan,hard,-1,n,f,due)!=best.cost)return -5;
        emit(data,best.plan);
        metrics[0]=int(best.cost);metrics[1]=mask;metrics[2]=tried;metrics[3]=int(micros(tic));
        return 1;
    }catch(...){return -2;}
}
}
