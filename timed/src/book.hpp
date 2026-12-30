#pragma once
#include "race13.hpp"
#include "fold.hpp"
#include <sstream>
#include <cmath>
#include <map>
namespace is10 {
using namespace dyn;
using frame5::Meter;
using Mask10=unsigned int;
int e,f,n;
static unique_ptr<Shop> raw,view;
static unique_ptr<Scratch> mem;
static Plan old;
static VI due;
static string fault;
static int signbit10(int k){return 1<<k;}
Plan unpack(const int* a,int len){
    Plan out;out.reserve(len);
    for(int i=0;i<len;i++,a+=5)out.push_back({a[0],a[1],a[2],-1,-1,-1,-1,a[3],a[4]});
    return out;
}
void emit(int* a,const Plan& v){
    for(auto& x:v){a[0]=x.j;a[1]=x.o;a[2]=x.k;a[3]=x.start;a[4]=x.end;a+=5;}
}
void order10(Plan& p){
    sort(p.begin(),p.end(),[](const Act& a,const Act& b){
        return tie(a.start,a.j,a.o)<tie(b.start,b.j,b.o);
    });
}
struct Book {
    const Shop& d;
    Plan fixed,cross;
    int mask=0;
    VI cls,marker;
    Book():d(*raw),cls(d.m,-1),marker(d.m,-1){
        for(auto& a:old){
            if(a.start>=f)break;
            int c=d.jobs[a.j][a.o],m=a.k;
            if(a.start>=e && a.end>f){
                require(cls[m]<0,"two crossings");
                cross.push_back(a);cls[m]=c;mask|=signbit10(m);
            }else{fixed.push_back(a);marker[m]=c;}
        }
    }
    Plan prefix(int bits) const{
        Plan p;
        for(auto& a:old){
            if(a.start>=f)break;
            if(a.start>=e&&a.end>f&&(bits&signbit10(a.k)))continue;
            p.push_back(a);
        }
        return p;
    }
    void transform(bool on)const{
        // Each operation, including each copied urgent operation, has its own
        // class. The last immutable operation is a valid machine-start marker.
        auto& v=*view;
        for(auto& a:cross){
            int m=a.k,c=cls[m],length=on?a.end-f:a.end-a.start;
            v.proc[c][m]=length;
            for(auto& kv:v.opts[c])if(kv.first==m)kv.second=length;
            for(int i=0;i<v.nc;++i)v.change[m][i][c]=on&&i!=marker[m]?f-a.start:0;
        }
        for(auto& a:cross){
            auto& tail=v.tail[a.j];
            for(int i=a.o;i>=0;--i){
                int t=BAD;
                for(auto kv:v.opts[v.jobs[a.j][i]])t=min(t,kv.second);
                tail[i]=tail[i+1]+t;
            }
        }
    }
    // Convert an ordinary solution to the representation. Normalize by left shift.
    Result encode(const Plan& plan)const{
        Plan p=canonical(*view,plan,fixed);
        chain::rebuild(*view,p,int(fixed.size()),f);
        auto value=liveAudit(*view,p,fixed,-1,n,f,due);
        return {move(p),value,0,-1};
    }
    pair<Plan,int> unfold(const Plan& encoded)const{
        int bits=mask,seen=0;
        Plan suffix;
        for(int i=int(fixed.size());i<int(encoded.size());i++){
            Act a=encoded[i];int k=a.k,b=signbit10(k);
            bool first=(b&seen)==0;seen|=b;
            if(first&&cls[k]==d.jobs[a.j][a.o]){
                require(a.start==f && a.end==f+view->proc[cls[k]][k],"first release");
                bits&=~b;
            }else suffix.push_back(a);
        }
        Plan p=prefix(bits);
        p.insert(p.end(),suffix.begin(),suffix.end());
        return {move(p),bits};
    }
    void check(const Plan& p,int bits,Cost val)const{
        require((bits&~mask)==0 && liveAudit(d,p,prefix(bits),-1,n,f,due)==val,"physical cost");
    }
};
struct FoldGuard{
    const Book& book;
    explicit FoldGuard(const Book& b):book(b){book.transform(true);}
    ~FoldGuard(){book.transform(false);}
};
extern "C" __declspec(dllexport) const char* failure10(){return fault.c_str();}
extern "C" __declspec(dllexport) LL time10(){
    return chrono::duration_cast<chrono::nanoseconds>(Clock::now().time_since_epoch()).count();
}
extern "C" __declspec(dllexport) int open10(const char* text,const int* records,int len,int early,int release,const int* dates){
    try{
        istringstream in(text);
        raw=make_unique<Shop>(in);auto& d=*raw;
        require(!d.a&&d.m<=16&&d.n<=48&&d.nc<NMAX,"unsupported size");
        n=ordinary=d.n-1;e=early;f=release;
        VI used(d.nc);
        for(auto& j:d.jobs)for(int c:j)require(c>=0&&c<d.nc&&!used[c]++,"class not unique");
        for(auto& x:d.initial)fill(x.begin(),x.end(),0);
        for(auto& v:d.change)for(auto& x:v)fill(x.begin(),x.end(),0);
        view=make_unique<Shop>(d);
        if(!mem)mem=make_unique<Scratch>();
        old=unpack(records,len);order10(old);due.assign(dates,dates+d.n);
        require(d.nc==len+int(d.jobs[n].size()),"bad record count");
        cr::mode='R';return d.nc;
    }catch(const exception& ex){fault=ex.what();return -1;}
}
}
