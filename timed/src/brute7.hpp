#pragma once
#include "pair7.hpp"
namespace brute7{
using namespace dyn;
using pair7::Spot;
struct Plain {
    const Shop& d;
    const VI& due;
    const Plan& p;
    const int h,at,n;
    Matrix job,mac;
    VI head;
    Plain(const Shop& data,const VI& dates,const Plan& init,int frozen,int now):
        d(data),due(dates),p(init),h(frozen),at(now),n(int(p.size())),job(d.n),mac(d.m),head(d.m){
        for(int i=1;i<=n;++i){
            auto& v=p[i-1];require(v.o==int(job[v.j].size()),"job order");
            job[v.j].push_back(i);mac[v.k].push_back(i);
            if(i<=h)++head[v.k];
        }
    }
    int cls(int i)const{auto& a=p[i-1];return d.jobs[a.j][a.o];}
    Cost value(const Plan& plan)const{
        VI end(d.n);Cost v=0;
        for(auto& a:plan)end[a.j]=max(end[a.j],a.end);
        for(int j=0;j<d.n;++j)v+=(j<ordinary?1:8)*max(0,end[j]-due[j]);
        return v;
    }
    static bool same(const Plan& a,const Plan& b){
        if(a.size()!=b.size())return false;
        for(size_t i=0;i<a.size();++i)if(a[i].key()!=b[i].key())return false;
        return true;
    }
    static void canon(Plan& plan,int h){
        sort(plan.begin()+h,plan.end(),[](auto& a,auto& b){return tie(a.start,a.j)<tie(b.start,b.j);});
    }
    Matrix omit(int x,int y=0)const{
        auto lines=mac;
        for(auto& l:lines)l.erase(remove_if(l.begin(),l.end(),[&](int i){return i==x||i==y;}),l.end());
        return lines;
    }
    Matrix put(Matrix lines,int x,int k,int b)const{
        auto& seq=lines[k];
        auto pos=b?find(seq.begin(),seq.end(),b):seq.end();
        require((!b||pos!=seq.end())&&int(pos-seq.begin())>=head[k],"bad slot");
        seq.insert(pos,x);return lines;
    }
    template<class Fn> void choices(const Matrix& lines,int y,Fn fun)const{
        for(auto [k,dt]:d.opts[cls(y)]){
            auto& w=lines[k];
            for(int i=head[k];i<=int(w.size());++i)fun(k,i?w[i-1]:0,i<int(w.size())?w[i]:0);
        }
    }
    // No production graph or fast bound. Explicitly rebuild all arcs.
    bool run(const Matrix& lines,Plan& out,int virtualID=0)const{
        out=p;
        VI deg(n+1),open,last(n+1),pred(n+1);
        vector<array<int,2>> next(n+1);VI ct(n+1);
        auto edge=[&](int a,int b){if(a){next[a][ct[a]++]=b;deg[b]++;}};
        for(auto& w:job){int a=0;for(int b:w){edge(a,b);pred[b]=a;a=b;}}
        for(int k=0;k<d.m;++k){int a=0;for(int b:lines[k]){
            edge(a,b);last[b]=a;out[b-1].k=k;a=b;
        }}
        for(int i=1;i<=n;++i)if(!deg[i])open.push_back(i);
        for(size_t r=0;r<open.size();++r){
            int i=open[r];
            if(i>h){
                auto& a=out[i-1];int u=pred[i],v=last[i],k=a.k;
                a.start=max(at,max(u?out[u-1].end:0,v?out[v-1].end:0));
                int c=cls(i),len=0;
                if(i==virtualID){
                    len=BAD;for(auto [s,t]:d.opts[c])len=min(len,t);
                }else{
                    len=d.proc[c][k]+(v?d.change[k][cls(v)][c]:d.initial[k][c]);
                }
                require(len>0,"duration");a.end=a.start+len;
            }
            for(int k=0;k<ct[i];++k)if(!--deg[next[i][k]])open.push_back(next[i][k]);
        }
        return int(open.size())==n;
    }
    Cost single(LL& count) const{
        Cost best=value(p);
        for(int i=h+1;i<=n;++i){
            auto lines=omit(i);
            choices(lines,i,[&](int k,int,int b){
                Plan q;
                if(run(put(lines,i,k,b),q)){best=min(best,value(q));++count;}
            });
        }
        return best;
    }
    Bits removed(int x,int y)const{
        VI a(d.n),b(d.m),alive(n+1);Bits res{};alive[0]=1;
        for(int i=1;i<=n;++i){
            auto& z=p[i-1];
            if(i<=h)alive[i]=1;
            else if(i!=x&&i!=y){
                int j=a[z.j],m=b[z.k];
                alive[i]=z.start==at||(j&&alive[j]&&p[j-1].end==z.start)||(m&&alive[m]&&p[m-1].end==z.start);
            }
            a[z.j]=b[z.k]=i;
        }
        for(int j=0;j<d.n;++j)if(!alive[a[j]]&&p[a[j]-1].end>due[j])res.set(j);
        return res;
    }
};
}
