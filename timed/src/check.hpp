#pragma once
#include "book.hpp"
namespace is10 {
// Independent graph replay. Rebuild both precedence chains and use the raw
// processing times. A continuing operation is actually restored to its old
// start, never represented by a partial duration in this evaluator.
struct Reference {
    const Shop& d;
    const Plan& p;
    const int h,N;
    VI oldM,oldS,oldC,priorM,priorJ,home,cls,last;
    Matrix rows;
    Reference(const Plan& list,int fixed):d(*raw),p(list),h(fixed),N(int(list.size())),
        oldM(d.nc,-1),oldS(d.nc),oldC(d.nc),priorM(d.m,0),priorJ(d.n,0),
        home(N+1),cls(N+1),last(d.n),rows(d.m){
        for(auto& a:old)if(a.start>=e&&a.start<f&&a.end>f){
            int c=d.jobs[a.j][a.o];oldM[c]=a.k;oldS[c]=a.start;oldC[c]=a.end;
        }
        for(int i=1;i<=N;++i){
            auto& a=p[i-1];int j=a.j,m=a.k;
            cls[i]=d.jobs[j][a.o];home[i]=m;
            if(i<=h){
                priorM[m]=max(priorM[m],a.end);
                priorJ[j]=max(priorJ[j],a.end);
            }else rows[m].push_back(i);
        }
    }
    Cost run(const Matrix& seq,int x,int target,VI& end){
        // target < 0 denotes the deletion-only graph.
        VI job(d.n),mach(d.m),deg(N+1),arcM(N+1),arcJ(N+1),earliest(N+1),first(N+1);
        end.assign(N+1,0);int count=0;
        for(int i=h+1;i<=N;++i){
            if(i==x&&target<0)continue;
            int j=p[i-1].j,m=i==x?target:home[i];
            int a=job[j];job[j]=i;
            if(a){arcJ[a]=i;++deg[i];}
            earliest[i]=max(priorJ[j],priorM[m]);++count;
        }
        for(int m=0;m<d.m;++m){
            int t=0;
            for(int i:seq[m]){
                if(t){arcM[t]=i;++deg[i];}else first[i]=1;
                t=i;
            }
        }
        VI pending;
        for(int i=h+1;i<=N;++i)if(!deg[i]&&(i!=x||target>=0))pending.push_back(i);
        int left=count;
        while(!pending.empty()){
            int i=pending.back();pending.pop_back();
            int k=i==x?target:home[i],c=cls[i];
            int s=first[i]&&k==oldM[c]?oldS[c]:max(f,earliest[i]);
            require(s>=earliest[i]&&d.proc[c][k]>0,"illegal direct replay");
            end[i]=s+d.proc[c][k];--left;
            if(s<f)require(end[i]==oldC[c],"history mismatch");
            for(int u:{arcM[i],arcJ[i]})if(u){
                earliest[u]=max(earliest[u],end[i]);
                if(!--deg[u])pending.push_back(u);
            }
        }
        if(left)return -1;
        Cost price=0;
        for(int j=0;j<d.n;++j)price+=Cost(j==d.n-1?8:1)*max(0,(job[j]?end[job[j]]:priorJ[j])-due[j]);
        return price;
    }
};
extern "C" __declspec(dllexport) int verify10(const int* data,int len,int seed,int sample,LL* z,int* display){
    int point=0,m0=-1,pos0=-1;
    try{
        fill(z,z+22,0LL);
        Book book;FoldGuard guard(book);Plan start=unpack(data,len);order10(start);
        auto en=book.encode(start);auto& p=en.plan;
        int h=int(book.fixed.size()),N=int(p.size());
        auto actual=book.unfold(p);book.check(actual.first,actual.second,en.cost);emit(display,actual.first);
        z[0]=en.cost;z[1]=actual.second;z[2]=book.mask;
        Op stats;fold10::Core<TWT,true> s(*view,due,p,h,f,*mem,stats,'K');
        s.prepare();s.profiles({});require(s.base==en.cost,"base");
        auto& u=*mem;
        Reference g(p,h);VI end;
        require(g.run(g.rows,0,0,end)==en.cost,"independent base");
        VI selected,other;
        for(int i=h+1;i<=N;++i){
            if(sample==0||g.oldM[g.cls[i]]>=0||p[i-1].j==n||
               (u.sm[i]&&g.oldM[g.cls[u.sm[i]]]==u.mch[i]))selected.push_back(i);
            else other.push_back(i);
        }
        mt19937 gen(seed);shuffle(other.begin(),other.end(),gen);
        if(sample)selected.insert(selected.end(),other.begin(),other.begin()+min(int(other.size()),sample));
        for(int x:selected){
            point=x;pos0=-1;m0=-1;++z[3];
            Matrix cut=g.rows;auto& home=cut[g.home[x]];
            home.erase(find(home.begin(),home.end(),x));
            s.bind(x);s.remove();
            require(s.delta<=0,"increase on deletion");
            Cost gone=g.run(cut,x,-1,end);
            require(gone==s.del,"deleted cost");
            for(int i=h+1;i<=N;++i)if(i!=x){
                require(u.c[i]==end[i],"deleted end");++z[4];
                if(end[i]<p[i-1].end)++z[5];
            }
            if(s.delta<0){
                ++z[6];
                require(s.cx&&u.pj[s.cx]<=h&&s.rx<=h,"bad promotion");
            }
            Cost top=s.base;int ka=-1,ma=-1;
            for(auto [m,t]:view->opts[u.cls[x]]){
                m0=m;
                for(int pos=0;pos<=int(cut[m].size());++pos){
                    pos0=pos;int a=pos?cut[m][pos-1]:u.tailFix[m];
                    int b=pos==int(cut[m].size())?0:cut[m][pos];
                    Matrix candidate=cut;candidate[m].insert(candidate[m].begin()+pos,x);
                    auto val=g.run(candidate,x,m,end);
                    ++z[7];require((val<0)==s.cycle(a,b),"cycle test");
                    if(val<0){++z[8];continue;}
                    ++z[9];if(m!=g.home[x])++z[10];
                    int q=max(s.ready,u.c[a])+t+s.setup(m,a,x);
                    int db=b?u.proc[b]+s.setup(m,x,b):0;
                    require(q==end[x],"inserted completion");
                    if(b&&db!=s.length(b)){
                        ++z[11];
                        require(db>s.length(b)&&u.pj[b]<=h&&a<=h&&!s.path(s.lx,b)&&b!=s.lx,"bad positive shift");
                    }
                    if(g.oldM[g.cls[x]]==m&&!pos)++z[12];
                    if(g.oldM[g.cls[x]]>=0&&g.oldM[g.cls[x]]!=m)++z[13];
                    Cost pred=s.value(b,q,db);
                    if(val!=pred){
                        ostringstream os;os<<"label mismatch direct="<<val<<" label="<<pred<<" delta="<<s.delta;
                        throw runtime_error(os.str());
                    }
                    if(val<top){ma=m;ka=a;top=val;}
                }
            }
            if(top<s.base){
                ++z[14];require(u.priority[x]>0&&s.enough(s.base),"improving deletion pruned");
            }else if(!u.priority[x]||!s.enough(s.base))++z[15];
            cr::Insert pick;pick.cost=s.base;s.visit(x,pick);
            require(pick.cost==top,"best price");
            if(top<s.base){
                require(pick.x==x&&pick.k==ma&&pick.a==ka,"first minimizer");
                auto move=s.apply(pick);auto real=book.unfold(move);book.check(real.first,real.second,top);++z[16];
                if(real.second!=actual.second)++z[17];
            }
            if(g.oldM[g.cls[x]]>=0)++z[18];
        }
        z[19]=stats.patch;z[20]=N;z[21]=h;return N;
    }catch(const exception& ex){
        ostringstream os;os<<ex.what()<<", x="<<point<<", m="<<m0<<", pos="<<pos0;
        fault=os.str();return -1;
    }
}
}
