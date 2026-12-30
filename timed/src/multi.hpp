// OfflineBO, integer append-only decoder for simulated arrivals.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
int ordinary=1000000;
bool is_rush(int j,int newest){return newest>=0 && j>=ordinary;}
using VI = vector<int>;
using Matrix = vector<VI>;
void require(bool p, const char* why){ if(!p) throw runtime_error(why); }

struct Shop {
    int n, m, a, nc, B;
    Matrix jobs, tail, proc, initial, tr;
    vector<vector<pair<int,int>>> opts;
    vector<Matrix> change;
    VI rushes;
    explicit Shop(istream& in) {
        in >> n >> m >> a >> nc;
        require(in.good() && n>1 && m>0 && nc>0 && a>=0, "input header");
        jobs.resize(n); tail.resize(n); opts.resize(nc);
        proc.assign(nc,VI(m,-1)); initial.assign(m,VI(nc,-1));
        change.assign(m,Matrix(nc,VI(nc,-1)));
        auto readv=[&](VI& v){int sz; in>>sz; v.resize(sz); for(int& t:v) in>>t;};
        readv(rushes);
        for(auto& r:jobs) readv(r);
        VI durations, shortest;
        for(int c=0;c<nc;c++){
            int count; in>>count;
            int best=numeric_limits<int>::max();
            while(count--){
                int k,p; in>>k>>p; opts[c].emplace_back(k,p);
                proc[c][k]=p; durations.push_back(p); best=min(best,p);
            }
            shortest.push_back(best);
        }
        sort(durations.begin(),durations.end()); B=durations[durations.size()/2];
        int count; in>>count;
        while(count--){int k,c,t; in>>k>>c>>t;initial[k][c]=t;}
        in>>count;
        while(count--){int k,c,d,t; in>>k>>c>>d>>t;change[k][c][d]=t;}
        if(a){
            tr.assign(m+1,VI(m+1));
            for(auto& row:tr) for(auto& t:row) in>>t;
        }
        require(!in.fail(),"short input");
        for(int j=0;j<n;j++){
            auto& r=jobs[j]; tail[j].assign(r.size()+1,0);
            for(int o=int(r.size())-1;o>=0;o--) tail[j][o]=shortest[r[o]]+tail[j][o+1];
        }
    }
};
struct Act {
    int j,o,k,v,depart,load,drop,start,end;
    int first() const {return v<0?start:depart;}
    array<int,9> key() const {return {j,o,k,v,depart,load,drop,start,end};}
};
using Plan=vector<Act>;

struct State {
    VI next, ready, loc, available, last, free_at, vehicle_loc;
    explicit State(const Shop& d):next(d.n),ready(d.n),loc(d.n),available(d.m),last(d.m,-1),
                                    free_at(d.a),vehicle_loc(d.a){}
    void commit(const Shop& d,const Act& x){
        int j=x.j, k=x.k, v=x.v;
        next[j]++; if(ready[j]<x.end){ready[j]=x.end;loc[j]=k+1;}
        if(available[k]<x.end){available[k]=x.end;last[k]=d.jobs[j][x.o];}
        if(v>=0 && free_at[v]<x.drop){free_at[v]=x.drop;vehicle_loc[v]=k+1;}
    }
};
struct Rule { int type,a,b,c,h; };
vector<Rule> rules(){
    vector<Rule> out;
    for(int t=0;t<10;t++)out.push_back({t,0,0,0,int(t>=8)});
    for(int a:{0,1,2,4}) for(int b:{0,1,3}) for(int c:{0,2,4,8,16})
        for(int h:{0,1,3}) out.push_back({10,a,b,c,h});
    return out;
}
int score(const Rule& r,int E,int D,int R,int S,int BU,int p,int urgent){
    switch(r.type){
        case 0: return E;
        case 1: return D;
        case 2: return -urgent;
        case 3: return p;
        case 4: return D-R;
        case 5: return E+S;
        case 6: case 8: return 4*E+D-R-4*BU;
        case 7: case 9: return 4*E+S-8*BU;
        default: return 4*E+r.a*(D-R)+r.b*S-r.c*BU;
    }
}

Plan freeze(const Shop& d,const Plan& normal,int cutoff){
    // In reverse generation order, mark every preceding use of a required resource.
    VI job(d.n),machine(d.m),vehicle(d.a);
    Plan frozen;
    for(auto it=normal.rbegin();it!=normal.rend();++it){
        const auto& x=*it;
        if(x.first()<cutoff || job[x.j] || machine[x.k] || (x.v>=0 && vehicle[x.v])){
            job[x.j]=machine[x.k]=1;
            if(x.v>=0)vehicle[x.v]=1;
            frozen.push_back(x);
        }
    }
    reverse(frozen.begin(),frozen.end());
    return frozen;
}

Plan schedule(const Shop& d, const Plan& frozen, int skip, int rush,
              int now, const VI& due, const Rule& rule){
    State s(d);
    Plan out=frozen;
    for(auto& x:frozen)s.commit(d,x);
    if(rush>=0)s.ready[rush]=now;
    VI active;
    for(int j=0;j<d.n;j++) if(j!=skip && s.next[j]<int(d.jobs[j].size()))active.push_back(j);
    while(!active.empty()){
        Act best{};
        array<int,5> top{numeric_limits<int>::max(),0,0,0,0};
        size_t chosen=0;
        for(size_t ix=0;ix<active.size();ix++){
            int j=active[ix],o=s.next[j],c=d.jobs[j][o],time=max(s.ready[j],now);
            int source=s.loc[j], car=-1,depart=-1,pick=numeric_limits<int>::max();
            for(int v=0;v<d.a;v++){
                int t=max(time,s.free_at[v]), load=t+d.tr[s.vehicle_loc[v]][source];
                if(load<pick){car=v;depart=t;pick=load;}
            }
            for(auto [k,p]:d.opts[c]){
                bool move=d.a && k+1!=source;
                int drop=move?pick+d.tr[source][k+1]:time;
                int start=max(drop,s.available[k]);
                int setup=s.last[k]<0?d.initial[k][c]:d.change[k][s.last[k]][c];
                int end=start+setup+p;
                int value=score(rule,end,due[j],d.tail[j][o+1],setup,j==rush?d.B:0,p,j==rush);
                array<int,5> key{value,end,start,j,k};
                if(key<top){
                    top=key;chosen=ix;
                    best={j,o,k,move?car:-1,move?depart:-1,move?pick:-1,move?drop:-1,start,end};
                }
            }
        }
        s.commit(d,best);
        out.push_back(best);
        if(s.next[best.j]==int(d.jobs[best.j].size())){
            active[chosen]=active.back();active.pop_back();
        }
    }
    return out;
}

VI completion(const Shop& d,const Plan& p){
    VI out(d.n);
    for(auto& x:p)out[x.j]=max(out[x.j],x.end);
    return out;
}
int64_t twt(const VI& due,const VI& end,int rush){
    int64_t val=0;
    for(size_t i=0;i<due.size();i++) val+=(is_rush(int(i),rush)?8LL:1LL)*max(0,end[i]-due[i]);
    return val;
}

// Reconstruct calendars in time order independently of the generating loop.
int64_t audit(const Shop& d,const Plan& p,const Plan& fixed,int skip,int rush,int now,const VI& due){
    vector<vector<const Act*>> machine(d.m),agv(d.a);
    vector<vector<const Act*>> job(d.n);
    for(int j=0;j<d.n;j++)job[j].assign(d.jobs[j].size(),nullptr);
    for(size_t i=0;i<p.size();i++){
        const auto& x=p[i];
        require(x.j>=0&&x.j<d.n&&x.j!=skip&&x.o>=0&&x.o<int(job[x.j].size()),"wrong job");
        require(x.k>=0&&x.k<d.m&&x.v>=-1&&x.v<d.a&&x.start>=0&&x.end>x.start,"resource");
        require(!job[x.j][x.o],"duplicate");
        job[x.j][x.o]=&x;machine[x.k].push_back(&x);
        if(x.v>=0)agv[x.v].push_back(&x);
        if(i<fixed.size())require(x.key()==fixed[i].key(),"frozen change");
        else require(x.first()>=now,"early dispatch");
    }
    require(p.size()>=fixed.size(),"missing commitments");
    int64_t cost=0;
    for(int j=0;j<d.n;j++)if(j!=skip){
        int end=j==rush?now:0,loc=0;
        for(const Act* x:job[j]){
            require(x && x->start>=end,"job precedence");
            if(d.a && loc!=x->k+1){
                require(x->v>=0 && x->depart>=end && x->drop<=x->start,"missing/early move");
                require(x->drop-x->load==d.tr[loc][x->k+1],"loaded travel");
            }else require(x->v==-1 && x->depart==-1 && x->load==-1 && x->drop==-1,"extra vehicle");
            end=x->end;loc=x->k+1;
        }
        if(end>due[j])cost+=int64_t(end-due[j])*(is_rush(j,rush)?8:1);
    }
    for(int k=0;k<d.m;k++){
        auto& seq=machine[k];
        sort(seq.begin(),seq.end(),[](auto x,auto y){return x->start<y->start;});
        int end=0,prev=-1;
        for(auto x:seq){
            int c=d.jobs[x->j][x->o],pr=d.proc[c][k];
            require(pr>0&&x->start>=end,"capacity/eligibility");
            int s=prev<0?d.initial[k][c]:d.change[k][prev][c];
            require(s>=0&&x->end-x->start==s+pr,"transition");
            prev=c;end=x->end;
        }
    }
    for(auto& seq:agv){
        sort(seq.begin(),seq.end(),[](auto x,auto y){return x->depart<y->depart;});
        int end=0,loc=0;
        for(auto x:seq){
            int from=x->o==0?0:job[x->j][x->o-1]->k+1;
            require(x->depart>=end && x->load-x->depart==d.tr[loc][from],"vehicle capacity/empty");
            end=x->drop;loc=x->k+1;
        }
    }
    return cost;
}

// Start a short prefix under an alternate rule. The append decoder uses no future actions.
Plan resume_prefix(const Shop& d, const Plan& frozen, int skip, int rush,
              int now, const VI& due, const Rule& rule){
    State s(d);
    Plan out=frozen;
    for(auto& x:frozen)s.commit(d,x);
    if(rush>=0)s.ready[rush]=max(now,s.ready[rush]);
    VI active;
    for(int j=0;j<d.n;j++) if(j!=skip && s.next[j]<int(d.jobs[j].size()))active.push_back(j);
    while(!active.empty()){
        Act best{};
        array<int,5> top{numeric_limits<int>::max(),0,0,0,0};
        size_t chosen=0;
        for(size_t ix=0;ix<active.size();ix++){
            int j=active[ix],o=s.next[j],c=d.jobs[j][o],time=max(s.ready[j],now);
            int source=s.loc[j], car=-1,depart=-1,pick=numeric_limits<int>::max();
            for(int v=0;v<d.a;v++){
                int t=max(time,s.free_at[v]), load=t+d.tr[s.vehicle_loc[v]][source];
                if(load<pick){car=v;depart=t;pick=load;}
            }
            for(auto [k,p]:d.opts[c]){
                bool move=d.a && k+1!=source;
                int drop=move?pick+d.tr[source][k+1]:time;
                int start=max(drop,s.available[k]);
                int setup=s.last[k]<0?d.initial[k][c]:d.change[k][s.last[k]][c];
                int end=start+setup+p;
                int value=score(rule,end,due[j],d.tail[j][o+1],setup,j==rush?d.B:0,p,j==rush);
                array<int,5> key{value,end,start,j,k};
                if(key<top){
                    top=key;chosen=ix;
                    best={j,o,k,move?car:-1,move?depart:-1,move?pick:-1,move?drop:-1,start,end};
                }
            }
        }
        s.commit(d,best);
        out.push_back(best);
        if(s.next[best.j]==int(d.jobs[best.j].size())){
            active[chosen]=active.back();active.pop_back();
        }
    }
    return out;
}


Plan local(const Shop& d,const Plan& frozen,int rush,int now,const VI& due,int take,int which){
    State s(d);
    Plan out=frozen;
    for(auto& x:out)s.commit(d,x);
    s.ready[rush]=now;
    for(int step=0;step<take;step++){
        array<int,5> best{numeric_limits<int>::max(),0,0,0,0};
        Act chosen{};
        for(int j=0;j<d.n;j++){
            int o=s.next[j];
            if(o==int(d.jobs[j].size()))continue;
            int c=d.jobs[j][o];
            for(auto [k,p]:d.opts[c]){
                const bool move=d.a>0 && s.loc[j]!=k+1;
                int start=max(s.ready[j],now),car=-1,depart=-1,load=-1,drop=-1;
                if(move){
                    for(int v=0;v<d.a;v++){
                        int go=max(start,s.free_at[v]);
                        int arrive=go+d.tr[s.vehicle_loc[v]][s.loc[j]];
                        if(car<0||arrive<load){car=v;depart=go;load=arrive;}
                    }
                    drop=load+d.tr[s.loc[j]][k+1];start=drop;
                }
                start=max(start,s.available[k]);
                int setup=s.last[k]<0? d.initial[k][c]:d.change[k][s.last[k]][c];
                int end=start+setup+p;
                array<int,5> key{which==2 && j==rush?-1:0,end,start,j,k};
                if(key<best){best=key;chosen={j,o,k,car,depart,load,drop,start,end};}
            }
        }
        if(best[0]>0)break;
        s.commit(d,chosen);
        out.push_back(chosen);
    }
    return resume_prefix(d,out,-1,rush,now,due,Rule{6,0,0,0,0});
}

void emit_state(ostream& stream,const Shop& d,const Plan& fixed,const VI& due,int j,int now,int horizon){
    State s(d);
    for(const auto& x:fixed)s.commit(d,x);
    int busy=0,backlog=0,work=0,ready=0,scarce=0;
    for(int k=0;k<d.m;k++)busy+=s.available[k]>now;
    for(int b=0;b<d.n;b++)if(b!=j && s.next[b]<int(d.jobs[b].size())){
        int left=d.tail[b][s.next[b]];
        backlog++;work+=left;
        ready+=s.ready[b]<=now;
        scarce+=max(now,s.ready[b])+left>=due[b];
    }
    int best=100000000,low=100000000,idle=0;
    int c=d.jobs[j][0];
    for(auto [k,p]:d.opts[c]){
        int setup=s.last[k]<0?d.initial[k][c]:d.change[k][s.last[k]][c];
        int finish=max(now,s.available[k])+setup+p-now;
        idle+=s.available[k]<=now;
        best=min(best,finish);low=min(low,setup);
    }
    stream<<d.n<<','<<d.m<<','<<d.a<<','<<d.B<<','<<busy<<','<<backlog<<','<<work<<','
          <<ready<<','<<scarce<<','<<best<<','<<low<<','<<idle<<','<<d.opts[c].size()<<','
          <<d.tail[j][0]<<','<<d.jobs[j].size()<<','<<now<<','<<horizon<<','<<due[j]-now;
}


#include <chrono>
#include <set>
#include <map>
#include <iomanip>
#include <omp.h>
#include <cstdint>
using Clock=chrono::steady_clock;
using Tick=Clock::time_point;
using LL=long long;
using Cost=int64_t;
LL micros(Tick start){return chrono::duration_cast<chrono::microseconds>(Clock::now()-start).count();}
int weight(int j,int rush){return is_rush(j,rush)?8:1;}

struct Anchor{
    int ref, earliest, pin, finish, in, out;
};
struct Slot{
    int gap=0, ready=0, last=-1;
};
struct Job{
    int o=0, time=0, loc=0, k=-1, v=-1, go=-1, load=-1;
};
struct Move{
    int j,k,v,gap,begin,mid,end,rank,second;
};
struct Stats{
    LL nodes=0, leaves=0, prune=0, cuts=0, sub=0, complete=0, moves=0;
};
struct Result{
    Plan plan;
    Cost cost=0;
    LL stamp=0;
    int rule=-1;
};
struct Problem{
    const Shop& d;
    const Plan& hard;
    int rush, now;
    const VI& due;
};
Cost liveAudit(const Shop& d,const Plan& p,const Plan& fixed,int skip,int rush,int now,const VI& due){
    for(size_t i=fixed.size();i<p.size();i++)require(p[i].first()>=now,"new work in past");
    return audit(d,p,fixed,skip,rush,0,due);
}
struct Search {
    Problem pr;
    const Shop& d;
    Result& inc;
    Stats& stats;
    const Tick start;
    const LL limit, base;
    LL stopCount;
    VI freeJobs;
    vector<Job> jobs;
    vector<vector<Anchor>> cal;
    vector<Slot> state;
    Plan pinned,assigned;
    bool stopped=false;
    int missing=0;
    Cost constCost=0;
    Search(Problem p,Result& sol,Stats& st,Tick t,LL us,LL penalty,VI which,LL maxNode):
        pr(p),d(p.d),inc(sol),stats(st),start(t),limit(us),base(penalty),
        stopCount(st.nodes+maxNode),freeJobs(which),jobs(d.n),cal(d.m+d.a),state(d.m+d.a){
        State past(d);
        for(const auto& x:p.hard){
            int j=x.j,k=x.k,v=x.v;
            past.next[j]++;
            if(past.ready[j]<x.end){past.ready[j]=x.end;past.loc[j]=k+1;}
            if(past.available[k]<x.end){past.available[k]=x.end;past.last[k]=d.jobs[j][x.o];}
            if(v>=0 && past.free_at[v]<x.drop){past.free_at[v]=x.drop;past.vehicle_loc[v]=k+1;}
        }
        for(int k=0;k<d.m;k++)state[k]={0,max(p.now,past.available[k]),past.last[k]};
        for(int v=0;v<d.a;v++)state[d.m+v]={0,max(p.now,past.free_at[v]),past.vehicle_loc[v]};
        VI rel(d.n);
        for(int j:freeJobs){
            rel[j]=1;
            jobs[j]={past.next[j],max(p.now,past.ready[j]),past.loc[j]};
            missing+=int(d.jobs[j].size())-jobs[j].o;
            if(jobs[j].o==int(d.jobs[j].size()))
                jobs[j].time=past.ready[j];
        }
        pinned=p.hard;
        // Build immutable appointments in technology order, not the order of generation.
        vector<vector<Act>> fixed(d.n);
        for(size_t i=p.hard.size();i<inc.plan.size();i++){
            const Act& x=inc.plan[i];
            if(!rel[x.j]) fixed[x.j].push_back(x);
        }
        for(int j=0;j<d.n;j++)if(!rel[j]){
            int ready=past.ready[j],loc=past.loc[j];
            auto& xs=fixed[j];
            sort(xs.begin(),xs.end(),[](auto& a,auto& b){return a.o<b.o;});
            for(auto& x:xs){
                int id=int(pinned.size());pinned.push_back(x);
                int c=d.jobs[j][x.o],minStart=max(ready,p.now);
                if(x.v>=0){
                    cal[d.m+x.v].push_back({id,minStart,x.load,x.drop,loc,x.k+1});
                    minStart=x.drop;
                }
                cal[x.k].push_back({id,minStart,x.end-d.proc[c][x.k],x.end,c,c});
                ready=x.end;loc=x.k+1;
            }
            constCost+=Cost(weight(j,p.rush))*max(0,ready-p.due[j]);
        }
        for(auto& seq:cal)sort(seq.begin(),seq.end(),[](auto& a,auto& b){return a.pin<b.pin;});
    }
    int setup(int res,int prev,int nxt)const{
        if(res>=d.m)return d.tr[prev][nxt];
        return prev<0?d.initial[res][nxt]:d.change[res][prev][nxt];
    }
    bool stepAnchor(int res,Slot& s,Plan* output=nullptr)const{
        auto& c=cal[res][s.gap];
        int first=c.pin-setup(res,s.last,c.in);
        if(first<max(c.earliest,s.ready))return false;
        if(output){
            if(res<d.m)(*output)[c.ref].start=first;
            else (*output)[c.ref].depart=first;
        }
        s={s.gap+1,c.finish,c.out};return true;
    }
    bool fullClose(int res,Slot s,Plan* out=nullptr)const{
        while(s.gap<int(cal[res].size()))if(!stepAnchor(res,s,out))return false;
        return true;
    }
    Cost bound()const{
        Cost total=constCost;
        for(int j:freeJobs){
            const Job& x=jobs[j];
            int finish=x.time+d.tail[j][x.o];
            if(x.k>=0)finish=x.time+d.proc[d.jobs[j][x.o]][x.k]+d.tail[j][x.o+1];
            total+=Cost(weight(j,pr.rush))*max(0,finish-pr.due[j]);
        }
        return total;
    }


    void branchOptions(vector<Move>& q,int j,int k,int v){
        const Job& x=jobs[j];
        bool transport=v>=0;
        int r=transport?d.m+v:k, c=d.jobs[j][x.o];
        int incoming=transport?x.loc:c;
        int duration=transport?d.tr[x.loc][k+1]:d.proc[c][k];
        Slot s=state[r];
        for(;;){
            int begin=max(x.time,s.ready);
            int lead=setup(r,s.last,incoming);
            int middle=begin+lead;
            int end=middle+duration;
            if(s.gap==(int)cal[r].size() || end<=cal[r][s.gap].pin){
                int ef=end+(transport?d.proc[c][k]:0);
                int rank=4*ef+lead-8*d.B*(j==pr.rush);
                int slack=pr.due[j]-d.tail[j][x.o+1];
                q.push_back({j,k,v,s.gap,begin,middle,end,rank,slack});
            }
            if(s.gap==int(cal[r].size()) || !stepAnchor(r,s))break;
        }
    }
    void leaf(Cost val){
        stats.leaves++;
        if(val>=inc.cost)return;
        for(int res=0;res<d.m+d.a;res++)if(!fullClose(res,state[res]))return;
        Plan whole=pinned;
        whole.insert(whole.end(),assigned.begin(),assigned.end());
        // A frozen appointment keeps its processing start or its loaded departure.
        vector<VI> seq(d.m+d.a);
        for(int i=0;i<int(whole.size());i++){
            auto& x=whole[i];seq[x.k].push_back(i);
            if(x.v>=0)seq[d.m+x.v].push_back(i);
        }
        for(int r=0;r<d.m+d.a;r++){
            auto& a=seq[r];
            auto finish=[&](int i){return r<d.m?whole[i].end:whole[i].drop;};
            sort(a.begin(),a.end(),[&](int x,int y){return finish(x)<finish(y);});
            int last=r<d.m?-1:0;
            for(int i:a){
                auto& x=whole[i];
                if(r<d.m){
                    int c=d.jobs[x.j][x.o];
                    if(i>=int(pr.hard.size()) && i<int(pinned.size()))
                        x.start=x.end-d.proc[c][r]-setup(r,last,c);
                    last=c;
                }else{
                    if(i>=int(pr.hard.size()) && i<int(pinned.size())){
                        int pos=0;
                        if(x.o)for(const auto& y:pinned)if(y.j==x.j && y.o==x.o-1){pos=y.k+1;break;}
                        x.depart=x.load-d.tr[last][pos];
                    }
                    last=x.k+1;
                }
            }
        }
        require(liveAudit(d,whole,pr.hard,-1,pr.rush,pr.now,pr.due)==val,"candidate audit");
        Result trial{move(whole),val,0,-2};
        LL when=micros(start);
        if(when<limit){trial.stamp=when+base;inc=move(trial);stats.moves++;}
        else stopped=true;
    }
    void dfs(){
        if(stopped)return;
        if(stats.nodes>=stopCount || micros(start)>=limit){stopped=true;return;}
        stats.nodes++;
        Cost low=bound();
        if(low>=inc.cost){stats.prune++;return;}
        if(!missing){leaf(low);return;}
        vector<Move> q;
        for(int j:freeJobs){
            const Job& x=jobs[j];
            if(x.o==int(d.jobs[j].size()))continue;
            if(x.k>=0)branchOptions(q,j,x.k,-1);
            else for(auto [k,p]:d.opts[d.jobs[j][x.o]]){
                if(d.a && x.loc!=k+1){
                    for(int v=0;v<d.a;v++)branchOptions(q,j,k,v);
                }else branchOptions(q,j,k,-1);
            }
        }
        sort(q.begin(),q.end(),[](const Move& x,const Move& y){
            return tie(x.rank,x.second,x.j,x.k,x.v,x.gap)<tie(y.rank,y.second,y.j,y.k,y.v,y.gap);
        });
        for(auto& e:q){
            if(stopped)break;
            int j=e.j;
            Job& x=jobs[j];Job copy=x;
            bool moving=e.v>=0;
            int r=moving?d.m+e.v:e.k;
            Slot prev=state[r];
            if(moving){
                state[r]={e.gap,e.end,e.k+1};
                x.v=e.v;x.go=e.begin;x.load=e.mid;x.k=e.k;x.time=e.end;
            }else{
                state[r]={e.gap,e.end,d.jobs[j][x.o]};
                assigned.push_back({j,x.o,e.k,x.v,x.go,x.load,x.k>=0?x.time:-1,e.begin,e.end});
                x=Job{x.o+1,e.end,e.k+1};missing--;
            }
            dfs();
            x=copy;state[r]=prev;
            if(!moving){assigned.pop_back();missing++;}
        }
    }
    void run(){
        stats.sub++;
        dfs();
        if(stopped)stats.cuts++;else stats.complete++;
    }
};


Plan fixedAt(const Shop&,const Plan&,int);
struct Menu{
    Result best;
    Plan hard;
    LL us=0;
    int valid=0;
};
Plan canonical(const Shop& d,const Plan& all,const Plan& hard){
    VI used(d.n);
    for(auto& x:hard)used[x.j]++;
    Plan p=hard;
    for(auto& x:all)if(x.o>=used[x.j])p.push_back(x);
    require(all.size()==p.size(),"not a superset");
    return p;
}
Menu portfolio(const Shop& d,const Plan& normal,int rush,int now,const VI& due,int budget){
    auto started=Clock::now();
    Menu pool;
    pool.hard=fixedAt(d,normal,now);
    Plan wide=fixedAt(d,normal,now+d.B);
    auto list=rules();
    // An emergency append is a fixed plant instruction triggered on nondelivery.
    auto fallback=canonical(d,schedule(d,normal,-1,rush,now,due,list[0]),pool.hard);
    Cost cost=audit(d,fallback,pool.hard,-1,rush,now,due);
    pool.best={move(fallback),cost,0,-1};
    vector<Result> entries(14);
    #pragma omp parallel for schedule(dynamic,1) num_threads(4)
    for(int i=0;i<14;i++){
        if(micros(started)<budget){
            const auto& fixed=i==8||i==9?wide:pool.hard;
            auto p=i<10?schedule(d,fixed,-1,rush,now,due,list[i]):
                local(d,pool.hard,rush,now,due,i<12?1:3,i%2?0:2);
            Plan q=canonical(d,p,pool.hard);
            auto val=audit(d,q,pool.hard,-1,rush,now,due);
            require(val==twt(due,completion(d,q),rush),"menu cost");
            entries[i]={move(q),val,0,i};
            entries[i].stamp=micros(started);
        }
    }
    for(auto& r:entries)if(r.rule>=0 && r.stamp<budget){
        pool.valid++;
        if(r.cost<pool.best.cost)pool.best=move(r);
    }
    pool.us=micros(started);
    return pool;
}

VI movable(const Shop& d,const Plan& hard){
    VI open(d.n),active;
    for(auto& x:hard)open[x.j]++;
    for(int j=0;j<d.n;j++)if(open[j]<int(d.jobs[j].size()))active.push_back(j);
    return active;
}

vector<VI> neighborhoods(const Problem& p,const Result& sol,const VI& active){
    auto& d=p.d;
    auto end=completion(d,sol.plan);
    VI penalty(d.n),eligible(d.n);
    for(int j:active){
        eligible[j]=1;
        penalty[j]=weight(j,p.rush)*max(0,end[j]-p.due[j]);
    }
    VI order=active;
    sort(order.begin(),order.end(),[&](int j,int k){
        return penalty[j]!=penalty[k]?penalty[j]>penalty[k]:j<k;
    });
    vector<VI> seq(d.m+d.a),blockers(d.n);
    for(int i=int(p.hard.size());i<int(sol.plan.size());i++){
        auto& x=sol.plan[i];
        seq[x.k].push_back(i);
        if(x.v>=0)seq[d.m+x.v].push_back(i);
    }
    for(int r=0;r<d.m+d.a;r++){
        auto& xs=seq[r];
        auto finish=[&](int z){return r<d.m?sol.plan[z].end:sol.plan[z].drop;};
        sort(xs.begin(),xs.end(),[&](int a,int b){return finish(a)<finish(b);});
        for(size_t h=1;h<xs.size();h++){
            int j=sol.plan[xs[h]].j,k=sol.plan[xs[h-1]].j;
            if(j!=k)blockers[j].push_back(k);
        }
    }
    vector<VI> singles,pairs;
    set<VI> seen;
    auto add=[&](VI which){
        VI sorted=which;
        sort(sorted.begin(),sorted.end());
        if(seen.insert(sorted).second)(which.size()==1?singles:pairs).push_back(which);
    };
    if(eligible[p.rush])add({p.rush});
    for(int j:order)if(penalty[j]>0)add({j});
    for(int j:order)if(j==p.rush || penalty[j]>0){
        for(int other:blockers[j]){
            add({other});add({j,other});
        }
        if(j!=p.rush&&eligible[p.rush])add({p.rush,j});
    }
    singles.insert(singles.end(),pairs.begin(),pairs.end());
    return singles;
}
struct Outcome{
    Result res;
    Stats stats;
    LL elapsed=0;
};
Outcome improve(const Problem& p,const Menu& initial,bool decompose){
    auto started=Clock::now();
    LL limit=50000-initial.us;
    Outcome out;
    out.res=initial.best;
    const auto active=movable(p.d,p.hard);
    if(limit>0 && out.res.cost>0){
        if(!decompose){
            Search engine(p,out.res,out.stats,started,limit,initial.us,active,1000000000LL);
            engine.run();
        }else{
            for(int pass=0;pass<4 && micros(started)<limit;pass++){
                Cost old=out.res.cost;
                auto boxes=neighborhoods(p,out.res,active);
                for(auto& which:boxes){
                    if(micros(started)>=limit || !out.res.cost)break;
                    Search engine(p,out.res,out.stats,started,limit,initial.us,which,
                                  (which.size()==1?4500:9000)*(pass+1));
                    engine.run();
                }
                if(old==out.res.cost)break;
            }
        }
    }
    out.elapsed=initial.us+micros(started);
    require(out.res.cost<=initial.best.cost && out.res.stamp<50000,"bad delivery");
    require(audit(p.d,out.res.plan,p.hard,-1,p.rush,p.now,p.due)==out.res.cost,"final search");
    return out;
}


void writePlan(ostream& os,const Plan& plan){
    static_assert(sizeof(Act)==9*sizeof(int32_t));
    int32_t n=int32_t(plan.size());
    os.write(reinterpret_cast<const char*>(&n),sizeof(n));
    if(n)os.write(reinterpret_cast<const char*>(plan.data()),sizeof(Act)*n);
}
Plan readplan(istream& is){
    int n=0; is.read(reinterpret_cast<char*>(&n),4);
    require(n>0 && n<5000,"trace count");
    Plan p(n);is.read(reinterpret_cast<char*>(p.data()),sizeof(Act)*n);
    require(is.good(),"trace read");return p;
}
Plan fixedAt(const Shop& d,const Plan& p,int now){
    vector<VI> job(d.n),machine(d.m),vehicle(d.a),pred(p.size());
    VI work,committed(p.size());
    for(int i=0;i<int(p.size());i++){
        const Act& x=p[i];
        job[x.j].push_back(i);machine[x.k].push_back(i);
        if(x.v>=0)vehicle[x.v].push_back(i);
        if(x.first()<now){work.push_back(i);committed[i]=1;}
    }
    auto link=[&](vector<VI>& by,auto val){
        for(auto& row:by){
            sort(row.begin(),row.end(),[&](int i,int j){return val(p[i])<val(p[j]);});
            for(int i=1;i<int(row.size());i++)pred[row[i]].push_back(row[i-1]);
        }
    };
    link(job,[](auto& x){return x.o;});
    link(machine,[](auto& x){return x.start;});
    link(vehicle,[](auto& x){return x.depart;});
    while(!work.empty()){
        int i=work.back();work.pop_back();
        for(int j:pred[i])if(!committed[j]){
            committed[j]=1;work.push_back(j);
        }
    }
    Plan hard;
    for(int i=0;i<int(p.size());i++)if(committed[i])hard.push_back(p[i]);
    return hard;
}

struct Update{
    Result best;
    Stats stats;
    LL elapsed=0,budget=0;
    int frozen=0;
};
Update optimize(const Shop& d,const Result& current,int rush,const VI& due,int now,LL budget,bool early){
    auto tic=Clock::now();
    Update out;
    out.budget=budget;
    Plan hard=fixedAt(d,current.plan,now);
    out.frozen=int(hard.size());
    out.best={canonical(d,current.plan,hard),current.cost,0,-1};
    require(liveAudit(d,out.best.plan,hard,-1,rush,now,due)==current.cost,"incumbent infeasible");
    Problem p{d,hard,rush,now,due};
    VI active=movable(d,hard);
    if(!active.empty() && out.best.cost>0){
        for(int pass=0;pass<(early?1:4) && micros(tic)<budget;pass++){
            Cost last=out.best.cost;
            auto boxes=neighborhoods(p,out.best,active);
            for(auto& which:boxes){
                if(micros(tic)>=budget || !out.best.cost || (early&&which.size()>1))break;
                Search s(p,out.best,out.stats,tic,budget,0,which,(which.size()==1?4500:9000)*(pass+1));
                s.run();
            }
            if(out.best.cost==last)break;
        }
    }
    out.elapsed=micros(tic);
    require(out.best.cost<=current.cost && (out.best.cost==current.cost || out.best.stamp<budget),"ineligible");
    require(liveAudit(d,out.best.plan,hard,-1,rush,now,due)==out.best.cost,"bad cost after update");
    return out;
}

void emit(ostream& os,const Update& u){
    os<<','<<u.best.cost<<','<<u.frozen<<','<<u.budget<<','<<u.best.stamp<<','<<u.elapsed<<','
      <<u.stats.moves<<','<<u.stats.sub<<','<<u.stats.complete<<','<<u.stats.nodes;
}

struct Graph {
    const Shop& d;
    const VI& due;
    int rush,now,N,h;
    Plan orig,work;
    Matrix M,V;
    VI c,jb,js,mPrev,vPrev,colorM,colorV,pivot;
    vector<VI> idx;
    bool elastic;
    int focus=-1,mate=-1;
    Graph(const Shop& shop,const Plan& p,int nfixed,const VI& deadlines,int urgent,int release,bool allow):
        d(shop),due(deadlines),rush(urgent),now(release),N(int(p.size())),h(nfixed),
        orig(p),work(p),M(d.m),V(d.a),c(N),jb(N,-1),js(N,-1),mPrev(N,-1),vPrev(N,-1),
        colorM(N),colorV(N),idx(d.n),elastic(allow){
        for(int j=0;j<d.n;j++)idx[j].resize(d.jobs[j].size());
        for(int i=0;i<N;i++){
            auto& x=p[i];
            idx[x.j][x.o]=i;
            c[i]=d.jobs[x.j][x.o]; M[x.k].push_back(i);
            if(x.v>=0)V[x.v].push_back(i);
        }
        for(auto& row:idx)for(int r=1;r<int(row.size());r++){jb[row[r]]=row[r-1];js[row[r-1]]=row[r];}
        for(auto& row:M)sort(row.begin(),row.end(),[&](int i,int j){return p[i].end<p[j].end;});
        for(auto& row:V)sort(row.begin(),row.end(),[&](int i,int j){return p[i].drop<p[j].drop;});
        for(auto& row:M)link(row,mPrev);
        for(auto& row:V)link(row,vPrev);
        VI seen(N),order;
        for(int j=0;j<d.n;j++)if(j==rush || p[idx[j].back()].end>due[j])order.push_back(j);
        auto late=[&](int j){return weight(j,rush)*max(0,p[idx[j].back()].end-due[j]);};
        sort(order.begin(),order.end(),[&](int a,int b){return late(a)!=late(b)?late(a)>late(b):a<b;});
        auto put=[&](int i){if(i>=h&&!seen[i]){seen[i]=1;pivot.push_back(i);}};
        for(int j:order)put(idx[j].back());
        for(int j:order)for(auto it=idx[j].rbegin();it!=idx[j].rend();it++)put(*it);
        for(size_t i=0;i<pivot.size();i++){
            int x=pivot[i];put(mPrev[x]);put(vPrev[x]);put(jb[x]);
        }
    }
    static void link(const VI& row,VI& x){
        int last=-1;
        for(int i:row){x[i]=last;last=i;}
    }
    bool released(int i)const{return elastic || i==focus || i==mate;}
    int from(int i)const{return jb[i]<0?0:work[jb[i]].k+1;}
    bool travel(int i){
        if(i<h || colorV[i]==2)return true;
        if(colorV[i])return false;
        colorV[i]=1;
        Act& x=work[i];
        int a=jb[i],b=vPrev[i],ready=now;
        if(a>=0){if(!machine(a))return false;ready=max(ready,work[a].end);}
        if(b>=0){if(!travel(b))return false;ready=max(ready,work[b].drop);}
        int source=from(i),empty=d.tr[b>=0?work[b].k+1:0][source];
        int depart=ready;
        if(!released(i)){
            depart=orig[i].load-empty;
            if(depart<ready)return false;
        }
        x.depart=depart;x.load=depart+empty;x.drop=x.load+d.tr[source][x.k+1];
        colorV[i]=2;return true;
    }
    bool machine(int i){
        if(i<h || colorM[i]==2)return true;
        if(colorM[i])return false;
        colorM[i]=1;
        auto& x=work[i];
        int a=jb[i],b=mPrev[i],ready=now;
        if(x.v>=0){if(!travel(i))return false;ready=max(ready,x.drop);}
        else if(a>=0){if(!machine(a))return false;ready=max(ready,work[a].end);}
        if(b>=0){if(!machine(b))return false;ready=max(ready,work[b].end);}
        int setup=b>=0?d.change[x.k][c[b]][c[i]]:d.initial[x.k][c[i]];
        int time=d.proc[c[i]][x.k]+setup;
        int start=ready;
        if(!released(i)){
            start=orig[i].end-time;
            if(start<ready)return false;
        }
        x.start=start;x.end=start+time;
        colorM[i]=2;return true;
    }
    Cost estimate(int i,int other){
        focus=i;mate=other;
        fill(colorM.begin(),colorM.end(),0);fill(colorV.begin(),colorV.end(),0);
        Cost total=0;
        for(int j=0;j<d.n;j++){
            int tip=idx[j].back();
            if(!machine(tip))return -1;
            total+=Cost(weight(j,rush))*max(0,work[tip].end-due[j]);
        }
        return total;
    }
};

struct LogET{
    Result selected;
    LL used=0,cap=0;
    int tried=0,feasible=0,accepted=0,rounds=0;
};
LogET optimizeGraph(const Shop& d,const Plan& hard,const VI& due,int j,int now,const Result& initial,LL budget,bool elastic){
    Tick start=Clock::now();
    LogET out;out.cap=budget;out.selected=initial;out.selected.stamp=0;
    auto& best=out.selected;
    int prior=-1;
    while(micros(start)<budget && best.cost>0 && out.rounds<128){
        Graph g(d,best.plan,int(hard.size()),due,j,now,elastic);
        auto last=best.cost;
        out.rounds++;
        auto consider=[&](int pivot,int other){
            if(micros(start)>=budget)return;
            out.tried++;
            Cost loss=g.estimate(pivot,other);
            if(loss<0)return;
            out.feasible++;
            if(loss>=best.cost)return;
            auto measured=liveAudit(d,g.work,hard,-1,j,now,due);
            require(measured==loss,"graph validation mismatch");
            Result changed{g.work,loss,0,-5};
            LL stamp=micros(start);
            if(stamp<budget){
                changed.stamp=stamp;best=move(changed);
                out.accepted++;prior=pivot;
            }
        };
        consider(-1,-1);
        if(prior>=0 && g.pivot.size()>1){
            auto it=find(g.pivot.begin(),g.pivot.end(),prior);
            if(it!=g.pivot.end())rotate(g.pivot.begin(),it+1,g.pivot.end());
        }
        for(int i:g.pivot){
            if(micros(start)>=budget)break;
            int mate=g.js[i],old=g.orig[i].k;
            auto entered=best.cost;
            VI machines;
            for(auto [k,p]:d.opts[g.c[i]])machines.push_back(k);
            sort(machines.begin(),machines.end(),[&](int a,int b){
                return make_pair(d.proc[g.c[i]][a],a)<make_pair(d.proc[g.c[i]][b],b);
            });
            for(int k:machines){
                if(micros(start)>=budget)break;
                VI reduced=g.M[old];auto hole=find(reduced.begin(),reduced.end(),i);
                int origPos=int(hole-reduced.begin());reduced.erase(hole);
                Graph::link(reduced,g.mPrev);
                VI ins=(k==old?reduced:g.M[k]);
                int minpos=0;
                while(minpos<int(ins.size()) && ins[minpos]<g.h)minpos++;
                VI order;
                for(int pos=minpos;pos<=int(ins.size());pos++)order.push_back(pos);
                auto merit=[&](int at){
                    int after=at?g.orig[ins[at-1]].end:now;
                    int earliest=g.jb[i]<0?now:g.orig[g.jb[i]].end;
                    int pred=at?g.c[ins[at-1]]:-1;
                    int lead=pred<0?d.initial[k][g.c[i]]:d.change[k][pred][g.c[i]];
                    int delta=lead;
                    if(at<int(ins.size())){
                        int next=g.c[ins[at]];
                        delta+=d.change[k][g.c[i]][next]-(pred<0?d.initial[k][next]:d.change[k][pred][next]);
                    }
                    return make_pair(abs(max(now,after)-max(now,earliest))+delta,at);
                };
                sort(order.begin(),order.end(),[&](int a,int b){return merit(a)<merit(b);});
                g.work[i].k=k;
                for(int pos:order){
                    if(micros(start)>=budget)break;
                    int successor=pos<int(ins.size())?ins[pos]:-1;
                    g.mPrev[i]=pos?ins[pos-1]:-1;
                    if(successor>=0)g.mPrev[successor]=i;
                    if(!d.a){
                        if(k!=old||pos!=origPos)consider(i,-1);
                    }else{
                        int second=(k!=old?mate:-1);
                        Matrix base=g.V;
                        int origV=g.orig[i].v;
                        for(int item:{i,second})if(item>=0 && g.orig[item].v>=0){
                            auto& seq=base[g.orig[item].v];
                            seq.erase(find(seq.begin(),seq.end(),item));
                        }
                        auto addTrip=[&](int item,int who,Matrix& vehicles,int offset){
                            auto& x=g.work[item];
                            if(g.from(item)==x.k+1){
                                x.v=x.depart=x.load=x.drop=-1;return;
                            }
                            x.v=who;
                            auto& seq=vehicles[who];
                            int low=0;
                            while(low<int(seq.size())&&seq[low]<g.h)low++;
                            int goal=(item==i?(pos?g.orig[ins[pos-1]].end:now):g.orig[item].start);
                            int at=low;
                            while(at<int(seq.size()) && g.orig[seq[at]].drop<=goal)at++;
                            at=clamp(at+offset,low,int(seq.size()));
                            seq.insert(seq.begin()+at,item);
                        };
                        int nv=g.from(i)==k+1?1:d.a;
                        for(int v=0;v<nv && micros(start)<budget;v++){
                            int who=((origV>=0?origV:0)+v)%d.a;
                            for(int offset:{0,-1,1}){
                                if(nv==1&&offset!=0)continue;
                                Matrix layout=base;
                                addTrip(i,who,layout,offset);
                                if(second>=0)addTrip(second,g.orig[second].v>=0?g.orig[second].v:(who+1)%d.a,layout,0);
                                for(auto& seq:layout)Graph::link(seq,g.vPrev);
                                consider(i,second);
                            }
                        }
                        for(auto& seq:g.V)Graph::link(seq,g.vPrev);
                        g.work[i]=g.orig[i];g.work[i].k=k;
                        if(second>=0)g.work[second]=g.orig[second];
                    }
                    if(successor>=0)g.mPrev[successor]=g.mPrev[i];
                }
                g.work[i].k=old;
                Graph::link(g.M[k],g.mPrev);
                Graph::link(g.M[old],g.mPrev);
            }
            if(best.cost<entered)break;
        }
        if(best.cost==last)break;
    }
    out.used=micros(start);
    require(liveAudit(d,best.plan,hard,-1,j,now,due)==best.cost,"accepted feasible");
    return out;
}
