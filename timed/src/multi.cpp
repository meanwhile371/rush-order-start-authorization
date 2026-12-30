#include "multi.hpp"
#include <random>
#include <cmath>

Plan priorityPlan(const Shop& d,const Plan& fixed,int now,const VI& order,int penalty){
    State state(d);
    Plan path=fixed;
    for(auto& x:fixed)state.commit(d,x);
    for(int j:order){
        int o=state.next[j],c=d.jobs[j][o],ready=max(now,state.ready[j]),src=state.loc[j];
        Act best{};
        array<int,3> top{1000000000,0,0};
        for(auto [k,t]:d.opts[c]){
            int v=-1,go=-1,load=-1,drop=-1;
            if(d.a && k+1!=src){
                for(int a=0;a<d.a;a++){
                    int start=max(ready,state.free_at[a]),pick=start+d.tr[state.vehicle_loc[a]][src];
                    if(v<0||pick<load){v=a;go=start;load=pick;}
                }
                drop=load+d.tr[src][k+1];
            }
            int start=max(max(drop,ready),state.available[k]);
            int prep=state.last[k]<0?d.initial[k][c]:d.change[k][state.last[k]][c];
            int end=start+prep+t;
            array<int,3> key{4*end+penalty*prep,end,k};
            if(key<top){top=key;best={j,o,k,v,go,load,drop,start,end};}
        }
        state.commit(d,best);path.push_back(best);
    }
    return path;
}
struct Step{
    Result chosen;
    int frozen=0;
    LL elapsed=0, attempts=0, checks=0;
};
Step ig(const Shop& d,const VI& due,int now,int rush,const Result& fp,int seed){
    Tick begin=Clock::now();
    auto hard=fixedAt(d,fp.plan,now);
    auto full=canonical(d,fp.plan,hard);
    Step out{{full,fp.cost,0,-1},int(hard.size())};
    mt19937 rng(seed);
    VI ord;
    sort(full.begin()+hard.size(),full.end(),[](auto& a,auto& b){
        return tie(a.start,a.end,a.j)<tie(b.start,b.end,b.j);
    });
    for(int i=int(hard.size());i<int(full.size());i++)ord.push_back(full[i].j);
    Cost incumbent=fp.cost;
    VI bestOrder=ord;
    int it=0;
    while(ord.size()>1 && out.chosen.cost && micros(begin)<40000){
        int count=min(int(ord.size()),1+int(rng()%3)),penalty=int(rng()%3);
        VI moved,partial=ord;
        for(int k=0;k<count;k++){
            int pos=int(rng()%partial.size());
            moved.push_back(partial[pos]);partial.erase(partial.begin()+pos);
        }
        Cost cur=incumbent;
        for(int k=0;k<count;k++){
            int pos=0;
            Cost best=1000000000;
            int tries=min(24,int(partial.size())+1);
            for(int t=0;t<tries;t++){
                if(micros(begin)>=40000)break;
                int at=t==0?0:(t==1?int(partial.size()):(tries==int(partial.size()+1)?t-1:int(rng()%(partial.size()+1))));
                VI seq=partial;seq.insert(seq.begin()+at,moved[k]);seq.insert(seq.end(),moved.begin()+k+1,moved.end());
                auto trial=priorityPlan(d,hard,now,seq,penalty);
                Cost val=twt(due,completion(d,trial),rush);
                out.attempts++;
                if(val<best){best=val;pos=at;}
                if(val<out.chosen.cost){
                    require(val==liveAudit(d,trial,hard,-1,rush,now,due),"IG verification");
                    bestOrder=seq;
                    LL when=micros(begin);
                    if(when<40000){out.chosen={move(trial),val,when,-1};out.checks++;}
                }
            }
            partial.insert(partial.begin()+pos,moved[k]);
            cur=best;
        }
        double temp=max(1.0,double(incumbent)*.02);
        if(cur<=incumbent || generate_canonical<double,32>(rng)<exp(double(incumbent-cur)/temp)){
            ord=move(partial);incumbent=cur;
        }
        if(++it%10==0){ord=bestOrder;incumbent=out.chosen.cost;}
    }
    out.elapsed=micros(begin);
    return out;
}

Step fullws(const Shop& d,const VI& due,int now,int rush,const Result& fp){
    Tick begin=Clock::now();
    auto hard=fixedAt(d,fp.plan,now);
    Step out{{canonical(d,fp.plan,hard),fp.cost,0,-1},int(hard.size())};
    auto active=movable(d,hard);
    if(!active.empty()&&fp.cost){
        Stats st;Problem p{d,hard,rush,now,due};
        Search solve(p,out.chosen,st,begin,40000,0,active,1000000000LL);
        solve.run();
        out.attempts=st.nodes;out.checks=st.complete;
    }
    out.elapsed=micros(begin);
    return out;
}
Step et(const Shop& d,const VI& due,int now,int rush,const Result& fp){
    Tick begin=Clock::now();
    Update core=optimize(d,fp,rush,due,now,5000,false);
    auto hard=fixedAt(d,fp.plan,now);
    LL offset=max(5000LL,micros(begin));
    auto fresh=optimizeGraph(d,hard,due,rush,now,core.best,max(0LL,40000LL-offset),true);
    if(fresh.selected.cost<core.best.cost)fresh.selected.stamp+=offset;
    else fresh.selected.stamp=core.best.stamp;
    return {move(fresh.selected),int(hard.size()),micros(begin),fresh.tried,core.stats.moves+fresh.accepted};
}

int main(int argc,char**argv){
    try{
        if(argc==2&&string(argv[1])=="test"){
            ordinary=2;
            VI due{0,0,0,0},end{1,1,1,1};
            require(twt(due,end,3)==18,"all urgent weights");
            Act a{1,0,1,0,3,3,4,4,7},b{0,0,0,0,1,1,2,2,3};
            istringstream agv("2 2 1 3 2 0 1 2 0 1 1 2 1 0 3 1 1 4 1 0 2 "
                "3 0 0 1 1 1 2 0 2 1 5 0 0 0 1 0 0 2 2 0 2 0 3 0 2 2 4 1 1 1 1 "
                "0 2 3 1 0 3 4 2 0");
            Shop test(agv);State me(test);me.commit(test,a);me.commit(test,b);
            require(me.free_at[0]==4 && me.vehicle_loc[0]==2,"shuffled state");
            ordinary=1;
            auto plan=priorityPlan(test,{},2,{1,0,0},0);
            require(audit(test,plan,{},-1,1,2,{5,8})==twt({5,8},completion(test,plan),1),"IG");
            cout<<"weights, carried state, transport and IG checks OK\n";return 0;
        }
        require(argc==3,"input output");
        ifstream in(argv[1]);Shop base(in);
        ordinary=base.n;
        Plan normal=schedule(base,{},-1,-1,0,VI(base.n),rules()[0]);
        VI ref=completion(base,normal);
        int horizon=*max_element(ref.begin(),ref.end());
        int gap=max(55,(horizon+2)/5),first=max(1,(15*horizon+50)/100);
        string stem=argv[2];
        ofstream csv(stem+".csv"),trace(stem+".bin",ios::binary);
        csv<<"stream,pressure,scale,wave,template,arrival,fp,release,arm,cost0,cost,Pvalid,Pstamp,stamp,elapsed,attempts,checks,frozen,simulated\n";
        writePlan(trace,normal);
        int count=0;
        omp_set_dynamic(0);
        for(int stream=0;stream<min(4,int(base.rushes.size()));stream++)
        for(int pressure:{1,2})for(int sc:{100,10,1}){
            Shop d=base;
            array<Plan,4> prior{normal,normal,normal,normal};
            VI due=ref;
            for(int w=0;w<3;w++){
                int arr=first+gap*w;
                int fp=arr+(10*sc+99)/100;
                int now=arr+(50*sc+99)/100;
                int tpl=d.rushes[(stream+w)%d.rushes.size()];
                int j=d.n++;
                d.jobs.push_back(base.jobs[tpl]);d.tail.push_back(base.tail[tpl]);
                due.push_back(arr+pressure*d.tail[j][0]);
                Menu shared;
                if(w==0)shared=portfolio(d,normal,j,fp,due,10000);
                for(int rep=0;rep<4;rep++){
                    int arm=(rep+stream+pressure+sc+w)%4;
                    Menu menu=w==0?shared:portfolio(d,prior[arm],j,fp,due,10000);
                    auto& r=menu.best;
                    auto hard=fixedAt(d,r.plan,now);
                    Step out{r,int(hard.size())};out.chosen.stamp=0;
                    if(arm==1)out=fullws(d,due,now,j,r);
                    if(arm==2)out=ig(d,due,now,j,r,20261223+stream*1000+pressure*100+w);
                    if(arm==3)out=et(d,due,now,j,r);
                    require(out.chosen.stamp<40000&&out.chosen.cost<=r.cost,"unsafe update");
                    auto cmp=canonical(d,out.chosen.plan,hard);
                    require(liveAudit(d,cmp,hard,-1,j,now,due)==out.chosen.cost,"live replay failure");
                    csv<<stream<<','<<pressure<<','<<sc<<','<<w<<','<<tpl<<','<<arr<<','<<fp<<','<<now<<','<<arm<<','<<r.cost<<','
                       <<out.chosen.cost<<','<<menu.valid<<','<<r.stamp<<','<<out.chosen.stamp<<','<<out.elapsed<<','
                       <<out.attempts<<','<<out.checks<<','<<out.frozen<<",1\n";
                    writePlan(trace,r.plan);writePlan(trace,out.chosen.plan);
                    prior[arm]=move(out.chosen.plan);count++;
                }
            }
            trace.flush();csv.flush();
        }
        trace.close();csv.close();
        require(csv.good()&&trace.good(),"archive failed");
        cout<<"rows "<<count<<"\n";
        return 0;
    }catch(const exception& e){cerr<<e.what()<<endl;return 1;}
}
