#include "stream.hpp"
namespace is10 {
using Post12=int(__cdecl*)(const int*,int,int,int);
struct Solve {
    Post12 post=nullptr;LL closeAt=0;
    const Book& book;
    const Shop& d;
    const Tick tic;
    const LL cap;
    const int seed;
    mt19937 rng;
    Meter stats;
    Result init,best;
    int mask=0,tried=0,switches=0,offers=0,late=0,firstMoves=0;
    Cost firstPrice;
    LL firstEnd=0;
    Solve(const Book& b,Tick t,LL us,int state,Result zero):book(b),d(b.d),tic(t),cap(us),seed(state),rng(state),init(move(zero)),best(init),firstPrice(best.cost){}
    // Synchronous transfer into the external receiver while search is running.
    void offer(const Result& trial,int bits,bool folded=false){
        if(trial.cost>=best.cost)return;
        Result rec;
        if(folded){
            auto x=book.unfold(trial.plan);bits=x.second;rec.plan=move(x.first);
        }else rec.plan=trial.plan;
        rec.cost=trial.cost;book.check(rec.plan,bits,rec.cost);
        if(micros(tic)>=closeAt){++late;return;}
        VI packet(rec.plan.size()*5);emit(packet.data(),rec.plan);
        int ack=post(packet.data(),int(rec.plan.size()),int(rec.cost),bits);
        require(ack>=0,"receiver rejected invalid packet");
        if(!ack){++late;return;}
        LL t=micros(tic);
        rec.stamp=t;best=move(rec);mask=bits;++offers;
    }
    void send(const Plan& plan,Cost value,int bits,bool fold){
        if(value<best.cost)offer({plan,value,0,-1},bits,fold);
    }
    void search(int bit,Result& run,LL stop){
        if(!run.cost||micros(tic)>=stop-100)return;
        Plan hard=book.prefix(bit);
        stream12::Opt<TWT,false,false> opt{d,due,hard,f,tic,stats,*mem,'K',true,[&](const Plan& p,Cost v){send(p,v,bit,false);}};
        opt.improve(run,stop,rng);
        offer(run,bit);
    }
    void trial(int bit,const Plan& p,LL end,bool flip){
        if(!best.cost||micros(tic)>=end-35)return;
        Plan hard=book.prefix(bit);Result q;
        if(full5::Single<TWT>::repair(d,due,hard,p,n,f,1,tic,end,stats.job,q)){
            ++tried;if(flip)++switches;
            offer(q,bit);
        }
    }
    void preselect(){
        LL limit=cap/5;unsigned preferred=0;
        for(int c:d.jobs[n]){
            auto opt=d.opts[c];stable_sort(opt.begin(),opt.end(),[](auto a,auto b){return a.second<b.second;});
            preferred|=signbit10(opt.front().first);
            if(__popcnt(preferred)>=3)break;
        }
        vector<pair<int,int>> menu;
        for(int x=book.mask;x;x=(x-1)&book.mask){
            int priority=4*int(__popcnt(x))-3*int(__popcnt(x&preferred));
            menu.emplace_back(priority,x);
        }
        sort(menu.begin(),menu.end());
        for(auto [rank,x]:menu){
            if(!best.cost||micros(tic)>=limit-35)break;
            trial(x,init.plan,limit,false);
        }
        firstPrice=best.cost;firstEnd=micros(tic);firstMoves=mask;
    }
    void fixed(char arm){
        if(arm!='N'&&book.mask)preselect();
        auto q=best;int state=mask;
        if(arm=='E'&&book.mask){
            search(state,q,cap/2-100);
            auto snap=best;state=mask;
            for(auto& v:book.cross)trial(state^signbit10(v.k),snap.plan,cap*7/10,true);
        }
        q=best;state=mask;
        search(state,q,cap-135);
    }
    void implicit(char arm){
        if(!book.mask){fixed('N');return;}
        FoldGuard guard(book);
        Result start=book.encode(init.plan);offer(start,0,true);
        require(start.cost<=init.cost,"encoding cannot increase");
        Result seedResult;
        if(full5::Single<TWT>::repair(*view,due,book.fixed,start.plan,n,f,1,tic,cap/5,stats.job,seedResult)){
            ++tried;
            if(seedResult.cost<start.cost){start=move(seedResult);offer(start,0,true);}
        }
        firstPrice=best.cost;firstEnd=micros(tic);firstMoves=mask;
        if(arm=='A'){
            stream12::Opt<TWT,true,true> opt{*view,due,book.fixed,f,tic,stats,*mem,'K',true,[&](const Plan& p,Cost v){send(p,v,0,true);}};
            opt.improve(start,cap-135,rng);
        }else{
            stream12::Opt<TWT,true,false> opt{*view,due,book.fixed,f,tic,stats,*mem,'K',true,[&](const Plan& p,Cost v){send(p,v,0,true);}};
            opt.improve(start,cap-135,rng);
        }
        offer(start,0,true);
    }
};
extern "C" __declspec(dllexport) int search12(int mode,int* data,int len,LL t0,LL cap,int seed,int initCost,LL* z,LL deadline,Post12 post){
    try{
        Tick start{chrono::duration_cast<Clock::duration>(chrono::nanoseconds(t0))};
        LL entry=micros(start);require(entry>=0,"clock mismatch");
        auto p=unpack(data,len);order10(p);
        Book book;Plan hard=book.prefix(0);
        Result q{canonical(*raw,p,hard),initCost,0,-1};book.check(q.plan,0,q.cost);
        Solve x(book,start,cap,seed,move(q));x.post=post;x.closeAt=deadline;
        if(mode=='A'||mode=='U')x.implicit(char(mode));
        else x.fixed(char(mode));
        auto& c=x.stats.kernel;
        z[0]=x.best.cost;z[1]=x.mask;z[2]=x.best.stamp;z[3]=entry;
        z[4]=x.tried;z[5]=x.switches;z[6]=x.offers;z[7]=x.late;z[8]=x.firstPrice;z[9]=x.firstMoves;z[10]=x.firstEnd;
        z[11]=c.rounds;z[12]=c.deleted;z[13]=c.probes;z[14]=c.price;z[15]=c.moves;z[16]=c.patch;
        z[17]=x.stats.common.escapes;z[18]=x.stats.common.chainWins;z[19]=book.mask;
        emit(data,x.best.plan);return int(x.best.plan.size());
    }catch(const exception& ex){fault=ex.what();return -1;}
}
}
