#pragma once
#include "query10.hpp"
namespace hold10 {
using dyn::TWT;
struct Space {
    block9::Memory mem;
    dyn::Scratch kernel;
};
struct Witness{
    int bank=-2,m=-1;
    block9::Move step;
};
struct Frame {
    cr::Initial out;
    Result seed;
    Witness proof;
    Counts count;
    frame5::Meter perf;
    Cost self=0,all=0;
    LL masks=0,branches=0,wanted=0,missed=0,full=0;
    LL seedtime=0,banktime=0;
    bool q_ready=false;
};
inline Plan route(const Shop& d,const Plan& original,int j,int width,int m,int at){
    Plan q=original;
    if(m>=0){
        auto it=find_if(q.begin()+width,q.end(),[&](auto& o){return o.j==j&&o.o==0;});
        require(it!=q.end(),"absent first operation");
        Act first=*it;first.k=m;q.erase(it);q.insert(q.begin()+width,first);
    }
    chain::rebuild(d,q,width,at);
    return q;
}
struct ShopView {
    const Shop& d;
    const VI& due;
    const pw::Window& win;
    const Reduction& allowed;
    const Plan& seed;
    const int urgent;
    const LL end;
    const Tick begin;
    Space& storage;
    Counts& count;
    // 'T' reduced. 'U' all sets. 'G' unique prefix. 'S' all singletons.
    template<class Fn>bool sweep(char mode,Fn& handle,LL& masks,LL& calls){
        const Mask every=pw::bit(d.m)-1;
        auto one=[&](Mask hold)->bool{
            ++masks;
            Mask targets=mode=='T'&&hold?allowed.target[lo(hold)]:every;
            if(!targets)return true;
            ++calls;
            int bank=-1;
            auto watch=[&](const Proposal& p){handle(bank,p);};
            if(!solveSet<false>(d,due,win,seed,hold,targets,8,storage.mem,count,begin,end,watch))return false;
            for(auto [m,dt]:d.opts[d.jobs[urgent][0]]){
                if(!(targets&pw::bit(m)))continue;
                if(end&&micros(begin)>=end)return false;
                bank=m;auto s=route(d,seed,urgent,int(win.ordinaryPlan.size()),m,win.f);
                if(!solveSet<false>(d,due,win,s,hold,pw::bit(m),8,storage.mem,count,begin,end,watch))return false;
            }
            return true;
        };
        if(!one(0))return false;
        if(mode=='C')return true;
        if(mode=='T'||mode=='S'){
            for(Mask w=win.machines;w;w&=w-1){
                Mask h=pw::bit(lo(w));
                if(!one(h))return false;
            }
            return true;
        }
        require(mode=='U'||mode=='G',"audit mask type");
        for(Mask h=0;h!=win.machines;){
            h=(h-win.machines)&win.machines;
            if(mode=='G'){
                // Skip sets containing both a machine and one of its window head ancestors.
                bool redundant=false;
                for(Mask w=h;w;w&=w-1){
                    int k=lo(w);
                    if((allowed.before[k]&(h^pw::bit(k)))!=0){redundant=true;break;}
                }
                if(redundant)continue;
            }
            if(!one(h))return false;
        }
        return true;
    }
};
struct Solver {
    const Shop& d;const VI& due;const Plan& old;
    int j,e,f,seed;char code;Space& w;
    static constexpr LL LOCK=4950,PACK=9950,SCREEN=4800;
    bool save(Result& current,Result cand,const Plan& hard,Tick t,LL limit){
        if(cand.cost>=current.cost)return false;
        require(liveAudit(d,cand.plan,hard,-1,j,f,due)==cand.cost,"save");
        Result old0=move(current);current=move(cand);current.stamp=micros(t);
        if(current.stamp>=limit){current=move(old0);return false;}
        return true;
    }
    void block(Frame& z,const pw::Window& win,Tick t){
        auto& out=z.out;Result& base=out.base;
        z.self=z.all=base.cost;
        if(!base.cost||micros(t)>=SCREEN)return;
        Reduction reduction(win);
        Result stand=base;Mask held=0;
        Witness witness;
        auto collect=[&](int bank,const Proposal& p){
            auto mask=p.mask;
            auto val=p.mv.cost;
            if(!mask||mask==pw::bit(p.m))z.self=min(z.self,val);
            z.all=min(z.all,val);
            if(val>=stand.cost)return;
            auto plan=p.plan();
            require(liveAudit(d,plan,p.hard,-1,j,f,due)==val,"proposal");
            Result candidate{move(plan),val,0,-1};
            Result nohold;
            if(!mask)nohold=candidate;
            LL tm=micros(t);
            if(tm>=LOCK){++z.missed;return;}
            Result prev=move(stand);Witness was=witness;Mask previous=held;
            stand=move(candidate);witness={bank,p.m,p.mv};held=mask;
            tm=micros(t);
            if(tm>=LOCK){stand=move(prev);witness=was;held=previous;++z.missed;return;}
            stand.stamp=tm;
            if(!mask){
                base=move(nohold);base.stamp=tm;
            }
        };
        ShopView set{d,due,win,reduction,z.seed.plan,j,SCREEN,t,w,z.count};
        z.wanted=d.m+LL(d.opts[d.jobs[j][0]].size());
        if(code=='X'){
            z.wanted+=reduction.pairs;
            for(auto [m,dt]:d.opts[d.jobs[j][0]])z.wanted+=pw::cardinality(reduction.source[m]);
        }
        z.full=set.sweep(code=='X'?'T':'C',collect,z.masks,z.branches);
        if(z.full)require(z.wanted==z.count.visited&&z.wanted==z.count.optimal,"all alternatives");
        z.banktime=micros(t);
        z.proof=witness;
        if(held){
            require(stand.cost<base.cost&&stand.stamp<LOCK,"hold");
            out.mask=held;out.mark=stand.stamp;
        }
        out.backup=move(stand);
    }
    void fallback(cr::Initial& out){
        auto p=canonical(d,schedule(d,old,-1,j,f,due,rules()[0]),fixedAt(d,old,f));
        auto val=audit(d,p,fixedAt(d,old,f),-1,j,f,due);
        out.first={move(p),val,0,-1};out.backup=out.base=out.first;out.fallback=1;
        require(!out.mask,"held fallback");
    }
    void run(Frame& z){
        cr::mode='R';
        if(code=='P'||code=='L'){z.out=cr::front(d,due,old,j,e,f,code=='P',false,seed);return;}
        auto& out=z.out;
        Tick begin=Clock::now();
        pw::Driver driver(d,old,due,j,e,f,begin);
        const pw::Window& win=driver.win;
        if(code=='D'){
            driver.early(true);
            auto& u=driver.v;
            out.mask=u.mask;out.early=out.mark=u.early;
            out.base=move(u.base);out.backup=move(u.first);
        }else{
            auto pool=packetAt(d,old,j,f,due,begin);
            out.base=move(pool.best);out.base.stamp=pool.us<10000?pool.us:0;
            Result repair;
            if(driver.repair(win.ordinaryPlan,old,j,1900,repair))
                save(out.base,move(repair),win.ordinaryPlan,begin,1900);
            out.backup=out.base;z.seed=out.base;
            z.seedtime=micros(begin);
            z.q_ready=out.base.stamp>0&&z.seedtime<10000;
            if(code=='X'||code=='C')block(z,win,begin);
            out.early=micros(begin);
        }
        out.first=out.backup;
        auto hard=win.prefix(out.mask);
        if(micros(begin)<PACK-100&&out.first.cost&&out.first.stamp>0){
            mt19937 gen(seed);
            frame5::Optim<TWT,false> engine{d,due,hard,f,begin,z.perf,w.kernel,'K',true};
            engine.improve(out.first,PACK,gen);
        }
        out.elapsed=micros(begin);
        if(!out.first.stamp&&out.elapsed>=10000)fallback(out);
        require(liveAudit(d,out.first.plan,hard,-1,j,f,due)==out.first.cost&&
            out.first.stamp<10000&&out.first.cost<=out.backup.cost,"final");
        require(!out.mask||(out.mark<5000&&out.backup.cost<out.base.cost),"invalid hold");
    }
};
}
