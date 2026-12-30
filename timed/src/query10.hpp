#pragma once
#include "reduce10.hpp"
namespace hold10 {
struct Counts{
    LL branches=0,visited=0,empty=0,upstream=0,optimal=0,cuts=0;
    block9::Meters solver;
};
struct Proposal{
    const block9::Graph& g;Mask mask;int m;
    const Plan& hard;const block9::Move& mv;
    Plan plan()const{return mv.machine<0?g.p:g.materialize(mv);}
};
template<bool SD,class Observe>bool solveSet(const Shop& d,const VI& due,const pw::Window& win,const Plan& seed,
   Mask hold,Mask machines,int width,block9::Memory& mem,Counts& ct,Tick begin,LL limit,Observe& observe){
    if(!machines)return true;
    if(limit&&micros(begin)>=limit)return false;
    ++ct.branches;
    Plan hard=win.prefix(hold);
    Plan p=canonical(d,seed,hard);
    chain::rebuild(d,p,int(hard.size()),win.f);
    block9::Graph g(d,due,p,int(hard.size()),win.f);g.build<SD>();
    while(machines){
        if(limit&&micros(begin)>=limit)return false;
        int m=lo(machines);machines&=machines-1;
        int k=min(g.wid[m],width);
        ++ct.visited;ct.empty+=!hold;ct.upstream+=(hold&&!(hold&pw::bit(m)));
        block9::Move chosen;chosen.cost=g.cost;chosen.len=k;
        bool exact=true;
        if(k>1&&(g.active&pw::bit(m))){
            block9::Model a(g,m,k);a.build(mem.data);
            ++ct.solver.models;
            block9::Search solver(a,mem,ct.solver,g.cost,begin,limit);
            chosen=solver.solve();exact=!solver.expired;
        }
        if(exact)++ct.optimal;else ++ct.cuts;
        observe(Proposal{g,hold,m,hard,chosen});
        if(!exact)return false;
    }
    return true;
}
}
