#pragma once

namespace fold10 {
using namespace dyn;
using frame5::Meter;
using frame5::checked;
template<Obj G,bool SD> struct Core {
    const Shop& d;const VI& dates;const Plan& p;const int h,now,N,J,M,W;
    Scratch& u;Op& op;const char method;
    const bool K,D,I,R,A;
    int x=0,hx=0,lx=0,rx=0,cx=0,own=0,ready=0,cd=0,delta=0,stamp=0;
    Cost base=0,del=0;
    Core(const Shop& data,const VI& due,const Plan& state,int fixed,int start,Scratch& workspace,Op& meter,char algorithm):
       d(data),dates(due),p(state),h(fixed),now(start),N(int(p.size())),J(d.n),M(d.m),W((J+7)&~7),
       u(workspace),op(meter),method(algorithm),K(method=='K'||method=='D'),D(method=='D'),
       I(method=='I'),R(method=='R'),A(method=='G'){
        static_assert(SD && G==TWT);require(method=='K',"fold method");
        require(N<NMAX&&J<=JMAX&&M<=MMAX&&N>=h&&(K||I||R||A),"dimension or arm");
    }
    __forceinline int setup(int m,int a,int b)const{
        if constexpr(!SD)return 0;
        return a?d.change[m][u.cls[a]][u.cls[b]]:d.initial[m][u.cls[b]];
    }
    __forceinline Cost price(int j,int t)const{
        return Cost(u.weights.e[j])*fun<G>(t,u.due[j]);
    }
    __forceinline int capacity(int j,int t)const{
        if constexpr(G==NU)return t>u.due[j]?BAD:u.due[j];
        return max(t,u.due[j]);
    }
    __forceinline bool path(int a,int b)const{
        return a&&b&&u.ancestors[b].e[u.mch[a]]>=a;
    }
    __forceinline int rawIndex(int i)const{return u.pos[i];}
    __forceinline const int* original(int i)const{return u.raw[rawIndex(i)].e;}
    __forceinline int jm(int i)const{return u.sj[i]==x?lx:u.sj[i];}
    __forceinline int mm(int i)const{return u.sm[i]==x?cx:u.sm[i];}
    __forceinline int preJ(int i)const{return u.pj[i]==x?hx:u.pj[i];}
    __forceinline int preM(int i)const{return u.pm[i]==x?rx:u.pm[i];}
    __forceinline int length(int i)const{return i==cx?cd:u.dur[i];}
    __forceinline int jobOf(int i)const{return u.job[i];}
    __forceinline bool cycle(int a,int b)const{return path(lx,a)||path(b,hx);}
    __forceinline bool affected(int i)const{
        return path(i,x)||(SD&&delta&&path(i,cx));
    }
    void prepare(){
        ++op.rounds;
        memset(u.last,0,J*sizeof(int));memset(u.bestM,0,M*sizeof(int));
        memset(u.first,0,M*sizeof(int));memset(u.tailFix,0,M*sizeof(int));
        memset(u.version,0,(N+1)*sizeof(int));memset(u.marked,0,(N+1)*sizeof(int));
        memset(u.flags,0,(N+1)*sizeof(int));memset(u.ancestors,0,sizeof(Reach));
        memset(u.critical,0,(N+1)*sizeof(Bits));
        if(K)memset(u.must,0,(N+1)*sizeof(Bits));
        u.pos[0]=u.end[0]=u.dur[0]=u.tailJob[0]=u.dom[0]=u.depth[0]=u.proc[0]=u.mch[0]=0;
        u.sj[0]=u.sm[0]=u.pm[0]=u.pj[0]=0;
        int offset[JMAX];offset[0]=1;
        for(int j=1;j<J;++j)offset[j]=offset[j-1]+int(d.jobs[j-1].size());
        for(int i=1;i<=N;++i){
            const auto& z=p[i-1];int j=z.j,m=z.k;
            u.pos[i]=offset[j]+z.o;
            u.job[i]=j;u.mch[i]=m;u.cls[i]=d.jobs[j][z.o];
            u.end[i]=z.end;u.dur[i]=z.end-z.start;
            u.proc[i]=SD?d.proc[u.cls[i]][m]:u.dur[i];
            int a=u.pj[i]=u.last[j],b=u.pm[i]=u.bestM[m];
            if(a)u.sj[a]=i;
            if(b)u.sm[b]=i;else u.first[m]=i;
            u.sj[i]=u.sm[i]=0;
            u.last[j]=u.bestM[m]=i;
            for(int w=0;w<M;w+=16){
                auto s=_mm256_load_si256((const __m256i*)(u.ancestors[a].e+w));
                auto v=_mm256_load_si256((const __m256i*)(u.ancestors[b].e+w));
                _mm256_store_si256((__m256i*)(u.ancestors[i].e+w),_mm256_max_epu16(s,v));
            }
            u.ancestors[i].e[m]=uint16_t(i);
            if(i<=h){u.tailFix[m]=i;continue;}
            require(z.start==max(now,max(u.end[a],u.end[b])),"noncompact");
            if(K){
                int w=0;
                if(z.start>now){
                    if(u.end[a]==u.end[b]){
                        if(a>h&&b>h){
                            while(a!=b){
                                if(u.depth[a]>=u.depth[b])a=u.dom[a];else b=u.dom[b];
                            }
                            w=a;
                        }
                    }else{int q=u.end[a]>u.end[b]?a:b;if(q>h)w=q;}
                }
                u.dom[i]=w;u.depth[i]=u.depth[w]+1;
            }
        }
        for(int j=0;j<W;++j){
            u.raw[0].e[j]=u.local[0].e[j]=u.lb[0].e[j]=u.dummy.e[j]=NEG;
            u.weights.e[j]=j<J?wt<G>(j):0;
            u.baseCap.e[j]=0;
            if(j>=J)continue;
            int t=u.last[j];
            u.due[j]=dueDate<G>(dates,j);
            u.baseCap.e[j]=capacity(j,u.end[t]);
            base+=price(j,u.end[t]);
            if(t>h&&u.end[t]>u.due[j]){
                u.critical[t].set(j);
                if(K)u.must[t].set(j);
            }
        }
        for(int i=N;i>h;--i){
            u.tailJob[i]=u.proc[i]+u.tailJob[u.sj[i]];
            u.terminal[i]=u.sj[i]?-1:jobOf(i);
            int t=u.end[i]-u.dur[i];
            for(int a:{u.pj[i],u.pm[i]})if(a>h&&u.end[a]==t)u.critical[a].join(u.critical[i]);
            if(K)u.must[u.dom[i]].join(u.must[i]);
            u.priority[i]=u.critical[i].count(ordinary,G==CT)*u.dur[i];
        }
    }
    VI order()const{
        VI ids;ids.reserve(N-h);
        for(int i=h+1;i<=N;++i)if(u.priority[i]>0)ids.push_back(i);
        sort(ids.begin(),ids.end(),[&](int a,int b){
             return u.priority[a]!=u.priority[b]?u.priority[a]>u.priority[b]:a<b;});
        return ids;
    }
    // Inclusive duration profile. NEG is canonical, also for absent paths
    // in a dirty row, so unchanged rows can stop propagation by equality.
    template<bool check> __forceinline bool row(int *dest,const int *s,const int *m,int len,int term)const{
        auto change=_mm256_setzero_si256();
        auto minus=_mm256_set1_epi32(NEG),add=_mm256_set1_epi32(len);
        for(int j=0;j<W;j+=8){
            auto best=_mm256_max_epi32(get(s+j),get(m+j));
            auto v=_mm256_blendv_epi8(minus,_mm256_add_epi32(best,add),_mm256_cmpgt_epi32(best,minus));
            if(unsigned(term-j)<8U){
                auto b=_mm256_cmpeq_epi32(_mm256_set1_epi32(term-j),_mm256_setr_epi32(0,1,2,3,4,5,6,7));
                v=_mm256_blendv_epi8(v,add,b);
            }
            if constexpr(check)change=_mm256_or_si256(change,_mm256_xor_si256(v,get(dest+j)));
            put(dest+j,v);
        }
        if constexpr(check)return !_mm256_testz_si256(change,change);
        return true;
    }
    void profiles(const Direction& state){
        if(!(K||A))return;
        if(K){
            int active=N-h;
            int stride=(active+63)>>6;
            u.stride=(stride>8?0:stride);
            if(u.stride){
                memset(u.drop,0,sizeof(uint64_t)*stride*active);
                for(int i=N;i>h;--i){
                    int a=u.dom[i];
                    if(!a)continue;
                    int k=i-h-1;
                    auto s=u.drop+k*stride,r=u.drop+(a-h-1)*stride;
                    r[k>>6]|=1ULL<<(k&63);
                    for(int w=k>>6;w<stride;++w)r[w]|=s[w];
                }
            }
        }
        bool change=D&&state.warm;
        if(change){
            memset(u.qual,0,(N+1)*sizeof(int));
            for(int s:state.seed)u.qual[s]=1;
        }
        for(int i=N;i>h;--i){
            int key=rawIndex(i);
            if(change&&!u.qual[key])continue;
            int *r=u.raw[key].e;
            auto a=original(u.sj[i]),b=original(u.sm[i]);
            if(change){
                ++op.refresh;
                if(row<true>(r,a,b,u.dur[i],u.terminal[i])){
                    ++op.dirty;
                    u.qual[rawIndex(u.pm[i])]=1;u.qual[rawIndex(u.pj[i])]=1;
                }
            }else{++op.initial;row<false>(r,a,b,u.dur[i],u.terminal[i]);}
        }
    }
    Direction advance(const Insert& v)const{
        Direction next;
        next.warm=D;
        if(D){
            int i=0;
            for(int k:{v.x,u.pm[v.x],v.a,SD?u.sm[v.x]:0,SD?v.b:0})
                next.seed[i++]=rawIndex(k);
        }
        return next;
    }
    void bind(int k){
        x=k;hx=u.pj[x];lx=u.sj[x];rx=u.pm[x];cx=u.sm[x];
        own=jobOf(x);ready=max(now,u.end[hx]);
        cd=cx?setup(u.mch[x],rx,cx)+u.proc[cx]:0;delta=cd-u.dur[cx];
    }
    bool enough(Cost target)const{
        // Include the possible savings on the old immediate successor.
        int tmin=u.dur[x];
        for(auto [k,t]:d.opts[u.cls[x]])tmin=min(tmin,t);
        int s=max(now,u.end[rx]);
        if(cx&&u.pj[cx]&&!path(x,u.pj[cx]))s=max(s,u.end[u.pj[cx]]);
        Cost win=0;
        for(int q=0;q<(J+63)/64;++q){
            uint64_t bits=u.must[x].w[q];
            while(bits){
                unsigned long idx;_BitScanForward64(&idx,bits);bits&=bits-1;
                int j=64*q+int(idx);
                int job=ready+tmin+((!lx&&own==j)?0:original(lx)[j]);
                int t=max(job,s+original(cx)[j]+delta);
                win+=price(j,u.end[u.last[j]])-price(j,max(0,t));
                if(win>base-target)return true;
            }
        }
        return false;
    }
    __forceinline void update(int j,int t){
        int before=u.end[u.last[j]];
        del+=price(j,t)-price(j,before);u.cap.e[j]=capacity(j,t);
    }
    void remove(){
        ++op.deleted;
        memcpy(u.c,u.end,(N+1)*sizeof(int));memcpy(u.cap.e,u.baseCap.e,W*sizeof(int));
        del=base;
        if(!lx){
            update(own,u.end[hx]);
            if(!I){fill_n(u.dummy.e,W,NEG);u.dummy.e[own]=0;}
        }
        if(K&&u.stride){
            auto p0=u.drop+(x-h-1)*u.stride;
            for(int w=(x-h-1)>>6;w<u.stride;++w){
                uint64_t mask=p0[w];
                while(mask){
                    unsigned long pos;_BitScanForward64(&pos,mask);mask&=mask-1;
                    int i=h+1+(w<<6)+int(pos);
                    int t=max(now,max(u.c[preJ(i)],u.c[preM(i)]))+length(i);
                    u.c[i]=t;++op.changed;
                    if(u.terminal[i]>=0)update(u.terminal[i],t);
                }
            }
            return;
        }
        Pending q;q.reset();
        if(lx)q.push(lx);
        if(cx)q.push(cx);
        while(q.top){
            int i=q.pop();
            int t=max(now,max(u.c[preJ(i)],u.c[preM(i)]))+length(i);
            if(t==u.end[i])continue;
            u.c[i]=t;++op.changed;
            if(u.terminal[i]>=0)update(u.terminal[i],t);
            if(u.sm[i])q.push(u.sm[i]);
            if(u.sj[i])q.push(u.sj[i]);
        }
    }
const int* patch(int i){
        if(!affected(i))return original(i);
        if(u.marked[i]==x)return u.local[i].e;
        u.marked[i]=x;++op.patch;
        auto a=patch(jm(i)),b=patch(mm(i));
        row<false>(u.local[i].e,a,b,length(i),jm(i)?-1:jobOf(i));
        return u.local[i].e;
    }
    // Common score for all separable objectives, in the region where the
    // deletion graph gives a componentwise lower envelope.
    __forceinline Cost assess(const int* a,int q,const int* b,int time)const{
        auto x0=_mm256_set1_epi32(q),y0=_mm256_set1_epi32(time);
        auto zero=_mm256_setzero_si256(),acc=zero;
        for(int j=0;j<W;j+=8){
            auto top=_mm256_max_epi32(_mm256_add_epi32(get(a+j),x0),_mm256_add_epi32(get(b+j),y0));
            auto v=_mm256_sub_epi32(top,get(u.cap.e+j));
            if constexpr(G==NU)
                acc=_mm256_add_epi32(acc,_mm256_and_si256(_mm256_cmpgt_epi32(v,zero),get(u.weights.e+j)));
            else
                acc=_mm256_add_epi32(acc,_mm256_mullo_epi32(_mm256_max_epi32(v,zero),get(u.weights.e+j)));
        }
        return del+total(acc);
    }
    struct Release{int t;bool sign,hard;};
    __forceinline Release release(int b,int q,int db)const{
        if(!SD||!b||db==length(b))return {q,false,false};
        return {q+db-length(b),false,false};
    }
    Cost value(int b,int q,int db) {
        auto first=lx?original(lx):u.dummy.e;
        auto tail=patch(b);
        return assess(first,q,tail,release(b,q,db).t);
    }
    void visit(int k0,Insert& best){
        ++op.scanned;bind(k0);
        if(!enough(best.cost)){++op.skip;return;}
        remove();
        if(del>=best.cost){++op.pruned;return;}
        auto firstLine=lx?original(lx):u.dummy.e;
        for(auto [m,t]:d.opts[u.cls[x]]){
            int a=max(u.tailFix[m],int(u.ancestors[hx].e[m]));
            int b=a?u.sm[a]:u.first[m];
            for(;;){
                if(b==x)b=cx;
                if(path(lx,a))break;
                // A gap before a finished operation cannot be skipped blindly:
                // x itself may qualify for a shorter duration only at position one.
                int q=max(ready,u.c[a])+t+setup(m,a,x);
                ++op.probes;
                if(del>=best.cost||assess(firstLine,q,original(0),0)>=best.cost)break;
                int db=b?u.proc[b]+setup(m,x,b):0;
                ++op.price;
                Cost v=value(b,q,db);
                if(v<best.cost)best={x,m,a,b,q,v};
                if(!b)break;
                a=b;b=u.sm[a];
            }
        }
    }
    Insert choose(const Direction& state,Tick tic,LL limit){
        prepare();auto list=order();
        op.candidates+=list.size();
        Insert best;best.cost=base;
        if(base&&!list.empty()){
            profiles(state);
            for(int i:list){
                if(limit>0&&micros(tic)>=limit){++op.interrupted;return best;}
                visit(i,best);
                if(best.x){++op.moves;return best;}
            }
        }
        ++op.cert;
        return best;
    }
    Plan apply(const Insert& v){
        bind(v.x);
        Plan next=p;
        Act& a=next[x-1];
        a.k=v.k;a.end=v.q;
        a.start=a.end-d.proc[u.cls[x]][v.k]-setup(v.k,v.a,x);
        for(int i=0;i<=h;++i)u.c[i]=u.end[i];
        for(int i=h+1;i<=N;++i)if(i!=x){
            int j=i==lx?v.q:u.c[preJ(i)];
            int k=i==v.b?v.q:u.c[preM(i)];
            Act& y=next[i-1];
            y.start=max(now,max(j,k));
            int dur=i==v.b?u.proc[i]+setup(v.k,x,i):length(i);
            y.end=u.c[i]=y.start+dur;
        }
        sort(next.begin()+h,next.end(),[](const auto& a0,const auto& b0){
            return tie(a0.start,a0.j)<tie(b0.start,b0.j);
        });
        return next;
    }
};
template<Obj G,bool SD> struct Optim {
    const Shop& d;
    const VI& due;
    const Plan& hard;
    int at;
    Tick begin;
    Meter& ct;
    Scratch& scratch;
    char method;
    bool useChain;
    bool commit(Result& best,Result trial,LL limit){
        if(trial.cost>=best.cost)return false;
        require(checked<G>(d,due,trial.plan,hard,at)==trial.cost,"candidate");
        Result previous=move(best);
        best=move(trial);
        best.stamp=micros(begin);
        if(best.stamp>=limit){best=move(previous);++ct.common.expired;return false;}
        return true;
    }
    void descend(Result& best,LL limit){
        if(!best.cost||micros(begin)>=limit)return;
        Plan p=canonical(d,best.plan,hard);
        int h=int(hard.size());
        chain::rebuild(d,p,h,at);
        Cost val=obj<G>(d,due,p);
        require(val<=best.cost,"compact");
        bool changed=val<best.cost;
        while(val&&micros(begin)<limit){
            Core<G,SD> scan(d,due,p,h,at,scratch,ct.kernel,method);
            Insert step=scan.choose({},begin,limit);
            require(scan.base==val,"pricing state");
            if(!step.x)break;
            require(step.cost<val,"progress");
            auto& y=p[step.x-1];
            ++ct.common.repaired;
            ct.common.ordinaryMoves+=y.j<ordinary;
            ct.common.crossMachine+=step.k!=y.k;
            auto y1=scratch.pm[step.x];
            ct.common.internal+=y.j<ordinary&&y1>h&&p[y1-1].end==y.start&&step.k!=y.k;
            p=scan.apply(step);
            val=step.cost;changed=true;
        }
        if(changed){
            require(checked<G>(d,due,p,hard,at)==val,"applied");
            LL done=micros(begin);
            if(done<limit+30)best={move(p),val,done,-1};
        }
    }
    void improve(Result& best,LL limit,mt19937& rng){
        int h=int(hard.size());
        if(h==int(best.plan.size())||!best.cost)return;
        VI active;
        if(useChain){
            VI fixed(d.n);
            for(auto& a:hard)++fixed[a.j];
            for(int t=0;t<d.n;++t)if(fixed[t]<int(d.jobs[t].size()))active.push_back(t);
        }
        int cursor=0;
        Result work=best;
        bool restart=true;
        while(micros(begin)<limit-100&&best.cost){
            if(restart){
                descend(work,limit-110);
                commit(best,work,limit);
                if(micros(begin)>=limit-100||!best.cost)break;
                if(useChain){
                    auto finish=completion(d,best.plan);
                    auto rank=[&](int t){return wt<G>(t)*fun<G>(finish[t],dueDate<G>(due,t));};
                    stable_sort(active.begin(),active.end(),[&](int a,int b){return rank(a)>rank(b);});
                }
                cursor=0;restart=false;
            }
            if(cursor<min(6,int(active.size()))){
                Result trial;
                int t=active[cursor++];
                if(full5::Single<G>::repair(d,due,hard,best.plan,t,at,1,begin,limit-90,ct.job,trial)&&
                   commit(best,move(trial),limit)){
                    work=best;restart=true;++ct.common.chainWins;
                }
                continue;
            }
            Plan p=canonical(d,best.plan,hard);
            int count=1+int(rng()%3);
            for(int i=0;i<count;++i){
                int index=h+int(rng()%(p.size()-h)),lo=index,hi=index;
                Act a=p[index];
                while(lo>h&&p[lo-1].j!=a.j)--lo;
                while(hi+1<int(p.size())&&p[hi+1].j!=a.j)++hi;
                const auto& opts=d.opts[d.jobs[a.j][a.o]];
                a.k=opts[rng()%opts.size()].first;
                int pos=lo+int(rng()%(hi-lo+1));
                p.erase(p.begin()+index);p.insert(p.begin()+pos,a);
            }
            chain::rebuild(d,p,h,at);
            Cost val=obj<G>(d,due,p);
            work={move(p),val,0,-1};
            ++ct.common.escapes;
            bool won=commit(best,work,limit);
            descend(work,limit-110);
            won=commit(best,work,limit)||won;
            if(won){work=best;restart=true;}
        }
    }
};

}
