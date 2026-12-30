#pragma once
#include <functional>
namespace hm {
using Num=long long;
using Mat=vector<vector<Num>>;
constexpr Num oo=1LL<<52;
struct Match {
    VI selected,owner;
    vector<Num> u,v;
    Num value=0;
    explicit Match(const Mat& a){
        int m=int(a.size()),n=int(a.front().size());
        require(n>=m,"not enough slots");
        VI paired(n+1,0),via(n+1);
        vector<Num> left(m+1),right(n+1),slack(n+1);
        vector<char> visited(n+1);
        for(int i=1;i<=m;i++){
            fill(slack.begin(),slack.end(),oo);
            fill(visited.begin(),visited.end(),char(0));
            paired[0]=i;
            int col=0;
            do{
                visited[col]=1;
                int row=paired[col],next=-1;
                Num diff=oo;
                for(int j=1;j<=n;j++)if(!visited[j]){
                    if(a[row-1][j-1]<oo){
                        auto red=a[row-1][j-1]-left[row]-right[j];
                        if(red<slack[j]){slack[j]=red;via[j]=col;}
                    }
                    if(slack[j]<diff){diff=slack[j];next=j;}
                }
                require(next>0,"no matching");
                for(int j=0;j<=n;j++){
                    if(visited[j]){left[paired[j]]+=diff;right[j]-=diff;}
                    else if(slack[j]!=oo)slack[j]-=diff;
                }
                col=next;
            }while(paired[col]!=0);
            do{
                int prev=via[col];
                paired[col]=paired[prev];
                col=prev;
            }while(col);
        }
        u.assign(left.begin()+1,left.end());v.assign(right.begin()+1,right.end());
        owner.resize(n);selected.assign(m,-1);
        for(int j=0;j<n;j++){
            int i=owner[j]=paired[j+1]-1;
            if(i<0){require(v[j]==0,"free column potential");continue;}
            selected[i]=j;
            require(a[i][j]==u[i]+v[j]&&v[j]<=0,"complementarity");
            value+=a[i][j];
        }
        require(value==-right[0],"dual gap");
    }
    Mat paths(const Mat& a)const{
        int m=int(selected.size()),n=int(owner.size());
        // All unmatched columns can be represented by a single free vertex.
        Mat dist(m+1,vector<Num>(m+1,oo));
        dist[m][m]=0;
        for(int i=0;i<m;i++){
            dist[m][i]=-v[selected[i]];
            for(int j=0;j<n;j++)if(a[i][j]<oo){
                auto r=a[i][j]-u[i]-v[j];
                require(r>=0,"negative reduced cost");
                int z=owner[j]<0?m:owner[j];
                dist[i][z]=min(dist[i][z],r);
            }
        }
        for(int k=0;k<=m;k++)for(int i=0;i<=m;i++)if(dist[i][k]<oo)
            for(int j=0;j<=m;j++)dist[i][j]=min(dist[i][j],dist[i][k]+dist[k][j]);
        return dist;
    }
    Num force(const Mat& a,const Mat& dist,int i,int j)const{
        if(a[i][j]>=oo)return oo;
        int k=owner[j]<0?int(selected.size()):owner[j];
        return min(oo,a[i][j]-u[i]-v[j]+dist[k][i]);
    }
};
int testMatch(){
    mt19937 gen(20261224);LL total=0,forced=0,strict=0,tied=0;
    for(int m=1;m<=6;m++)for(int r=0;r<110;r++){
        int n=m+r%4;
        Mat a(m,vector<Num>(n,oo));
        for(int i=0;i<m;i++)for(int j=0;j<n;j++)if(i==j||gen()%4)
            a[i][j]=int(gen()%(r%2?7:47))-int(r%2?3:23);
        auto z=Match(a);auto dist=z.paths(a);Mat ref(m,vector<Num>(n,oo));
        VI order(m),taken(n);
        function<void(int,Num)> check=[&](int i,Num p){
            if(i==m){
                ++total;
                for(int b=0;b<m;b++)ref[b][order[b]]=min(p,ref[b][order[b]]);
                return;
            }
            for(int j=0;j<n;j++)if(a[i][j]<oo&&!taken[j]){
                order[i]=j;taken[j]=1;
                check(i+1,p+a[i][j]);taken[j]=0;
            }
        };
        check(0,0);
        require(*min_element(ref[0].begin(),ref[0].end())==z.value,"bad match");
        for(int i=0;i<m;i++)for(int j=0;j<n;j++){
            Num e=ref[i][j]==oo?oo:ref[i][j]-z.value;
            require(e==z.force(a,dist,i,j),"force value");
            forced++;
            if(e<oo&&a[i][j]-z.u[i]-z.v[j]<e)strict++;
            if(e==0&&j!=z.selected[i])tied++;
        }
    }
    require(tied>0&&strict>0,"missing counterexample");
    cout<<"PASS match 660 complete "<<total<<" forced "<<forced<<" reduced_understates "<<strict<<" ties "<<tied<<"\n";
    return 0;
}
}
