// Newton coefficients of G and K, all four cuts and five with a repetition.
#include <array>
#include <cassert>
#include <iostream>
#include <algorithm>
#include <string>
#include <map>
#include <climits>
using namespace std;
using I=long long;
using Counts=array<int,16>;
struct V{
  I a[16]={}; // half-sign sums, Fourier variables on the sixteen sign words
  V operator+(const V& b)const{V w;for(int i=0;i<16;i++)w.a[i]=a[i]+b.a[i];return w;}
};
int sg(int i){return __builtin_parity(i)?-1:1;}
V fourier(Counts f){
 V v;
 for(int i=0;i<16;i++)for(int j=0;j<16;j++)v.a[j]+=f[i]*sg(i&j);
 for(I& x:v.a){assert(x%2==0);x/=2;}
 for(int j:{1,2,4,8})assert(v.a[j]==0);
 return v;
}

#include <vector>
#include <set>
using Word=vector<int>;
using Perm=array<int,48>;
array<V,48> G;
vector<Counts> atoms;
using Slots=array<I,256>;
Slots start(){Slots dp{};dp[0]=1;return dp;}
Slots add(Slots dp, int g){
 // Each new color is either unused, or fills exactly one allowed slot.
 for(int i=0;i<16;i++)for(int j=0;j<atoms[g][i];j++){
    int r=0;
    for(int k=0;k<4;k++)r|=1<<(2*k+((i>>k)&1));
    for(int t=254;t>=0;t--)if(dp[t])
      for(int b=r&~t;b;b&=b-1)dp[t|(b&-b)]+=dp[t];
 }
 return dp;
}
vector<Perm> grp, subgrp;
void prepare(){
 for(int i=0;i<8;i++){
   Counts t{};t[i]=t[15^i]=1;atoms.push_back(t);
 }
 for(int M=2;M<=3;M++)for(int a=-1;a<=1;a++)for(int b=-1;b<=1;b++)for(int c=-1;c<=1;c++)for(int d=-1;d<=1;d++){
   if(abs(a)+abs(b)+abs(c)+abs(d)!=2*M-2) continue;
   Counts t{};
   for(int i=0;i<8;i++){
     int y=sg(i)*(a+b*sg(i&1)+c*sg(i&2)+d*sg(i&4))/2;
     t[y>=0?i:15^i]=abs(y);
   }
   atoms.push_back(t);
 }
 assert(atoms.size()==48);
 map<Counts,int> ix;
 for(int i=0;i<48;i++){G[i]=fourier(atoms[i]);ix[atoms[i]]=i;}
 assert(ix.size()==48);
 array<int,4> P={1,2,4,8};
 do{
  for(int mask=0;mask<16;mask++){
    Perm q;
    for(int i=0;i<48;i++){
      Counts a{};
      for(int j=0;j<16;j++){
        int u=mask;
        for(int k=0;k<4;k++)if((j>>k)&1)u^=P[k];
        a[u]=atoms[i][j];
      }
      q[i]=ix.at(a);
    }
    if(P[0]==1) subgrp.push_back(q); grp.push_back(q);
  }
 }while(next_permutation(P.begin(),P.end()));
 assert(grp.size()==384);
}

#include <fstream>
I fall(int n,int r){I a=1;for(int i=0;i<r;i++)a*=n-i;return a;}
int pc(int n){return __builtin_popcount(n);}
int choose[58][6];
int rankof(const Word& t){int k=0;for(int j=0;j<(int)t.size();j++)k+=choose[t[j]+j][j+1];return k;}
struct Val{I G,K;};
Val eval(const Word& t,int s){
    int m=0;
    for(int i:t)m+=G[i].a[0];
    if(m<s)return {0,0};
    I dp[1024]={1};int all=(1<<(2*s))-1;
    // When s=5 cut #5 repeats #1.
    for(int i:t)for(int x=0;x<16;x++)if(atoms[i][x]){
        int mask=0;for(int j=0;j<s;j++)mask|=1<<(2*j+((x>>(j%4))&1));
        for(int v=0;v<atoms[i][x];v++)
        for(int u=all-1;u>=0;u--)if(dp[u])
            for(int a=mask&~u;a;a&=a-1)dp[u+(a&-a)]+=dp[u];
    }
    I K=0,S=0;
    for(int a=0;a<(1<<s);a++){
        int r=pc(a),q=0;
        for(int j=0;j<s;j++)if(a>>j&1)q|=3<<(2*j);
        K+=(((s-r)&1)?-1:1)*fall(m-r,s-r)*fall(m-r+1,s-r)*dp[q];
        if(r==2)S+=fall(m,2)*fall(m,2)-dp[q];
    }
    I g=dp[all]-fall(m,s)*fall(m,s)+fall(m-2,s-2)*fall(m-1,s-2)*S;
    return {g,K};
}
vector<Val> coeff[6];
struct Stat{int reps=0,all=0,zg=0,ng=0,zk=0,nk=0;I mg=LLONG_MAX,mk=LLONG_MAX,pg=LLONG_MAX,pk=LLONG_MAX;};
ofstream detail;
void process(const Word& t,int s,Stat& v){
    int r=t.size();
    if(coeff[r][rankof(t)].G!=LLONG_MIN)return;
    auto z=eval(t,s);auto val=z;
    Word u;
    for(int a=1;a<(1<<r)-1;a++){
        u.clear();for(int j=0;j<r;j++)if(a>>j&1)u.push_back(t[j]);
        auto low=coeff[u.size()][rankof(u)];assert(low.G!=LLONG_MIN);
        z.G-=low.G;z.K-=low.K;
    }
    int w=0;
    for(auto&g:(s==4?grp:subgrp)){
        u.clear();for(int j:t)u.push_back(g[j]);sort(u.begin(),u.end());
        auto& pos=coeff[r][rankof(u)];
        if(pos.G==LLONG_MIN){pos=z;w++;}
        else assert(pos.G==z.G && pos.K==z.K);
    }
    detail<<s<<','<<r<<',';
    for(int i=0;i<r;i++)detail<<(i?" ":"")<<t[i];
    detail<<','<<w<<','<<val.G<<','<<val.K<<','<<z.G<<','<<z.K<<'\n';
    v.reps++;v.all+=w;v.zg+=z.G==0;v.ng+=z.G<0;v.zk+=z.K==0;v.nk+=z.K<0;
    v.mg=min(v.mg,z.G);v.mk=min(v.mk,z.K);
    if(z.G>0)v.pg=min(v.pg,z.G);
    if(z.K>0)v.pk=min(v.pk,z.K);
}

void visit(Word& t,int k,int s,Stat& v){
    if(k==0){process(t,s,v);return;}
    for(int i=t.empty()?0:t.back();i<48;i++){
        t.push_back(i);visit(t,k-1,s,v);t.pop_back();
    }
}
int main(int argc,char**argv){
    assert(argc==2);detail.open(argv[1]);assert(detail);
    prepare();assert(subgrp.size()==96);
    for(int i=0;i<48;i++)for(int j:{1,2,4,8})assert(G[i].a[j]==0);
    detail<<"cuts,order,indices,orbit_size,G,K,diff_G,diff_K\n";
    for(int j=0;j<58;j++){choose[j][0]=1;for(int i=1;i<=5;i++)choose[j][i]=j?choose[j-1][i-1]+choose[j-1][i]:0;}
    cout<<"cuts,order,orbits,multisets,zero_G,negative_G,zero_K,negative_K,min_G,min_K,minpos_G,minpos_K"<<endl;
    for(int s:{4,5})for(int r=1;r<=5;r++){
        int total=choose[48+r-1][r];coeff[r].assign(total,{LLONG_MIN,LLONG_MIN});
        Stat z;Word t;visit(t,r,s,z);assert(z.all==total);
        cout<<s<<','<<r<<','<<z.reps<<','<<z.all<<','<<z.zg<<','<<z.ng<<','<<z.zk<<','<<z.nk<<','<<z.mg<<','<<z.mk<<','<<(z.pg==LLONG_MAX?0:z.pg)<<','<<(z.pk==LLONG_MAX?0:z.pk)<<endl;
        assert(!z.nk);
        if(s==4){assert(!z.ng&&!z.nk);if(r==5)assert(z.zk==z.reps);}
    }
    assert(detail);
}
