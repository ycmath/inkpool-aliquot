// Local transversal histograms in height-three cells. No external libraries.
// g++ -O3 -std=c++17 local.cpp -o local
#include <iostream>
#include <array>
#include <map>
#include <fstream>
#include <set>
#include <vector>
#include <algorithm>
#include <numeric>
#include <cassert>
using namespace std;
constexpr int N=315;
using M = array<int,256>;
using H = array<int,21>;
using P = array<int,8>;
struct Term {int s,c,m;};
int pop(int x){return __builtin_popcount(x);}
vector<int> sub[256];
M costs(P perm){
  M a{};
  for(int s=1;s<256;s++){
    int seen=0;
    for(int i=0;i<8;i++) if(s>>i&1)
      for(int v=(8+perm[i])/2;v;v/=2)seen|=1<<v;
    a[s]=pop(seen)-pop(s)+1;assert(a[s]>=0 && a[s]<=4);
  }
  return a;
}
vector<M>C;
int D[N][N],D23[N][N],D34[N][N],D24[N][N];
struct Score{int loss=100000000,dist=1;array<int,3> ex{};};
Score B[7][21];
H prefix(H a){for(int t=1;t<=20;t++)a[t]+=a[t-1];return a;}
map<array<int,4>,H> hist;
H R[7];long long trials[7]={};
void update(int m,H a, int d,int y,int z,int w){
  ++trials[m];
  a=prefix(a);
  if(!d){R[m]=a;return;}
  assert(R[m][20]==a[20]);
  int r[]={0,y,z,w}, n=(m==5?3:(m==6?2:m));
  array<int,4> key={m,0,0,0};
  for(int i=0;i<n;i++)for(int j=0;j<i;j++){
    int u=r[i],v=r[j];
    key[1]+=D23[u][v];key[2]+=D34[u][v];key[3]+=D24[u][v];
  }
  assert(key[1]+key[2]+key[3]==d);
  auto it=hist.find(key);
  if(it==hist.end()){H high;high.fill(10000000);it=hist.emplace(key,high).first;}
  for(int t=0;t<=20;t++)it->second[t]=min(it->second[t],R[m][t]-a[t]);
  for(int t=0;t<20;t++){
    int v=R[m][t]-a[t]; Score &s=B[m][t];
    if(1LL*v*s.dist<1LL*d*s.loss)s={v,d,{y,z,w}};
  }
}
// Histogram of the union of two nonempty, disjoint masks.
vector<Term> pair_terms(int x,int y){
    int cnt[256][9]={};
    vector<Term> v;
    for(int s=1;s<256;s++){
        for(int a:sub[s])cnt[s][C[x][a]+C[y][s^a]]++;
        for(int c=0;c<=8;c++)if(cnt[s][c])v.push_back({s,c,cnt[s][c]});
    }
    return v;
}
int main(int argc,char**argv){
 for(int s=1;s<256;s++)for(int a=(s-1)&s;a;a=(a-1)&s)sub[s].push_back(a);
 P p={0,1,2,3,4,5,6,7}; map<M,int> idx; vector<P> aut;
 do{
    M c=costs(p);
    if(!idx.count(c)){idx[c]=C.size();C.push_back(c);}
    if(c==C[0])aut.push_back(p);
 }while(next_permutation(p.begin(),p.end()));
 assert(C.size()==N && aut.size()==128);
 set<int> reps;
 for(int y=0;y<N;y++){
    int low=y;
    for(auto perm:aut){
        M temp{};
        for(int s=1;s<256;s++){
            int t=0;for(int i=0;i<8;i++)if(s>>i&1)t|=1<<perm[i];
            temp[s]=C[y][t];
        }
        low=min(low,idx.at(temp));
    }
    reps.insert(low);
 }
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){
    for(int s=1;s<256;s++)if(pop(s)==2 && C[i][s]!=C[j][s]){
      D[i][j]++;
      int a=min(C[i][s],C[j][s]),b=max(C[i][s],C[j][s]);
      if(a==2 && b==3)++D23[i][j];else if(a==2)++D24[i][j];else ++D34[i][j];
    }
    assert((D[i][j]==0)==(i==j));
 }
 cerr<<"types "<<N<<", pair orbits "<<reps.size()<<"\n";
 vector<vector<Term>> L;
 for(int y:reps){
    H a2{},a6{};
    for(int s=1;s<255;s++)a2[C[0][s]+C[y][255^s]]++;
    for(int i=1;i<256;i++)if(pop(i)==2)
      for(int j=1;j<256;j++)if(pop(j)==2 && !(i&j))a6[12+C[0][i]+C[y][j]]+=24;
    update(2,a2,D[0][y],y,0,0); update(6,a6,D[0][y],y,0,0);
    vector<Term> l;
    auto terms=pair_terms(0,y);
    for(auto [s,c,m]:terms)if(pop(s)<=6)l.push_back({255^s,c,m});
    L.push_back(l);
    for(int z=0;z<N;z++){
        H a3{},a5{};
        for(auto [s,c,m]:terms)if(s!=255)a3[c+C[z][255^s]]+=m;
        int t[3]={0,y,z};
        for(int u=0;u<3;u++)for(int v=0;v<3;v++)if(u!=v){
          for(int i=1;i<256;i++)if(pop(i)==3)
            for(int j:sub[255^i])if(pop(j)==2)a5[9+C[t[u]][i]+C[t[v]][j]]+=6;
        }
        // a5 for one triple of cells: each ordered (3,2) pair occurs in 3 triples;
        // each (2,2,2) choice is counted here with multiplicity 3*2!.
        static const auto edges=[](){vector<int> e;for(int i=1;i<256;i++)if(pop(i)==2)e.push_back(i);return e;}();
        for(int i:edges)for(int j:edges)if(!(i&j))for(int k:edges)if(!(k&(i|j)))
            a5[6+C[0][i]+C[y][j]+C[z][k]]+=6;
        int d=D[0][y]+D[0][z]+D[y][z];
        update(3,a3,d,y,z,0);update(5,a5,d,y,z,0);
    }
 }
 for(int z=0;z<N;z++)for(int w=z;w<N;w++){
    int cnt[256][9]={};
    for(int s=1;s<256;s++)if(pop(s)<=6)
       for(int a:sub[s])cnt[s][C[z][a]+C[w][s^a]]++;
    int i=0;
    for(int y:reps){
        H a{};
        for(auto [s,c,m]:L[i])for(int j=0;j<=8;j++)a[c+j]+=m*cnt[s][j];
        update(4,a,D[0][y]+D[0][z]+D[0][w]+D[y][z]+D[y][w]+D[z][w],y,z,w);
        i++;
    }
 }
 assert(argc==2);
 ofstream file(argv[1]); assert(file);
 file<<"m,d23,d34,d24";for(int t=0;t<=20;t++)file<<","<<t;file<<"\n";
 for(auto [key,val]:hist){
    file<<key[0]<<","<<key[1]<<","<<key[2]<<","<<key[3];
    for(int v:val)file<<","<<v;
    file<<"\n";
 }
 cout<<"m,t,b_num,b_den,loss,d,y,z,w\n";
 for(int m=2;m<=6;m++){
    cerr<<m<<" tests "<<trials[m]<<"\n";
    for(int t=0;t<20;t++){
       auto a=B[m][t];int g=gcd(a.loss,a.dist);
       cout<<m<<','<<t<<','<<a.loss/g<<','<<a.dist/g<<','<<a.loss<<','<<a.dist;
       for(int v:a.ex)cout<<','<<v;
       cout<<"\n";
    }
 }
}
