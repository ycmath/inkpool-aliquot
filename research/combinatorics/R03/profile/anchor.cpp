// Exact finite certificate for minimum slack at profiles 1111 and 211.
// g++ -std=c++17 -O3 anchor.cpp -o anchor && ./anchor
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
vector<Perm> grp;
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
    grp.push_back(q);
  }
 }while(next_permutation(P.begin(),P.end()));
 assert(grp.size()==384);
}
int equal_pairs(V v){
 int k=0;
 for(int j:{3,5,6,9,10,12})k+=abs(v.a[j])==v.a[0];
 return k;
}
I target(I m,int k){
 if(k==0)return 12*(m-3)*(2*m*m-5*m-2);
 assert(k==1);return 12*(m-3)*(m-2)*(m-1);
}
I loss(const V& v, int k, const Slots& dp){
 I m=v.a[0], S=0;
 for(int j:{3,5,6,9,10,12})S+=(m*m-v.a[j]*v.a[j])/2;
 I h=m*(m-1)*(m-2)*(m-3);
 I slack=dp[255]-h*h+(m-1)*(m-2)*(m-2)*(m-3)*S;
 return slack-target(m,k);
}
V sumwords(Word t){V v;for(int i:t)v=v+G[i];return v;}
struct Stats {I nt=0,neg=0,zero=0,min=LLONG_MAX;Word w;};
Stats A[2][5][4];
Word tmp;
I singles[48],pairs[48][48],base;
void check(int k,int size,int u,V v, const Slots& dp){
 I val=loss(v,k,dp);
 I d=val;
 if(u==0)base=val;
 if(u==1){singles[tmp[size]]=val;d-=base;}
 if(u==2){
   int a=tmp[size],b=tmp[size+1];
   pairs[a][b]=val;d+=base-singles[a]-singles[b];
 }
 if(u==3){
   int a=tmp[size],b=tmp[size+1],c=tmp[size+2];
   d+=singles[a]+singles[b]+singles[c]-pairs[a][b]-pairs[a][c]-pairs[b][c]-base;
 }
 auto& h=A[k][size][u];
 h.nt++;h.zero+=d==0;h.neg+=d<0;
 if(d<h.min){h.min=d;h.w=tmp;}
 assert(d>=0);
 if(d==0){
   Word want=k?Word{0,0,8}:Word{0,32};
   assert((int)want.size()==size);
   want.resize(size+u,0);
   assert(tmp==want);
 }
}
// Evaluate lower orders first to allow re-use by the next differences.
void test(Word w,V v,int k){
 int size=w.size();
 Slots dp=start();
 for(int i:w)dp=add(dp,i);
 tmp=w;
 check(k,size,0,v,dp);
 for(int a=0;a<48;a++){
   tmp.push_back(a);
   check(k,size,1,v+G[a],add(dp,a));
   tmp.pop_back();
 }
 for(int order=2;order<=3;order++)for(int a=0;a<48;a++){
    auto da=add(dp,a);
    for(int b=a;b<48;b++){
       auto db=add(da,b);
       tmp.push_back(a);tmp.push_back(b);
       if(order==2)check(k,size,2,v+G[a]+G[b],db);
       else for(int c=b;c<48;c++){
         tmp.push_back(c);
         check(k,size,3,v+G[a]+G[b]+G[c],add(db,c));
         tmp.pop_back();
       }
       tmp.pop_back();tmp.pop_back();
    }
 }
 if(k==0?w==Word{0,32}:w==Word{0,0,8}){
   // The witness has zero residual at all t = 0..5, enough by degree.
   for(int t=0;t<=5;t++){assert(loss(v,k,dp)==0);dp=add(dp,0);v=v+G[0];}
 }
}
void go(Word& w,int j){
 if(!w.empty()){
   Word t=w;
   for(auto& g:grp){
     for(unsigned i=0;i<w.size();i++)t[i]=g[w[i]];
     sort(t.begin(),t.end());
     if(t<w)return;
   }
 }
 V v=sumwords(w);
 int k=equal_pairs(v);
 if(k<=1&&v.a[0]>=4){
   bool minimal=true;
   for(unsigned i=0;i<w.size();i++){
      Word t=w;t.erase(t.begin()+i);
      V u=sumwords(t);
      if(u.a[0]>=4&&equal_pairs(u)==k)minimal=false;
   }
   if(minimal)test(w,v,k);
 }
 if(w.size()>=4)return;
 for(int i=j;i<48;i++){w.push_back(i);go(w,i);w.pop_back();}
}
int main(){
 #ifdef NDEBUG
 #error Assertions required
 #endif
 prepare();
 Word w;go(w,0);
 cout<<"profile,anchor_size,extra_degree,tests,negative,zero,minimum,witness"<<endl;
 for(int k:{0,1})for(int s=1;s<=4;s++)for(int u=0;u<=3;u++){
   Stats& a=A[k][s][u];
   if(!a.nt)continue;
   cout<<(k?"211":"1111")<<','<<s<<','<<u<<','<<a.nt<<','<<a.neg<<','<<a.zero<<','<<a.min<<',';
   for(int i:a.w)cout<<i<<' ';
   cout<<endl;
 }
}
