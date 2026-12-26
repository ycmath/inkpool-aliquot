// Common cores and eight exceptional colors. Verify b=2,3,4 separately.
// Build g++ -O3 -std=c++17 -DPOSITIVES=4 check_core.cpp -o check
#include <array>
#include <vector>
#include <iostream>
#include <cassert>
#include <algorithm>
#include <numeric>
#include <cstdlib>
using namespace std;
#ifdef NDEBUG
#error assertions required
#endif
#ifndef POSITIVES
#define POSITIVES 4
#endif
using L=__int128_t;
constexpr int B=POSITIVES,N=8,J=N-B,Q=1<<N,E=5+J,H=(1<<B)-1;
using Map=array<unsigned char,Q>;
int pop(int x){return __builtin_popcount(x);}
L fall(int x,int r){assert(r>=0);L a=1;while(r-->0)a*=x--;return a;}
L choose(int x,int k){return k<0||k>x?0:fall(x,k)/fall(k,k);}
vector<Map> move0;
vector<int> rows, masks[N+1];
int row[N];
void init(){
 for(int x=0;x<Q;x++){
    masks[pop(x)].push_back(x);
    if(pop(x)==B)rows.push_back(x);
 }
 array<int,N>a{};iota(a.begin(),a.end(),0);
 do{
   Map g{};
   for(auto x:rows)for(int j=0;j<N;j++)if(x>>j&1)g[x]|=1<<a[j];
   if(B==4&&g[H]==240)for(auto x:rows)g[x]^=Q-1;
   if(g[H]!=H)continue;
   
   move0.push_back(g);
 }while(next_permutation(a.begin(),a.end()));
 assert((L)move0.size()==fall(B,B)*fall(J,J)*(B==4?2:1));
}
// Lex minimal under stabilizer of first, distinguished row.
// A prefix of a lex minimal sorted tuple is again minimal.
bool canon(int t){
 int x=row[1];
 for(auto &g:move0){
    int u=g[x];if(u<x)return false;
    int a[N];a[1]=u;
    for(int i=2;i<t;i++){
       int h=g[row[i]];if(h<x)return false;
       int j=i;
       while(j>1&&h<a[j-1])a[j]=a[j-1],j--;
       a[j]=h;
    }
    for(int i=1;i<t;i++)if(a[i]!=row[i]){
         if(a[i]<row[i])return false;
         break;
    }
 }
 return true;
}
using Vec=array<L,E+1>;
Vec vec[N+1][N+1][N+1],base[N+1][5];
void newton(Vec &v){
 for(int k=1;k<=E;k++)for(int j=E;j>=k;j--)v[j]-=v[j-1];
}
void basis(){
 for(int t=4;t<=N;t++){
    for(int d=0;d<=E;d++){
       auto Z=2*fall(d+J,J);
       for(int r=0;r<=t;r++){
          int m=d+r;L sgn=(t-r)%2?-Z:Z;
          L f=fall(m,B);
          base[t][0][d]-=sgn*choose(t,r)*(d+1)*f*fall(m,J);
          if(r>=2){
             L A=sgn*choose(t-2,r-2)*2*fall(m-1,B-1)*fall(m-2,J-2);
             base[t][1][d]+=A*m;base[t][2][d]-=A;
          }
          if(r>=3){
             L C=sgn*choose(t-3,r-3)*fall(m-2,B-2)*fall(m-3,J-3);
             base[t][3][d]-=C*m/2;base[t][4][d]+=C;
          }
       }
       for(int p=0;p<=t;p++)for(int q=0;q<=t&&p+q<=N;q++)if(p+q>=t){
          L v=Z*(d+1);
          for(int j:{p-B,q-J})if(j<=0)v*=fall(d,-j);else{
             L u=fall(d+j,j);assert(v%u==0);v/=u;
          }
          vec[t][p][q][d]=v;
       }
    }
    for(auto &b:base[t])newton(b);
    for(auto &u:vec[t])for(auto &v:u)newton(v);
 }
}
using DP=array<array<L,N+1>,Q>;
DP table[N+1];
void update(int t){
 const int a=row[t-1];
 auto& src=table[t-1];auto& dest=table[t];dest={};
 for(int k=t-1;k<=min(N-1,2*t-2);k++)for(int x:masks[k]){
    int plus=a&~x,minus=(Q-1)&~a&~x;
    for(int p=max(0,k-t+1);p<=min(k,t-1);p++)if(L val=src[x][p]){
       for(int y=plus;y;y&=y-1){
          int m=x|(y&-y);
          dest[m][p+1]+=val;
          for(int z=minus;z;z&=z-1)dest[m|(z&-z)][p+1]+=val;
       }
       for(int y=minus;y;y&=y-1)dest[x|(y&-y)][p]+=val;
    }
 }
}
struct Stats{
 L total=0,zero=0,unknown=0;
 Vec pos{},neg{},maxval{},minval{};
 Stats(){minval.fill(9000000000000000000LL);}
}stats[N+1];
void test(int t){
 auto &A=stats[t];A.total++;
 L features[]={1,0,0,0,0};
 int distinct=1;for(int i=1;i<t;i++)distinct+=row[i]!=row[i-1];
 bool expected=distinct==1|| (distinct==2&&(row[0]==row[t-2]||row[1]==row[t-1]||pop(row[0]^row[t-1])==2));
 for(int i=0;i<t;i++)for(int j=0;j<i;j++){
    L u=pop(row[i]^row[j]);
    features[1]+=u/2;features[2]+=u*u/4;
    for(int k=0;k<j;k++){
       L v=pop(row[i]^row[k]),w=pop(row[j]^row[k]),z=B-pop(row[i]^row[j]^row[k]);
       features[3]+=2*(u*v+u*w+v*w)-u*u-v*v-w*w;
       features[4]+=u*v*w+z*z;
    }
 }
 Vec R{};
 for(int d=0;d<=E;d++)for(int i=0;i<5;i++)R[d]+=base[t][i][d]*features[i];
 for(int k=t;k<=min(N,2*t);k++)for(int p=k-t;p<=t;p++){
    L count=0;
    for(int x:masks[k])count+=table[t][x][p];
    for(int d=0;d<=E;d++)R[d]+=vec[t][p][k-p][d]*count;
 }
 bool zero=true;
 for(int d=0;d<=E;d++){
    L x=R[d];A.maxval[d]=max(A.maxval[d],x);A.minval[d]=min(A.minval[d],x);
    if(x>0)zero=false,A.pos[d]++;
    if(x<0&&A.neg[d]++==0){
       cerr<<"negative t="<<t<<" d="<<d<<" x="<<(long long)x<<" rows:";
       for(int i=0;i<t;i++)cerr<<" "<<row[i];cerr<<"\n";
    }
 }
 if(zero)A.zero++;
 // Test the first admissible coefficient at b=2,3. At b=4 and small m
 // use the first admissible index giving t+d at least six.
 int start=max(0,(B==4?6:J)-t);
 if(!zero && R[start]<=0 && A.unknown++==0)cerr<<"small invalid t="<<t<<endl;
 if(zero!=expected&&A.unknown++==0){cerr<<"unexpected zero "<<zero<<" t="<<t<<" rows:";for(int i=0;i<t;i++)cerr<<" "<<row[i];cerr<<"\n";}
}
int lim;
void go(int t){
 if(t>=4)test(t);
 if(t==lim)return;
 for(auto u:rows)if(u>=row[t-1]){
    row[t]=u;
    if(!canon(t+1))continue;
    update(t+1);go(t+1);
 }
}
int main(int argc,char**argv){
 static_assert(B>=2&&B<=4);init();basis();lim=argc==2?atoi(argv[1]):8;
 assert(lim>=4&&lim<=8);
 table[0][0][0]=1;row[0]=H;update(1);go(1);
 cout<<"size,anchored_orbits,zero,unexpected,index,positive,negative,min,max\n";
 for(int t=4;t<=lim;t++)for(int d=0;d<=E;d++){
    const auto &s=stats[t];assert(s.minval[d]>=0&&s.maxval[d]<(L(1)<<62)&&!s.unknown);cout<<t<<","<<(long long)s.total<<","<<(long long)s.zero<<","<<(long long)s.unknown<<","<<d<<","<<(long long)s.pos[d]<<","<<(long long)s.neg[d]<<","<<(long long)s.minval[d]<<","<<(long long)s.maxval[d]<<"\n";
 }
}
