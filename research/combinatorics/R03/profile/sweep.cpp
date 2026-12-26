// All balanced four-cut colors by sorted third moments and free antipodal counts.
// Compile with g++ -std=c++17 -O3 sweep.cpp -o sweep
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
I slack4(const V&v){
 const I* p=v.a;
 I m=p[0], P=0,R=0,T=0,X=0;
 for(int i:{1,2,4,8}){
   R+=p[15^i]*p[15^i];
   I prod=1;
   for(int j:{1,2,4,8})if(i!=j){
       prod*=p[15^i^j];
       if(j>i){
          P+=p[i^j]*p[i^j];
          X+=p[i^j]*p[15^i]*p[15^j];
       }
   }
   T+=prod;
 }
 I A=p[3]*p[12],B=p[5]*p[10],C=p[9]*p[6],Z=p[15];
 return m*m*(8*m*m*m-33*m*m+12*m+18)+P*(-4*m*m*m+19*m*m-12*m-6)+4*T*(m*m-6*m+6)+R*(-4*m*m+24*m-18)+A*A+B*B+C*C+4*(A*B+A*C+B*C)-12*Z*(A+B+C)+18*Z*Z-8*X;
}
int sg(int i){return __builtin_parity(i)?-1:1;}
V fourier(Counts f){
 V v;
 for(int i=0;i<16;i++)for(int j=0;j<16;j++)v.a[j]+=f[i]*sg(i&j);
 for(I& x:v.a){assert(x%2==0);x/=2;}
 for(int j:{1,2,4,8})assert(v.a[j]==0);
 return v;
}
// Independent slot count. Each color is put in zero or one of eight signed slots.
I directF(Counts f){
 I dp[256]={1};
 for(int i=0;i<16;i++)for(int j=0;j<f[i];j++)for(int t=255;t>=0;t--)if(dp[t])
   for(int k=0;k<4;k++){
     int b=1<<(2*k+((i>>k)&1));
     if(!(t&b))dp[t|b]+=dp[t];
   }
 return dp[255];
}
const int NMAX=40;
struct Info{
 I tested=0,zero=0,least=LLONG_MAX,nleast=0;
 Counts wit{};
};
Info table[NMAX+1][6];
V antipode[8][NMAX+1];
Counts f{};
int N;
void test(const V&v){
 const I*p=v.a;
 int m=p[0];if(m<4)return;
 I d=slack4(v);assert(d%4==0);d/=4;
 int eq=0;I S=0;int mx=0;
 for(int j:{3,5,6,9,10,12}){
    int r=abs(p[j]);assert(r<=m);
    if(r==m)++eq;else mx=max(mx,r);
    S+=(m*m-r*r)/2;
 }
 assert(d>=0);
 // Equality prediction: one type, 3+1, or 2+2 with a single exchange.
 bool expect=(eq==6||eq==3||(eq==2&&mx==m-2));
 if((d==0)!=expect){
   cerr<<"EXCEPTION "<<m<<" eq "<<eq<<" gap "<<d<<" f";
   for(int i:f)cerr<<" "<<i;
   cerr<<endl;abort();
 }
 if(m<=5){
   assert(m==fourier(f).a[0]);
   I base=I(m)*(m-1)*(m-2)*(m-3);
   assert(d==directF(f)-base*base+(m-1)*(m-2)*(m-2)*(m-3)*S);
 }
 // Count by profile. eq=2 with maximum pair correlation m-2 is separate.
 int tag=eq==6?5:eq==3?4:eq==2&&mx==m-2?3:eq;
 auto &w=table[m][tag];
 w.tested++;
 if(!d){w.zero++;return;}
 if(d<w.least){w.least=d;w.nleast=0;w.wit=f;}
 if(d==w.least)w.nleast++;
}
void scan(V v,int i){
 if(i==8){test(v);return;}
 int h=N-v.a[0];
 for(int j=0;j<=h;j++){
  f[i]+=j;f[15^i]+=j;
  scan(v+antipode[i][j],i+1);
  f[i]-=j;f[15^i]-=j;
 }
}
int main(int argc,char**argv){
 #ifdef NDEBUG
 #error Assertions are required
 #endif
 assert(argc==2);N=stoi(argv[1]);assert(N>=4&&N<=NMAX);
 for(int i=0;i<8;i++)for(int t=0;t<=N;t++){
    Counts c{};c[i]=c[15^i]=t;
    antipode[i][t]=fourier(c);
 }
 for(int d=0;d<=N/2;d++)for(int c=0;c<=d;c++)for(int b=0;b<=c;b++)for(int a=0;a<=b;a++){
   if((a+b+c+d)%2)continue;
   f.fill(0);
   for(int i=0;i<8;i++){
     int excess=sg(i)*(d+c*sg(i&1)+b*sg(i&2)+a*sg(i&4))/2;
     f[excess>=0?i:15^i]=abs(excess);
   }
   V v=fourier(f);
   assert(v.a[7]==2*d&&v.a[14]==2*c&&v.a[13]==2*b&&v.a[11]==2*a);
   if(v.a[0]<=N)scan(v,0);
 }
 cout<<"m,profile,tests,equality,min_positive,attainers,counts_0_to_15"<<endl;
 string names[]={"1111","211","22-far","22-one","31","4"};
 for(int m=4;m<=N;m++)for(int k=0;k<6;k++){
   auto &w=table[m][k];
   cout<<m<<','<<names[k]<<','<<w.tested<<','<<w.zero<<',';
   if(w.nleast)cout<<w.least;
   cout<<','<<w.nleast<<',';
   if(w.nleast)for(int i=0;i<16;i++)cout<<(i?" ":"")<<w.wit[i];
   cout<<endl;
 }
}
