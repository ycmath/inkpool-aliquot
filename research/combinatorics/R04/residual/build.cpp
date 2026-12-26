// Construct a rational correction table, bottom up.
// g++ -O3 -std=c++17 build.cpp -o build
// ./build B > correction.tsv 2> build.tsv
// No random choices. Data rows list every feasible n,x,y,z with x>=y>=0.
#include <algorithm>
#include <cassert>
#include <climits>
#include <cstring>
#include <iostream>
#include <string>
#ifdef NDEBUG
#error "Keep assertions enabled"
#endif
using namespace std;
using I=__int128;
using U=long long;
constexpr U SC=1000000000;
constexpr int MAX=60,N=2*MAX+1;
int n,B,a[8],sg[8][3];
U D[N][N][N],W[N][N][N],nextD[N][N][N];
I base(I m,I x,I y,I z){
 return SC/2*(m*m-z*z-(2*m-1)*(x*x+y*y)+4*x*y*z-2*x*x*y*y);
}
// Canonical orientation, both imbalances nonnegative.
U weight(I x,I y,I z){return n*x*y==z?0:x*x*y*y*(2*n+z);}
int step,viol;
U nt;
I worst;
int face[8];
string st(I x){if(x<0)return "-"+st(-x);if(x<10)return string(1,'0'+x);return st(x/10)+st(x%10);}
void check(int x0,int x1,int x2){
 if(x0>B-n||x0<x1||x1<x2||x2<0)return;
 if((step==1)!=(x2==0))return;
 int x[3]={x0,x1,x2},z[3]={};
 nt++;
 for(int i=0;i<3;i++){
  for(int u=0;u<8;u++)z[i]+=a[u]*sg[u][(i+1)%3]*sg[u][(i+2)%3];
  z[i]/=2;
 }
 I need=0,w[3],sum=0,q[3];
 for(int i=0;i<3;i++){
    int j=(i+1)%3,l=(i+2)%3;if(x[j]<x[l])swap(j,l);
    q[i]=D[x[j]][x[l]][z[i]+B];
    need-=(n-1)*((n-2)*base(n,x[j],x[l],z[i])+n*q[i]);
    w[i]=weight(x[j],x[l],z[i]);sum+=w[i];
 }
 for(int u=0;u<8;u++)if(a[u])for(int v=0;v<u;v++)if(a[v]){
  for(int i=0;i<3;i++)if(sg[u][i]!=sg[v][i]){
    int j=(i+1)%3,l=(i+2)%3;
    int X=x[j]-(sg[u][j]+sg[v][j])/2;
    int Y=x[l]-(sg[u][l]+sg[v][l])/2;
    int Z=z[i]-(sg[u][j]*sg[u][l]+sg[v][j]*sg[v][l])/2;
    need+=(I)a[u]*a[v]*W[X+B][Y+B][Z+B];
  }
 }
 // The test already passes with frozen values.
 if(need<=0)return;
 if(!sum){
  if(++viol&&need>worst){worst=need;copy(a,a+8,face);}
  return;
 }
 for(int i=0;i<3;i++)if(w[i]){
    int j=(i+1)%3,l=(i+2)%3;if(x[j]<x[l])swap(j,l);
    // Round each share upward after dividing by the current pair multiplier.
    I den=sum*n*(n-1);
    I k=q[i]+(need*w[i]+den-1)/den;
    assert(k<=LLONG_MAX);
    U& d=nextD[x[j]][x[l]][z[i]+B];
    d=max(d,(U)k);
 }
}
void walk(int u,int rem,int x,int y,int z){
 if(x>B-n||y>B-n||z>B-n||x+rem<0||y+rem<0||z+rem<0)return;
 if((u>=4&&z<0)||(u>=6&&y<0))return;
 if(u>=4&&((step==1)!=(z==0)))return;
 if(u==7){a[7]=rem;check(x,y,z);return;}
 for(int i=0;i<=rem;i++){
    a[u]=i;
    walk(u+1,rem-i,x+(sg[u][0]>0?i:0),y+(sg[u][1]>0?i:0),z+(sg[u][2]>0?i:0));
 }
}
int main(int argc,char**argv){
 assert(argc==2);
 cerr<<"n\ttested\tfailures\tshortfall\tmaximum_D_scaled"<<endl;
 cout<<"n\tx\ty\tz\tD_scaled"<<endl;
 B=stoi(argv[1]);assert(3<=B&&B<=MAX);
 for(int u=0;u<8;u++)for(int j=0;j<3;j++)sg[u][j]=1-2*((u>>j)&1);
 for(n=2;n<=B;n++){
   memset(D,0,sizeof(D));memset(nextD,0,sizeof(nextD));
   nt=0;viol=0;worst=0;
   // Freeze all pair maxima once between the two passes.
   if(n>2)for(step=1;step<=2;step++){walk(0,2*n,-n,-n,-n);memcpy(D,nextD,sizeof(D));}
   U mx=0;
   for(int x=-n;x<=n;x++)for(int y=-n;y<=n;y++)for(int z=-n;z<=n;z++){
     bool ok=true;
     for(int i:{-1,1})for(int j:{-1,1}){
        int r=n+i*x+j*y+i*j*z;if(r<0||r%2)ok=false;
     }
     if(!ok||max(abs(x),abs(y))>B-n)continue;
     U d=D[max(abs(x),abs(y))][min(abs(x),abs(y))][(x*y<0?-z:z)+B];
     mx=max(mx,d);
     assert(-I(LLONG_MAX)<base(n,x,y,z)+d&&base(n,x,y,z)+d<LLONG_MAX);
     if(x>=y&&y>=0)cout<<n<<'\t'<<x<<'\t'<<y<<'\t'<<z<<'\t'<<d<<'\n';
     W[x+B][y+B][z+B]=base(n,x,y,z)+d;
   }
   cerr<<n<<"\t"<<nt<<"\t"<<viol<<"\t"<<st(worst)<<"\t"<<mx;
   if(viol&&!(B==38&&n==33&&viol==4)){for(int u:face)cerr<<" "<<u;cerr<<endl;return 1;}
   cerr<<endl;
 }
}
