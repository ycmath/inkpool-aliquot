/*
  Exact verification of the induction inequalities on three unrestricted cuts.
  g++ -std=c++17 -O3 verify_potential.cpp -o verify_potential
  ./verify_potential > potential.tsv
  Uses signed 128-bit integer arithmetic. No randomness, files or libraries.
*/
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
using namespace std;
using I=__int128_t;
#ifdef TEST_LIMIT
constexpr int bound=22;
#else
constexpr int bound=21;
#endif

int n;
int sig[8][3], a[8];
I scale(I m){return 300*m*m*m*m*m;}
I extra(I m,I x,I y,I z){
    if(m==2)return 0;
    I f=x*x*y*y,p=x*y*z,t=x*x+y*y;
    return (m>=14?(m-13)*m*m*m*m*(-7*(t-2)*p):0)+3*m*m*m*(191*m-273)*(m*f-p)
        -(m-3)*(753*m*m*(t-2)*p+50*(3*m-10)*(m*t-2*p)*f);
}
I exact(I m,I x,I y,I z){
    return scale(m)/2*(m*m-z*z-(2*m-1)*(x*x+y*y)+4*x*y*z-2*x*x*y*y);
}
I weight(I m,I x,I y,I z){return exact(m,x,y,z)+extra(m,x,y,z);}
I W[bound+1][2*bound+1][2*bound+1][2*bound+1];
long long triples,pairs,eq,failed;
void check(int x0,int x1,int x2){
    int x[3]={x0,x1,x2},z[3]={};
    if(x0>bound-n || x0<x1||x1<x2||x2<0)return;
    ++triples;
    for(int k=0;k<3;k++)for(int u=0;u<8;u++)
       z[k]+=a[u]*sig[u][(k+1)%3]*sig[u][(k+2)%3];
    for(int &l:z)l/=2;
    I lhs=0,rhs=0;
    for(int k=0;k<3;k++){
        int i=(k+1)%3,j=(k+2)%3;
        lhs+=(n-1)*(n-2)*exact(n,x[i],x[j],z[k])+n*(n-1)*extra(n,x[i],x[j],z[k]);
    }
    for(int u=0;u<8;u++)if(a[u])for(int v=0;v<u;v++)if(a[v]){
       for(int k=0;k<3;k++)if(sig[u][k]!=sig[v][k]){
          int i=(k+1)%3,j=(k+2)%3;
          int xx=x[i]-(sig[u][i]+sig[v][i])/2;
          int yy=x[j]-(sig[u][j]+sig[v][j])/2;
          int zz=z[k]-(sig[u][i]*sig[u][j]+sig[v][i]*sig[v][j])/2;
          rhs+=a[u]*a[v]*W[n-1][bound+xx][bound+yy][bound+zz];
       }
    }
    I slack=lhs*scale(n-1)-rhs*scale(n);
    if(slack<0){
        if(failed++<3){
            cerr<<"failure n="<<n<<" x="<<x0<<","<<x1<<","<<x2<<" counts";
            for(int v:a)cerr<<" "<<v;
            cerr<<"\n";
        }
    }
    eq+=slack==0;
}
void walk(int u,int rem,int x,int y,int z){
    if(x>bound-n||y>bound-n||z>bound-n||x+rem<0||y+rem<0||z+rem<0)return;
    if((u>=4&&z<0)||(u>=6&&y<0))return;

    if(u==7){
        a[7]=rem;
        check(x,y,z);
        return;
    }
    for(int i=0;i<=rem;i++){
        a[u]=i;
        walk(u+1,rem-i,x+(sig[u][0]>0?i:0),y+(sig[u][1]>0?i:0),z+(sig[u][2]>0?i:0));
    }
}
int main(){
    for(int u=0;u<8;u++)for(int k=0;k<3;k++)sig[u][k]=1-2*(u>>k&1);
    cout<<"n\tpair_profiles\ttriple_profiles\ttight_triples\tfailed_triples\n";
    for(n=2;n<=bound;n++){
       pairs=triples=eq=failed=0;
       for(int x=-n;x<=n;x++)for(int y=-n;y<=n;y++)for(int z=-n;z<=n;z++){
           bool ok=true;
           for(int i:{-1,1})for(int j:{-1,1}){
               int r=n+i*x+j*y+i*j*z;
               if(r<0 || r%2)ok=false;
           }
           if(!ok || max(abs(x),abs(y))>bound-n)continue;
           ++pairs;
           if(extra(n,x,y,z)<0){cerr<<"negative extra "<<n<<" "<<x<<" "<<y<<" "<<z<<"\n";return 2;}
           W[n][bound+x][bound+y][bound+z]=weight(n,x,y,z);
       }
       if(n>2)walk(0,2*n,-n,-n,-n);
       cout<<n<<'\t'<<pairs<<'\t'<<triples<<'\t'<<eq<<'\t'<<failed<<endl;
       if(failed)return 1;
    }
}
