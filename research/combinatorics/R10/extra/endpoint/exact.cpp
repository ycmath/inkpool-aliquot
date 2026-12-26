// g++ -std=c++17 -O3 -march=native exact.cpp -o exact
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using ll=long long;
using Wide=__int128;
using Row=array<int,10>;
inline int pc(int x){return __builtin_popcount(unsigned(x));}
int choose(int n,int k){int v=1;for(int i=1;i<=k;i++)v=v*(n-i+1)/i;return v;}

// Lower bound by avoidance and one defect per side. Only called when R<=m+1.
pair<ll,ll> bound(int m, int R, Row r, Row a) {
    ll D=6*m*(m-1)*(m-2)*(m-3);
    int B=R*R+R;
    Row t={};
    for(int i=0;i<m;i++){
        B-=r[i]*r[i];
        for(int j=0;j<m;j++)t[j]+=(a[i]>>j)&1;
    }
    for(int d:t)B-=d*d;
    ll h=(m-R)*(D/m)+B*(3*(m-2)-R+2)*(m-3),g=0;
    for(int d:t)if(d){
        int n=R-d;
        g+=d*max(0,6*(m-1-n)*(m-2)*(m-3)+max(0,B-2*d*n)*(3*(m-3)-n+2));
    }
    return {max(0LL,h),g};
}

// Inclusion-exclusion over the colors that may be used, with repetitions allowed.
ll permanent(int m,Row mask) {
    int ref=(1<<m)-1;
    for(int i=0;i<m;i++)mask[i]^=ref;
    Wide ans=0;
    for(int subset=1;subset<(1<<(2*m));subset++){
        int n=pc(subset);
        Wide prod=1;
        for(int i=0;i<m;i++){
            int plus=pc(subset&mask[i]);
            prod*=plus*(n-plus);
            if(!prod)break;
        }
        ans+=(n%2 ? -prod : prod);
    }
    if(ans<0 || ans>Wide(2432902008176640000LL))throw runtime_error("Invalid permanent");
    return ll(ans);
}
#ifdef AUDIT
#include "audit.hpp"
#endif
int main(){
  for(int m=10;m>=4;--m){
    int N=m*m*(m-1),b=3*(m-2),qmax=0;
    int linear=ll(N)*((1<<(2*m))-choose(2*m,m))*3*(m-1)/((2*m-3)*(1<<(2*m)));
    if(m>=7){
      while(1LL*(qmax+1)*(b*N-4*(qmax+1))*(1LL<<(2*m))<=1LL*((1<<(2*m))-choose(2*m,m))*b*N*N)++qmax;
      qmax=min(qmax,linear);
    }else qmax=linear;
    ifstream fin("groups"+to_string(m)+".dat");
    fin.exceptions(ios::failbit|ios::badbit);
    ll all=0,s1=0,s2=0,s3=0,s4=0,s5=0,fails=0;
    Row r;
    ll fact=1;
    for(int i=1;i<=m;i++)fact*=i;
    while(true){
      fin>>r[0];
      if(r[0]==-1)break;
      for(int i=1;i<m;i++)fin>>r[i];
      int R=accumulate(r.begin(),r.begin()+m,0);
      int u=count_if(r.begin(),r.begin()+m,[](int k){return k>0;});
      int na,nb;
      fin>>na>>nb;
      vector<Row>A(na,Row{}),B(nb,Row{});
      for(auto& x:A)for(int i=0;i<u;i++)fin>>x[i];
      for(auto& x:B)for(int i=0;i<u;i++)fin>>x[i];
      all+=(ll)na*nb;
      for(auto& a:A)for(auto& bb:B){
        Row mask={};for(int i=0;i<u;i++)mask[i]=a[i]+(bb[i]<<m);
        int q=0,C[10][10]={};
        Row sumd={};int maxeq=0,neq=0;
        for(int i=0;i<m;i++){
           int same=1;
           for(int j=0;j<i;j++){
              int d=pc(mask[i]^mask[j])/2;
              C[i][j]=m-2*d;
              q+=2*d*(m-d);
              d=min(d,m-d);
              sumd[i]+=d;sumd[j]+=d;
              same+=(d==0);
              neq+=(d>1);
           }
           maxeq=max(maxeq,same);
        }
        if(q>qmax)continue;
        s1++;
        if(*min_element(sumd.begin(),sumd.begin()+m)<R)continue;
        s2++;
        if(maxeq>=m-1)continue;
        if(!neq){
           int first=-1,i;
           for(i=1;i<m;i++)if(abs(C[i][0])<m){
              if(first<0)first=i;
              else if(abs(C[i][first])<m)break;
           }
           if(i==m)continue;
        }
        s3++;
        int T=0;
        for(int i=0;i<m;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
           int x=C[i][j],y=C[i][k],z=C[j][k],h=mask[i]^mask[j]^mask[k];
           int v=pc(h>>m)-pc(h&((1<<m)-1));
           T+=(m*m*m-m*(x*x+y*y+z*z)+2*x*y*z)/2-v*v;
        }
        int D=N*(m-1)*(m-2);
        int req=D+T-q*(m-1)*(m-2);
        if(1LL*choose(2*m,m)*D>1LL*req*(1<<(2*m)))continue;
        s4++;
        if(R<=m+1 && m>=7){
           auto [h,g]=bound(m,R,r,a);
           auto [v,y]=bound(m,R,r,bb);
           ll divisor=6*m*(m-1)*(m-2)*(m-3);
           if((h*v+g*y)*D > req*divisor*divisor)continue;
        }
        s5++;
        ll F=permanent(m,mask);
        #ifdef AUDIT
        crosscheck(m,mask,F,T,q);
        #endif
        if(Wide(F)*D<=Wide(req)*fact*fact){
            cout<<"unexpected failure "<<m<<" F="<<F<<" threshold numerator="<<req<<" masks";
            for(int i=0;i<m;i++)cout<<" "<<mask[i];
            cout<<endl;
            ++fails;
        }
      }
    }
    ll expected;
    fin>>expected;
    if(expected!=all)throw runtime_error("Pair count mismatch");
    cout<<"m "<<m<<" qstar "<<qmax<<" all "<<all<<" Q "<<s1<<" reference "<<s2<<" nonexceptional "<<s3<<" afterVDW "<<s4<<" permanent "<<s5<<" failures "<<fails<<endl;
    if(fails)return 1;
  }
}
