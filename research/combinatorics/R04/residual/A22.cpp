#include <array>
#include <algorithm>
#include <map>
#include <set>
#include <vector>
#include <cassert>
#include <iostream>
#include <string>
using namespace std;
using I=__int128;
using Trip=array<int,8>;
using Quart=array<int,16>;
I S(I m){return 300*m*m*m*m*m;}
I D(I m,I x,I y,I z){
    if(m==2)return 0;
    I f=x*x*y*y,p=x*y*z,t=x*x+y*y;
    return (m>=14?(m-13)*m*m*m*m*(-7*(t-2)*p):0)+3*m*m*m*(191*m-273)*(m*f-p)
        -(m-3)*(753*m*m*(t-2)*p+50*(3*m-10)*(m*t-2*p)*f);
}
I E(I m,I x,I y,I z){
    return S(m)/2*(m*m-z*z-(2*m-1)*(x*x+y*y)+4*x*y*z-2*x*x*y*y);
}
int sign(int i,int j){return 1-2*((i>>j)&1);}
string str(I a){if(a<0)return "-"+str(-a);if(a<10)return string(1,'0'+a);return str(a/10)+str(a%10);}
I delta(int n,const Trip& t,bool omit=false){
    int x[3]={},z[3]={};
    for(int i=0;i<3;i++){
      for(int u=0;u<8;u++){
       x[i]+=t[u]*sign(u,i);
       z[i]+=t[u]*sign(u,(i+1)%3)*sign(u,(i+2)%3);
      }
      x[i]/=2;z[i]/=2;
    }
    I sum=0;
    for(int i=0;i<3;i++){
      int j=(i+1)%3,l=(i+2)%3;
      sum+=((n-1)*(n-2)*E(n,x[j],x[l],z[i])+n*(n-1)*D(n,x[j],x[l],z[i]))*S(n-1);
      for(int u=0;u<8;u++)if(t[u])for(int v=u+1;v<8;v++)if(t[v]&&sign(u,i)!=sign(v,i)){
         int a=x[j]-(sign(u,j)+sign(v,j))/2;
         int b=x[l]-(sign(u,l)+sign(v,l))/2;
         int c=z[i]-(sign(u,j)*sign(u,l)+sign(v,j)*sign(v,l))/2;
         sum-=t[u]*t[v]*(E(n-1,a,b,c)+(omit?0:D(n-1,a,b,c)))*S(n);
      }
    }
    return sum;
}
int delet(int x,int k){return (x&((1<<k)-1))|((x>>(k+1))<<k);}
int n=14,N=0,F=0;
set<Trip> failed;
I least=0,leastval=0;
void test(const Quart& q){
 int h=-n;for(int j=0;j<8;j++)h+=q[j];
 if(abs(h)>22-n)return;
 N++;
 I p=0,c=0;
 for(int i=0;i<4;i++){
   Trip t{};
   for(int u=0;u<16;u++)t[delet(u,i)]+=q[u];
   p+=delta(n,t);
   for(int u=0;u<16;u++)if(q[u]&&!((u>>i)&1))for(int v=0;v<16;v++)if(q[v]&&((v>>i)&1)){
      --t[delet(u,i)];--t[delet(v,i)];
      I d=delta(n-1,t);
      assert(d>=0);
      c+=q[u]*q[v]*d;
      ++t[delet(u,i)];++t[delet(v,i)];
   }
 }
 I x=p*3*(n-2)*(n-3)*S(n-2)+c*S(n);
 if(N==1||x<leastval)leastval=x;
 assert(x>=0);
 if(x<0){
   F++;if(x<least){
      least=x;cerr<<"new "<<str(x)<<" "<<str(p)<<" "<<str(c)<<" ";for(int i:q)cerr<<i<<",";cerr<<endl;
   }
 }
}
void gen(int j,Trip& t,Quart& q){
 if(j==8){test(q);return;}
 for(int i=0;i<=t[j];i++){q[j]=i;q[j+8]=t[j]-i;gen(j+1,t,q);}
}
// Independent quartets at the failed layer n=14 of R3 potential A.
Trip canon(const Trip& r){
 array<int,3> dst={1,2,4};Trip best=r;
 do{
   for(int b=0;b<8;b++){
      Trip image{};
      for(int i=0;i<8;i++){
         int u=b;for(int j=0;j<3;j++)if(i>>j&1)u^=dst[j];
         image[u]=r[i];
      }
      best=min(image,best);
   }
 }while(next_permutation(dst.begin(),dst.end()));
 return best;
}
int count_profiles=0,count_failed=0;
Trip row{};
void walk(int u,int rem,int a,int b,int c){
 if(a>22-n||b>22-n||c>22-n||a+rem<0||b+rem<0||c+rem<0)return;
 if((u>=4&&c<0)||(u>=6&&b<0))return;
 if(u==7){
    if(a<b||b<c||c<0)return;
    row[7]=rem;
    count_profiles++;
    I d=delta(n,row);
    if(d<0){
      count_failed++;
      assert(n==14&&delta(n,row,true)>=0);
      failed.insert(canon(row));
    }
    return;
 }
 for(int i=0;i<=rem;i++){
    row[u]=i;
    walk(u+1,rem-i,a+((u&1)?0:i),b+((u&2)?0:i),c+((u&4)?0:i));
 }
}
int main(){
 #ifdef NDEBUG
 #error Assertions required
 #endif
 cout<<"n\ttriples\tnegative\trepresentatives"<<endl;
 for(n=2;n<=22;n++){
    for(int a=-n;a<=n;a++)for(int b=-n;b<=n;b++)for(int c=-n;c<=n;c++){
      if(max(abs(a),abs(b))>22-n)continue;
      bool ok=true;
      for(int i:{-1,1})for(int j:{-1,1}){
         int z=n+i*a+j*b+i*j*c;
         if(z<0||z%2)ok=false;
      }
      if(ok)assert(D(n,a,b,c)>=0);
    }
    count_profiles=count_failed=0;
    size_t prev=failed.size();
    if(n>=3)walk(0,2*n,-n,-n,-n);
    cout<<n<<"\t"<<count_profiles<<"\t"<<count_failed<<"\t"<<failed.size()-prev<<endl;
 }
 n=14;
 assert(failed.size()==4);
 for(auto t:failed){Quart q{};gen(0,t,q);}
 assert(leastval>0&&F==0);
 cout<<"quartets\t"<<N<<"\t"<<F<<"\t"<<str(leastval)<<endl;
}
