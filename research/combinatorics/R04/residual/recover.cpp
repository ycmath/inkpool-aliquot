// Independent verification at bound 38. Recover the four failed triples via a second step.
// g++ -O3 -std=c++17 recover.cpp -o recover
// ./recover 38 < correction38.tsv > recover38.tsv
#include <iostream>
#include <array>
#include <set>
#include <cassert>
#include <algorithm>
#include <string>
#include <climits>
using namespace std;
#ifdef NDEBUG
#error "Keep assertions enabled"
#endif
using I=__int128;
using U=long long;
constexpr int MAX=60,N=2*MAX+1;
constexpr I R=1000000000;
int B,n;
I K[40][21][21][80];
U TAB[N][N][N], W[N][N][N],P[N][N][N];
int z[3],x[3];
long long tested,tight,pairs;
bool feasible(int a,int b,int c){
 if(max(abs(a),abs(b))>B-n)return false;
 for(int i:{-1,1})for(int j:{-1,1})
    if((n+i*a+j*b+i*j*c)<0||(n+i*a+j*b+i*j*c)%2)return false;
 return true;
}
I E(I a,I b,I c){
 return R*((n*n-c*c)-(2*n-1)*(a*a+b*b)+4*a*b*c-2*a*a*b*b)/2;
}
void read_table(){
 pairs=0;
 for(int a=0;a<=n;a++)for(int b=0;b<=a;b++)for(int c=-n;c<=n;c++)if(feasible(a,b,c)){
    int n_,a_,b_,c_;U val=-1;
    cin>>n_>>a_>>b_>>c_>>val;
    assert(cin&&n_==n&&a==a_&&b==b_&&c==c_);
    assert(val>=0&&val<=10000000000000000LL);
    if(b==0||n==2)assert(val==0);
    TAB[a][b][c+B]=val;K[n][a][b][c+B]=val;
    pairs++;
 }
 for(int a=-n;a<=n;a++)for(int b=-n;b<=n;b++)for(int c=-n;c<=n;c++)if(feasible(a,b,c)){
    U d=TAB[max(abs(a),abs(b))][min(abs(a),abs(b))][B+(a*b<0?-c:c)];
    I e=E(a,b,c);
    assert(d+e<LLONG_MAX&&d+e>-I(LLONG_MAX));
    W[a+B][b+B][c+B]=d+e;
    if(a>=0&&b>=0){
       I t=(n-2)*e+n*I(d);
       assert(t<LLONG_MAX&&t>-I(LLONG_MAX));
       P[a][b][c+B]=t;
    }
 }
}
int v[4][3]={{1,1,1},{1,-1,-1},{-1,1,-1},{-1,-1,1}};
int rem[4],d[4];
using Trip=array<int,8>;
using Quart=array<int,16>;

I S(I m){return 1000000000LL;}
I D(I m,I x,I y,I z){
 if(x*y<0)z=-z;
 int a=abs((int)x),b=abs((int)y);
 return K[m][max(a,b)][min(a,b)][38+z];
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
      sum+=((n-1)*(n-2)*E(n,x[j],x[l],z[i])+n*(n-1)*D(n,x[j],x[l],z[i]));
      for(int u=0;u<8;u++)if(t[u])for(int v=u+1;v<8;v++)if(t[v]&&sign(u,i)!=sign(v,i)){
         int a=x[j]-(sign(u,j)+sign(v,j))/2;
         int b=x[l]-(sign(u,l)+sign(v,l))/2;
         int c=z[i]-(sign(u,j)*sign(u,l)+sign(v,j)*sign(v,l))/2;
         sum-=t[u]*t[v]*(E(n-1,a,b,c)+(omit?0:D(n-1,a,b,c)));
      }
    }
    return sum;
}
int delet(int x,int k){return (x&((1<<k)-1))|((x>>(k+1))<<k);}
int NQ=0,F=0;
I least=0,leastval=0;
void test(const Quart& q){
 int h=-n;for(int j=0;j<8;j++)h+=q[j];
 if(abs(h)>38-n)return;
 NQ++;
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
 I x=p*3*(n-2)*(n-3)+c;
 if(NQ==1||x<leastval)leastval=x;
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

set<Trip> bad;int failures=0;

void audit(){
 tested++;
 int total[4];
 for(int h=0;h<4;h++)total[h]=2*rem[h]+abs(d[h]);
 I gap=0;
 for(int i=0;i<3;i++){
    int j=(i+1)%3,k=(i+2)%3;
    // At representative v_h the product v_j v_k coincides with v_i.
    int z=0;for(int h=0;h<4;h++)z+=total[h]*v[h][i];z/=2;
    gap+=I(n-1)*P[x[j]][x[k]][z+B];
    // Choose the positive end at type v_h or its opposite, then the negative end at type v_l or its opposite.
    for(int h=0;h<4;h++){
       int positives=(total[h]+d[h]*v[h][i])/2;
       if(!positives)continue;
       for(int l=0;l<4;l++){
          int negatives=(total[l]-d[l]*v[l][i])/2;
          if(!negatives)continue;
          // v_i v_j = v_k, v_i v_k = v_j. Products at an endpoint do not change under sign reversal.
          int a=x[j]-(v[h][k]-v[l][k])/2;
          int b=x[k]-(v[h][j]-v[l][j])/2;
          int c=z-(v[h][i]+v[l][i])/2;
          gap-=I(positives)*negatives*W[a+B][b+B][c+B];
       }
    }
 }
 if(gap<0){
   ++failures;
   Trip t{};
   assert(n==33);
   for(int j=0;j<4;j++){
     int mask=0;for(int i=0;i<3;i++)if(v[j][i]<0)mask|=1<<i;
     t[mask]=(total[j]+d[j])/2;t[mask^7]=(total[j]-d[j])/2;
   }
   assert(delta(n,t)==gap);
   assert(delta(n,t,true)>=0);
   bad.insert(canon(t));
 }
 tight+=(gap==0);
}
void check_x(){
 for(int t=-n;t<=n;t++){
    if((x[0]+x[1]+x[2]+t)%2)continue;
    int left=2*n;
    for(int h=0;h<4;h++){
       d[h]=(t+v[h][0]*x[0]+v[h][1]*x[1]+v[h][2]*x[2])/2;
       left-=abs(d[h]);
    }
    if(left<0||left%2)continue;
    left/=2;
    for(rem[0]=0;rem[0]<=left;rem[0]++)
    for(rem[1]=0;rem[1]<=left-rem[0];rem[1]++)
    for(rem[2]=0;rem[2]<=left-rem[0]-rem[1];rem[2]++){
      rem[3]=left-rem[0]-rem[1]-rem[2];
      audit();
    }
 }
}
int main(int argc,char**argv){
 assert(argc==2);
 B=stoi(argv[1]);assert(B==38);
 string header;getline(cin,header);assert(header=="n\tx\ty\tz\tD_scaled");
 cout<<"n\tcanonical_pairs\ttriple_tests\ttight\tnegative\tquartets\tminimum_quartet_scaled\n";
 for(n=2;n<=B;n++){
    tested=tight=failures=0;
    // W and P of different layers must coexist. W is the preceding layer.
    // Save its entries, read n, then restore W for the current audit.
    static U child[N][N][N];
    for(int a=0;a<N;a++)for(int b=0;b<N;b++)for(int c=0;c<N;c++)child[a][b][c]=W[a][b][c];
    read_table();
    if(n>2){
       for(int a=0;a<N;a++)for(int b=0;b<N;b++)for(int c=0;c<N;c++)swap(child[a][b][c],W[a][b][c]);
       for(x[0]=0;x[0]<=min(B-n,n);x[0]++)for(x[1]=0;x[1]<=x[0];x[1]++)for(x[2]=0;x[2]<=x[1];x[2]++)check_x();
       for(int a=0;a<N;a++)for(int b=0;b<N;b++)for(int c=0;c<N;c++)swap(child[a][b][c],W[a][b][c]);
    }
    if(n==33){
       assert(failures==4&&bad.size()==1);
       Trip ref{0,28,5,0,5,0,28,0};
       assert(*bad.begin()==canon(ref));
       for(auto t:bad){Quart q{};gen(0,t,q);}
       assert(NQ==10194&&leastval>0&&F==0);
    }
    cout<<n<<'\t'<<pairs<<'\t'<<tested<<'\t'<<tight<<'\t'<<failures<<'\t'<<(n==33?NQ:0)<<'\t'<<(n==33?str(leastval):"")<<endl;
 }
 string excess;assert(!(cin>>excess));
}
