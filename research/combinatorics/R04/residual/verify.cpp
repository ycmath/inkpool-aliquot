// Independent exact verification of the full correction table.
// g++ -O3 -std=c++17 verify.cpp -o verify
// ./verify B < correction.tsv > verify.tsv
#include <iostream>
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
    TAB[a][b][c+B]=val;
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
 assert(gap>=0);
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
 B=stoi(argv[1]);assert(B>=3&&B<=MAX);
 string header;getline(cin,header);assert(header=="n\tx\ty\tz\tD_scaled");
 cout<<"n\tcanonical_pairs\ttriple_tests\ttight\n";
 for(n=2;n<=B;n++){
    tested=tight=0;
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
    cout<<n<<'\t'<<pairs<<'\t'<<tested<<'\t'<<tight<<endl;
 }
 string excess;assert(!(cin>>excess));
}
