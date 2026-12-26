// Sign row multisets up to column permutation and row complementation.
#include <array>
#include <iostream>
#include <vector>
#include <map>
#include <set>
#include <algorithm>
#include <cassert>
#include <string>
using namespace std;
#ifdef NDEBUG
#error Keep assertions
#endif
using I=long long;
using Row=array<unsigned char,8>;
using Move=array<unsigned char,35>;
int n,k;
int pop(int x){return __builtin_popcount(x);}
vector<int> axes;
vector<Move> to_zero[35];
int sums[35][256];
void init(){
 int N=1<<n;axes.clear();
 for(int x=0;x<N/2;x++)if(pop(x)==n/2) axes.push_back(x);
 for(auto &t:to_zero)t.clear();
 Row p{};for(int j=0;j<n;j++)p[j]=j;
 do{
    Move f{};int h=-1;
    for(int i=0;i<(int)axes.size();i++){
       int v=0;for(int j=0;j<n;j++)if((axes[i]>>j)&1)v|=1<<p[j];
       v=min(v,N-1-v);
       f[i]=lower_bound(axes.begin(),axes.end(),v)-axes.begin();
       if(!f[i])h=i;
    }
    assert(h>=0);to_zero[h].push_back(f);
 }while(next_permutation(p.begin(),p.begin()+n));
 for(int i=0;i<(int)axes.size();i++)for(int s=0;s<N;s++)
     sums[i][s]=pop(s)-2*pop(axes[i]&s);
}
Row canon(Row x){
 sort(x.begin(),x.begin()+k);
 Row best=x;
 for(int h=0;h<k;h++)if(h==0||x[h]!=x[h-1]){
    for(const Move &f:to_zero[x[h]]){
       Row y{};for(int q=0;q<k;q++)y[q]=f[x[q]];
       sort(y.begin(),y.begin()+k);if(y<best)best=y;
    }
 }
 return best;
}
// n! times a moment is a permanent with n-k constant rows.
// A deleted row is replaced by one further constant row.
array<I,9> permanents(Row x){
 array<I,9> res{};
 for(int s=1;s<(1<<n);s++){
    int l=pop(s);I t=l%2?-1:1;
    for(int j=k;j<n;j++)t*=l;
    I left[9];left[0]=t;
    for(int i=0;i<k;i++)left[i+1]=left[i]*sums[x[i]][s];
    res[8]+=left[k];I right=l;
    for(int j=k-1;j>=0;j--){res[j]+=left[j]*right;right*=sums[x[j]][s];}
 }
 for(I &a:res)a=abs(a);
 return res;
}
int main(){
 cout<<"n,k,orbits,shape,drop,max_sum,high,low,representative,removed,moment_max\n";
 for(n=2;n<=8;n+=2){
    init();set<Row> last;last.insert(Row{});
    for(k=1;k<=n;k++){
       set<Row> cur;
       for(auto u:last)for(int j=0;j<(int)axes.size();j++){
          u[k-1]=j;cur.insert(canon(u));
       }
       last.swap(cur);
       map<pair<string,int>,array<I,5>> rec;
       for(auto x:last){
          auto v=permanents(x);
          vector<int> m;I repr=0;
          for(int j=0;j<k;j++){
             repr=repr*100+x[j];
             if(!j||x[j-1]!=x[j])m.push_back(0);
             m.back()++;
          }
          sort(m.rbegin(),m.rend());string sh;
          for(int j:m)sh+=char('0'+j);
          for(int j=0;j<k;j++)if(!j||x[j]!=x[j-1]){
             int r=count(x.begin(),x.begin()+k,x[j]);
             auto &a=rec[{sh,r}];I lo=k==1?0:v[j];
             a[4]=max(a[4],v[8]); if(v[8]+lo>=a[0]+a[1])a={v[8],lo,repr,x[j],a[4]};
          }
       }
       cerr<<n<<" "<<k<<" "<<last.size()<<"\n";
       for(auto &kv:rec){auto &a=kv.second;
          cout<<n<<","<<k<<","<<last.size()<<","<<kv.first.first<<","<<kv.first.second<<","<<a[0]+a[1]<<","<<a[0]<<","<<a[1]<<","<<a[2]<<","<<a[3]<<","<<a[4]<<"\n";
       }
    }
 }
}
