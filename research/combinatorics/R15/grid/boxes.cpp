#include <vector>
#include <cassert>
#include <iostream>
#include <array>
#include <unordered_map>
#include <cstdint>
#include <algorithm>
using namespace std;
using ll=long long;
int N,m; ll thr[7][32],vals[6200][32];
using A=array<int,7>;
using Code=uint64_t;
Code key(A a){Code k=0;for(auto i:a) k=513*k+i;return k;}
int sign0,lev,n;
long long seen[7],failed[7];unordered_map<Code,int> memo;
int test(A a){
 Code k=key(a);
 auto node=memo.find(k);if(node!=memo.end())return node->second;
 const A &b=a;
 ll s[32]={};
 for(int mask=0;mask<64;mask++){
  int z=(__builtin_parity(mask)?-1:1)*sign0*b[6];
  for(int i=0;i<6;i++)z+=(mask>>i&1)?b[i]:-b[i];
  int t=N+z*(N/n);
  if(t<0||t>2*N)abort();
  for(int j=0;j<m;j++)s[j]+=vals[t][j];
 }
 int ret=0;for(int j=0;j<m;j++)if(s[j]>thr[lev][j])ret|=1<<j;memo.emplace(k,ret);return ret;
}
void step(A a,int left,vector<A>&out){

 seen[lev]++;
 int mask=test(a); vector<A>cands;
 for(int j=0;j<128;j++)if(__builtin_popcount(j)<=left){
  A b=a;bool ok=true;
  for(int i=0;i<7;i++){b[i]+=(j>>i)&1;if(i>0&&b[i]<b[i-1]){ok=false;break;}}
  if(!ok)continue;
  if(mask)mask&=test(b);
  cands.push_back(b);
 }
 if(mask)return;
 failed[lev]++;
 if(n==N)return;
 for(auto b:cands){for(int i=0;i<7;i++)b[i]+=a[i];out.push_back(b);}
}
int main(int argc,char**argv){
 assert(argc==2); cin>>N>>m;sign0=atoi(argv[1]);
 assert(N==512 && m==31 && abs(sign0)==1);
 for(int j=0;j<m;j++){
  for(int l=0;l<7;l++)cin>>thr[l][j];
  for(int i=0;i<=2*N;i++)cin>>vals[i][j];
 }
 if(!cin)abort();
 vector<A>init;
 auto gen=[&](auto&&self,A a,int i,int left)->void{
  if(i==7){init.push_back(a);return;}
  for(int p=(i==0?0:a[i-1]);p<=left;p++){a[i]=p;self(self,a,i+1,left-p);}
 };
 gen(gen,{},0,8);
 for(lev=0,n=8;n<=N;lev++,n*=2){
  vector<A>out;memo.clear();
  for(auto a:init){int l=n;for(int i:a)l-=i;step(a,l,out);}
  cout<<"lev "<<n<<" input "<<init.size()<<" tested "<<seen[lev]<<" cached "<<memo.size()<<" unresolved "<<failed[lev]<<endl;
  if(!failed[lev])return 0;
  init.swap(out);
 }
 return 1;
}
