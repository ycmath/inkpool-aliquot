/* Exact balanced-cut checks for ten colors and s=4,5.
   g++ -O3 -std=c++17 verify_five.cpp -o verify_five
   ./verify_five > five.tsv
   Deterministic. No sampling, external files, or data. */
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <numeric>
using namespace std;
int pop(int x){return __builtin_popcount((unsigned)x);}
using Pair = array<int,2>;
struct Counts { unsigned char val[126]; int mult; };
// Counts for two or three labeled edges on the residual six vertices.
static unsigned char triple[32][32][32];
static unsigned char pair_count[32][32];
int main(){
 vector<int> edges[32];
 for(int i=0;i<32;i++)for(int e=0;e<64;e++)if(pop(e)==2&&pop(e&i)==1)edges[i].push_back(e);
 for(int i=0;i<32;i++)for(int j=0;j<32;j++)
 for(int e:edges[i])for(int f:edges[j])if(!(e&f)){
    pair_count[i][j]++;
    int g=63^e^f;
    for(int k=0;k<32;k++)if(pop(k&g)==1)triple[i][j][k]++;
 }
 vector<int> cuts;for(int a=0;a<1024;a++)if(pop(a)==5&&(a&1))cuts.push_back(a);
 assert(cuts.size()==126);
 int h[126][126];
 for(int a=0;a<126;a++)for(int b=0;b<126;b++){
   int r=pop(cuts[a]^cuts[b])/2;
   h[a][b]=2*r*(5-r);
 }
 cout<<"s\thAB\tcases\tequality\tmin_num\tmin_den\tmax_num\tmax_den\n";
 for(int s:{4,5})for(int bdist:{0,8,12}){
   // A fixed. The stabilizer of A is transitive on each distance class for B.
   int b=0;while(h[0][b]!=bdist)++b;
   int mult[1024]={};
   for(int e=0;e<1024;e++)if(pop(e)==2&&pop(e&cuts[0])==1)
   for(int f=0;f<1024;f++)if(pop(f)==2&&pop(f&cuts[b])==1&&!(e&f))mult[e|f]++;
   vector<Counts> L;
   for(int u=0;u<1024;u++)if(mult[u]){
      Counts p{};p.mult=mult[u];
      for(int j=0;j<126;j++){
        int t=0;
        for(int k=0;k<10;k++)if(!(u>>k&1))t=2*t+(cuts[j]>>k&1);
        p.val[j]=(t&32)?(63^t):t;
      }
      L.push_back(p);
   }
   int cases=0,equal=0,lown=1,lowd=0,highn=0,highd=1;
   // C,D,(E) enter symmetrically, including repeated cuts.
   for(int c=0;c<126;c++)for(int d=c;d<126;d++)
   for(int e=d;e<(s==5?126:d+1);e++){
     int S=h[0][b]+h[0][c]+h[0][d]+h[b][c]+h[b][d]+h[c][d];
     if(s==5)S+=h[0][e]+h[b][e]+h[c][e]+h[d][e];
     int count=0;
     if(s==4)for(auto const& t:L)count+=t.mult*pair_count[t.val[c]][t.val[d]];
     else for(auto const& t:L)count+=t.mult*triple[t.val[c]][t.val[d]][t.val[e]];
     int deficit=14400-count, bound=(s==4?72:144)*S;
     assert(deficit>=0&&deficit<=bound);
     cases++;
     equal+=deficit==bound;
     if(!S)continue;
     if(deficit*lowd<lown*S){lown=deficit;lowd=S;}
     if(deficit*highd>highn*S){highn=deficit;highd=S;}
   }
   int gl=gcd(lown,lowd),gh=gcd(highn,highd);
   cout<<s<<'\t'<<bdist<<'\t'<<cases<<'\t'<<equal<<'\t'<<lown/gl<<'\t'<<lowd/gl<<'\t'<<highn/gh<<'\t'<<highd/gh<<endl;
 }
}
