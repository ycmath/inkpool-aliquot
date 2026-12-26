// Enumerate balanced quadruples modulo color order and optimize the fifth row.
#include <algorithm>
#include <cassert>
#include <iostream>
using namespace std;
#ifdef NDEBUG
#error Keep assertions
#endif
int n,c[16],s[16][16],best,mixed;
long long tested,tight;
void evaluate(){
 ++tested; int f[16]={};
 for(int x=0;x<16;x++)if(c[x])for(int a=0;a<16;a++)f[a]+=c[x]*s[x][a];
 for(int a:{1,2,4,8})assert(!f[a]);
 int A=abs(f[3]*f[12]+f[5]*f[10]+f[6]*f[9]-6*f[15]);
 int h[14]={},j=0;
 for(int x=0;x<16;x++)if(c[x]){
    int g=24*s[x][15];
    for(int a=1;a<15;a++)if(__builtin_popcount(a)==2)g-=2*f[a]*s[x][15^a];
    for(int a:{1,2,4,8})g-=2*f[15^a]*s[x][a];
    for(int t=0;t<c[x];t++)h[j++]=g;
 }
 assert(j==n);sort(h,h+n);
 int B=0;for(int i=0;i<n/2;i++)B+=h[n-1-i]-h[i];
 int val=A*(n-4)+B;
 assert(val<=3*n*(n-2)*(n-4));best=max(val,best);
 if(B)mixed=max(val,mixed);
 if(val==3*n*(n-2)*(n-4))tight++;
}
// Split existing cells into all possible sign counts.
void generate(int cells,int i,int need,int left){
 if(i==cells){
    assert(!left && !need);
    if(cells==8)evaluate();else generate(2*cells,0,n/2,n);
    return;
 }
 int a=c[i];left-=a;
 for(int j=max(0,need-left);j<=min(need,a);j++){
    c[i]=a-j;c[i+cells]=j;generate(cells,i+1,need-j,left);
 }
 c[i]=a;c[i+cells]=0;
}
int main(){
 for(int x=0;x<16;x++)for(int a=0;a<16;a++)s[x][a]=1-2*(__builtin_popcount(x&a)%2);
 cout<<"size,tables,tight,best_nonzero_fifth,best,limit\n";
 for(int size:{10,12,14}){
    n=size;tested=tight=best=mixed=0;c[0]=n;
    generate(1,0,n/2,n);
    cout<<n<<","<<tested<<","<<tight<<","<<mixed<<","<<best<<","<<3*n*(n-2)*(n-4)<<"\n";
 }
}
