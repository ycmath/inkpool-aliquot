#include <iostream>
#include <algorithm>
#include <array>
#include <cassert>
#include <vector>
using namespace std;
using I=__int128;
int main(){
 constexpr int N=16;
 long long mx[16]={}; int count[16]={},arg[16]={};
 // For each color subset, row sums of the signed character table.
 vector<array<int,16>> rows(1<<N);
 for(int m=0;m<(1<<N);m++)
   for(int a=0;a<16;a++)for(int x=0;x<16;x++)if((m>>x)&1)
      rows[m][a]+=1-2*(__builtin_popcount(x&a)%2);
 for(int s=0;s<(1<<15);s++){
   int v=0,k=__builtin_popcount(s);
   for(int a=1;a<16;a++)if(s>>(a-1)&1)v^=a;
   if(v)continue;
   ++count[k];I val=0;
   for(int m=1;m<(1<<N);m++){
      int t=rows[m][0];
      I w=(t%2?-1:1);
      for(int r=s;r&&w;r&=r-1)w*=rows[m][__builtin_ctz(r)+1];
      if(w)for(int a=k;a<N;a++)w*=t;
      val+=w;
   }
   if(val<0)val=-val;
   assert(val<=20922789888000LL);
   if(val>mx[k])mx[k]=(long long)val,arg[k]=s;
 }
 cout<<"k,zero_xor_sets,max_scaled,mask\n";
 for(int i=0;i<=15;i++)cout<<i<<","<<count[i]<<","<<mx[i]<<","<<arg[i]<<"\n";
}
