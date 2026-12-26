// Read one or more cases: s m followed by 2^s column multiplicities.
#include <iostream>
#include <vector>
#include <cassert>
#include <string>
#include <algorithm>
using namespace std;
using Int = unsigned __int128;
int main(){
    int s,m;
    while(cin>>s>>m){
        assert(4<=s && s<=8 && s<=m && m<=128);
        int size=1<<(2*s),sum=0;
        vector<Int> dp(size);
        vector<int> balance(s,0);
        dp[0]=1;
        for(int c=0;c<(1<<s);++c){
            int num;
            if(!(cin>>num)||num<0) return 2;
            sum+=num;
            int slot=0;
            for(int i=0;i<s;i++){
                int b=c>>i&1;
                slot|=1<<(2*i+b);
                balance[i]+=num*b;
            }
            while(num--){
                for(int d=size-2;d>=0;--d)if(dp[d]){
                    for(int k=slot&~d;k;k&=k-1)
                        dp[d|(k&-k)]+=dp[d];
                }
            }
        }
        assert(sum==2*m);
        for(int v:balance)assert(v==m);
        // Each occupied slot has at most 128 choices, so entries are <=2^112.
        string x;Int a=dp.back();
        do{x+=char('0'+a%10);a/=10;}while(a);
        reverse(x.begin(),x.end());
        cout<<x<<'\n';
    }
}
