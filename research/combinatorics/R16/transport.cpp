// Deterministic enumeration. Compile with g++ -std=c++17 -O3 transport.cpp -o /tmp/transport
// Run /tmp/transport > checks/transport.out
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <utility>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
constexpr int N=16;
using Row=array<int,N+1>;
using Cost=array<Row,N+1>;
using Matching=array<pair<int,int>,N/2>;
Row pos{},neg{};
int hist[17][33]{}, count_k[33]{}, count_m[17]{}, total=0;
Matching pairs{};
Cost A{};
int table[17][17][17]{};
bool first_gap=true;
int assignment(int m) {
    // Standard shortest augmenting path Hungarian algorithm. Indices start at one.
    // p[j] is the row assigned to column j, u/v are dual row/column potentials.
    Row u{},v{},p{},way{};
    for (int i=1; i<=N; ++i) {
        p[0]=i;
        int j0=0;
        Row minv;
        minv.fill(100);
        unsigned used=0;
        do {
            used |= 1u<<j0;
            int i0=p[j0],delta=100,j1=-1;
            for (unsigned s=0x1fffeu & ~used; s; s&=s-1) {
                int j=__builtin_ctz(s);
                int r=A[i0][j]-u[i0]-v[j];
                if (r<minv[j]) minv[j]=r,way[j]=j0;
                if (minv[j]<delta || (minv[j]==delta && p[j]==0))
                    delta=minv[j],j1=j;
            }
            assert(j1>0 && delta>=0 && delta<100);
            if (delta) {
                for (int j=0;j<=N;++j) {
                    if (used&(1u<<j)) u[p[j]]+=delta,v[j]-=delta;
                    else minv[j]-=delta;
                }
            }
            j0=j1;
        } while (p[j0]!=0);
        do {
            int j1=way[j0];
            p[j0]=p[j1];
            j0=j1;
        } while (j0!=0);
    }
    int k=0, dual=0;
    unsigned rows=0;
    for (int j=1;j<=N;++j) {
        assert(1<=p[j] && p[j]<=N);
        rows|=1u<<p[j];
        k+=A[p[j]][j];
        dual+=u[j]+v[j];
        assert(u[p[j]]+v[j]==A[p[j]][j]);
    }
    assert(rows==0x1fffeu && k==dual);
    for (int i=1;i<=N;++i)
        for (int j=1;j<=N;++j) assert(u[i]+v[j]<=A[i][j]);
    assert(k>=m && k<=32);
    if (k>m && first_gap) {
        first_gap=false;
        cout<<"first strict gap m k "<<m<<' '<<k<<'\n';
        cout<<"folded pairs";
        for(auto [i,j]:pairs) cout<<' '<<pos[i]<<','<<pos[j];
        cout<<"\ncolumns";
        for(int j=1;j<=N;++j) cout<<' '<<neg[j];
        cout<<"\nrow per column (1-based)";
        for(int j=1;j<=N;++j) cout<<' '<<p[j];
        cout<<"\nrow dual";
        for(int i=1;i<=N;++i) cout<<' '<<u[i];
        cout<<"\ncolumn dual";
        for(int j=1;j<=N;++j) cout<<' '<<v[j];
        cout<<'\n';
    }
    return k;
}
void enumerate(unsigned left,int depth,unsigned covered){
    if (!left) {
        assert(depth==8);
        int m=16-__builtin_popcount(covered);
        int k=assignment(m);
        ++hist[m][k];++count_k[k];++count_m[m];++total;
        return;
    }
    int i=__builtin_ctz(left);
    left &= left-1;
    for (unsigned b=left;b;b&=b-1) {
        int j=__builtin_ctz(b);
        pairs[depth]={i,j};
        unsigned mask=0;
        for(int l=1;l<=N;++l) {
            int c=table[i][j][l];
            A[2*depth+1][l]=A[2*depth+2][l]=c;
            if(!c) mask|=1u<<l;
        }
        assert(__builtin_popcount(mask)==2);
        enumerate(left^(1u<<j),depth+1,covered|mask);
    }
}
int main(){
    int a=0,b=0;
    // Folded words represented by 5-bit negative-coordinate masks; sixth sign is +.
    for (int x=0;x<32;++x)
        if (__builtin_popcount(x)%2==0) pos[++a]=x; else neg[++b]=x;
    assert(a==N && b==N);
    for(int i=1;i<=N;++i)for(int j=i+1;j<=N;++j)for(int l=1;l<=N;++l)
        table[i][j][l]=(__builtin_popcount(pos[i]^neg[l])==3)+
                       (__builtin_popcount(pos[j]^neg[l])==3);
    enumerate(0x1fffeu,0,0);
    assert(total==2027025 && count_k[0]==16065);
    cout<<"total "<<total<<"\nk count\n";
    for(int k=0;k<=32;++k) if(count_k[k]) cout<<k<<' '<<count_k[k]<<'\n';
    cout<<"m count\n";
    for(int m=0;m<=16;++m) if(count_m[m]) cout<<m<<' '<<count_m[m]<<'\n';
    cout<<"m k count\n";
    int gap=0;
    for(int m=0;m<=16;++m)for(int k=0;k<=32;++k)if(hist[m][k]) {
        cout<<m<<' '<<k<<' '<<hist[m][k]<<'\n';
        if(k>m) gap+=hist[m][k];
    }
    cout<<"strict gap count "<<gap<<'\n';
}
