#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error "Enable assertions."
#endif
using namespace std;
using ll=long long;

using Vec=vector<int>;
constexpr int n=3192;
vector<int> atoms[n];
int M[n][32];
vector<array<short,n>> group;
struct term {ll w;int a,b,c,d,e;};
vector<term> terms;
int singleton[n], pairval[n][n],triple[n][16][16],quart[n][16][16][16];
int torep[n]; // action sending each atom to its orbit minimum
int seen[6][n];
vector<int> subtree[6];
struct Report {
    ll orbits=0, total=0, zc=0, zero=0, neg=0, minv=LLONG_MAX,maxv=LLONG_MIN, minp=LLONG_MAX;
    Vec witness;
    void put(Vec a,ll v,ll mult) {
        orbits++;total+=mult;
        if(v==0){zc++;zero+=mult;}
        if(v<0)neg+=mult;
        if(v<minv){minv=v;witness=a;}
        if(v>0)minp=min(v,minp);
        maxv=max(maxv,v);
    }
    void print(string s){
        cout<<s<<" "<<orbits<<" "<<total<<" "<<zc<<" "<<zero<<" "<<neg<<" "<<minv<<" "<<(minp==LLONG_MAX?-1:minp)<<" "<<maxv;
        for(int x:witness)cout<<" "<<x;
        cout<<"\n"<<flush;
    }
};
ll value(int a,int b=-1,int c=-1,int d=-1,int e=-1){
    int s[33]={};s[32]=1;
    for(int i:{a,b,c,d,e})if(i>=0)
        for(int j=0;j<32;j++)s[j]+=M[i][j];
    assert(0<=s[0]&&s[0]<=15);
    if(s[0]<5)return 0;
    ll ans=0;
    for(auto z:terms)ans+=z.w*s[z.a]*s[z.b]*s[z.c]*s[z.d]*s[z.e];
    assert(ans%1024==0&&ans/1024<=INT_MAX&&ans/1024>=INT_MIN);
    return ans/1024;
}
int p(int a,int b){
    if(pairval[a][b]==INT_MIN)
        pairval[a][b]=pairval[b][a]=value(a,b);
    return pairval[a][b];
}
int tr(int a,int b,int c){
    if(b>=16)return value(a,b,c);
    if(triple[a][b][c]==INT_MIN)
        triple[a][b][c]=triple[a][c][b]=value(a,b,c);
    return triple[a][b][c];
}
ll L4(int a,int b,int y,int z){
    return value(a,b,y,z)-tr(a,b,y)-tr(a,b,z)-tr(a,y,z)-tr(b,y,z)+p(a,b)+p(a,y)+p(a,z)+p(b,y)+p(b,z)+p(y,z)-singleton[a]-singleton[b];
}
int qa(int a,int x,int y,int z){
    auto &g=group[torep[a]];
    a=g[a];x=g[x];y=g[y];z=g[z];
    if(quart[a][x][y][z]==INT_MIN)
    {
        ll c=L4(a,x,y,z);
        assert(c>=INT_MIN&&c<=INT_MAX);
        quart[a][x][y][z]=int(c);
    }
    return quart[a][x][y][z];
}
int proj(int x){return min(x,31-x);}
void init(){
    ifstream f("atoms.txt");string l;int u=0;
    map<Vec,int> ix;
    while(getline(f,l)){
        istringstream t(l);int x;Vec a;
        while(t>>x)a.push_back(x);
        assert(u<n&&!ix.count(a));ix[a]=u;atoms[u]=a;u++;
    }assert(u==n);
    ifstream g("terms.txt");term t;
    while(g>>t.w>>t.a>>t.b>>t.c>>t.d>>t.e)terms.push_back(t);
    ll bound=0;
    assert(terms.size()==387);
    for(auto t:terms){
        assert(t.w<1000000000LL && t.w>-1000000000LL);
        bound+=abs(t.w)*759375LL;
        for(int x:{t.a,t.b,t.c,t.d,t.e}) assert(x>=0&&x<=32);
    }
    assert(bound>0&&bound/1024<INT_MAX);
    Vec p={0,1,2,3,4};
    do{
        int y[32]={};
        for(int i=0;i<32;i++)for(int j=0;j<5;j++)y[i]|=((i>>j)&1)<<p[j];
        for(int k=0;k<32;k++){
            group.emplace_back();
            auto &v=group.back();
            for(int i=0;i<n;i++){
                Vec b=atoms[i];
                for(int &x:b)x=y[x]^k;
                sort(b.begin(),b.end());
                v[i]=ix.at(b);
                if(v[i]<group[torep[i]][i])torep[i]=group.size()-1;
            }
        }
    }while(next_permutation(p.begin(),p.end()));
    for(int i=0;i<n;i++){
        for(int j=0;j<32;j++){
            int y=0;
            for(int x:atoms[i]){int par=1;for(int a=j&x;a;a&=a-1)par=-par;y+=par;}
            assert(y%2==0);
            M[i][j]=y/2;
        }
        singleton[i]=value(i);
    }
    for(auto &r:pairval)fill_n(r,n,INT_MIN);
    for(auto &r:triple)for(auto &s:r)fill_n(s,16,INT_MIN);
    for(auto &r:quart)for(auto &s:r)for(auto &v:s)fill_n(v,16,INT_MIN);
    for(int i=0;i<16;i++) assert((atoms[i]==Vec{i,31-i}));
    cout<<"bound "<<bound<<" rows "<<n<<" group "<<group.size()<<"\n";
}
int tick=0;
// Select representatives in each successive stabilizer of the ordered prefix.
template<typename F> void rec(Vec &args,Vec &lim,int pos, F &fun){
    assert(pos>=0&&pos<=5&&lim.size()<=5);
    Vec &prev=subtree[pos];
    if(pos==int(lim.size())){
        fun(args,group.size()/prev.size());
        return;
    }
    assert(pos<5);
    assert(tick<INT_MAX);int stamp=++tick;
    for(int k=0;k<lim[pos];k++){
        if(seen[pos][k]==stamp)continue;
        if(pos&&lim[pos]==lim[pos-1]&&group[torep[k]][k]<group[torep[args.back()]][args.back()])continue;
        auto &next=subtree[pos+1];
        next.clear();
        for(int h:prev){
            int z=group[h][k];
            seen[pos][z]=stamp;
            if(z==k)next.push_back(h);
        }
        args.push_back(k);
        rec(args,lim,pos+1,fun);
        args.pop_back();
    }
}
template<typename F> void run(Vec lim,F f){
    Vec a;
    subtree[0].resize(group.size());
    iota(subtree[0].begin(),subtree[0].end(),0);
    rec(a,lim,0,f);
}
ll factor(Vec &v){
    ll f=1;int r=1;
    for(int i=1;i<int(v.size());i++){
        r=group[torep[v[i]]][v[i]]==group[torep[v[i-1]]][v[i-1]]?r+1:1;
        f=f*(i+1)/r;
    }
    return f;
}
bool exceptional(const Vec &v){
    map<int,int> hist;
    for(int r=0;r<5;r++){
        int x=0;
        for(int i=0;i<5;i++)x|=((v[i]>>r)&1)<<i;
        int c=min(x,31-x);
        if(++hist[c]>=4)return true;
    }
    if(hist.size()!=2)return false;
    int z=hist.begin()->first^hist.rbegin()->first;
    int h=0;
    for(;z;z&=z-1)++h;
    return h==1 || h==4;
}
void below(const Vec &v,ll value){
    int m=0;
    for(int a:v)m+=M[a][0];
    assert(value>=0 && (value==0)==(m<5));
}
int main(){
    init();
    Report one,two,three,four,five;
    run({n},[&](Vec &v,ll m){below(v,singleton[v[0]]);one.put(v,singleton[v[0]],m);});
    one.print("one");assert(one.total==n);
    run({n,n},[&](Vec &v,ll m){int a=v[0],b=v[1];ll c=1LL*p(a,b)-singleton[a]-singleton[b];below(v,c);two.put(v,c,m*factor(v));});
    two.print("two");assert(two.total==ll(n)*n);
    run({16,16,16,16,16},[&](Vec &v,ll m){int r=value(v[0],v[1],v[2],v[3],v[4]);assert(r>=0&&(r==0)==exceptional(v));five.put(v,r,m);});
    five.print("five");assert(five.total==(1<<20));
    run({n,n,16,16},[&](Vec &v,ll m){
        int a=v[0],b=v[1],y=v[2],z=v[3];
        ll k=L4(a,b,y,z);
        ll r=3LL*k;
        for(int i:atoms[a])r-=qa(b,proj(i),y,z);
        for(int i:atoms[b])r-=qa(a,proj(i),y,z);
        int s=group[torep[a]][a]==group[torep[b]][b]?1:2;
        below(v,r);four.put(v,r,m*s);
    });
    four.print("four");assert(four.total==ll(n)*n*256);
    run({n,n,n},[&](Vec &v,ll m){
        int a=v[0],b=v[1],c=v[2];
        ll val=value(a,b,c)-p(a,b)-p(a,c)-p(b,c)+singleton[a]+singleton[b]+singleton[c];
        below(v,val);three.put(v,val,m*factor(v));
    });
    three.print("three");assert(three.total==ll(n)*n*n);
}

