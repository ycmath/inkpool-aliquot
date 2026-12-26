#ifdef NDEBUG
#error Assertions required
#endif
// Exact triple certificates on unbounded cones, C++17. Integer arithmetic throughout.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <map>
#include <cassert>
#include <cstdlib>
using namespace std;
using I=__int128_t;
using Index=array<int,5>;
int EXTRA;int NUM,DEN=1000,SLOPE;int B; // initial upper bound on s
int NMIN; // initial lower bound on m
constexpr int signrow[8][3]={{1,1,1},{1,-1,-1},{-1,1,-1},{-1,-1,1},
                              {-1,-1,-1},{-1,1,1},{1,-1,1},{1,1,-1}};
struct Space{
    vector<Index> ids;
    map<Index,int> loc;
    int q;
    vector<int> above[5];
    void gen(Index &t,int i,int r){
        if(i==q){loc[t]=ids.size();ids.push_back(t);return;}
        for(int j=0;j<=r;j++){t[i]=j;gen(t,i+1,r-j);}
        t[i]=0;
    }
    void start(int n){
        q=n;Index a{};gen(a,0,6);
        for(int j=0;j<q;j++)for(auto t:ids){
            t[j]++;above[j].push_back(loc.count(t)?loc.at(t):-1);
        }
    }
} space4,space5;
I E2(I n,I x,I y,I z){
    return DEN*(n*n-z*z-(2*n-1)*(x*x+y*y)+4*x*y*z-2*x*x*y*y);
}
I D2n(I n,I x,I y,I z){return 2*x*y*(n*x*y-z);}
int k,x[3],d[4],step_t;
I slack(const Index& t){
    int a[8],z[3]={};int n=0;
    for(int i=0;i<4;i++){
        int v=d[i]+t[4]*step_t;
        a[i]=max(v,0)+t[i];a[i+4]=max(-v,0)+t[i];
        n+=a[i]+a[i+4];
    }
    assert(n%2==0);n/=2;
    for(int i=0;i<3;i++){
        int xx=0;
        for(int u=0;u<8;u++){
            xx+=a[u]*signrow[u][i];
            z[i]+=a[u]*signrow[u][(i+1)%3]*signrow[u][(i+2)%3];
        }
        assert(xx==2*x[i] && z[i]%2==0);z[i]/=2;
    }
    I ans=0;
    // 2*DEN*n*(n-1)*(k-2) times the difference in the local condition.
    for(int i=0;i<3;i++){
        int j=(i+1)%3,l=(i+2)%3;
        ans+=I(n-1)*(n-1)*(n-2)*(n*(k-2)*E2(n,x[j],x[l],z[i])+k*(NUM+(k-3)*SLOPE+EXTRA*max(0,k-17))*D2n(n,x[j],x[l],z[i]));
        for(int u=0;u<8;u++)if(a[u])for(int v=0;v<u;v++)if(a[v]&&signrow[u][i]!=signrow[v][i]){
            int X=x[j]-(signrow[u][j]+signrow[v][j])/2;
            int Y=x[l]-(signrow[u][l]+signrow[v][l])/2;
            int Z=z[i]-(signrow[u][j]*signrow[u][l]+signrow[v][j]*signrow[v][l])/2;
            ans-=I(a[u])*a[v]*n*(k-2)*((n-1)*E2(n-1,X,Y,Z)+(k==3?0:(NUM+(k-4)*SLOPE+EXTRA*max(0,k-18))*D2n(n-1,X,Y,Z)));
        }
    }
    return ans;
}
struct Stats{long long count=0,bad=0,rootOK=0,nodes=0,positive=0,excluded=0;int depth=0;};
int lower;
bool split(const Space& s, const vector<I>& c,int j,int n,int dep,Index off,Stats& st){
    ++st.nodes;st.depth=max(st.depth,dep);
    if(*min_element(c.begin(),c.end())>=0){
        st.positive++;if(!dep)st.rootOK++;
        return true;
    }
    if(n>=lower && c[0]<0){
        if(st.bad==0){cerr<<"negative test k "<<k<<" n "<<n<<" x "<<x[0]<<' '<<x[1]<<' '<<x[2]<<" d ";
            for(int i:d)cerr<<i<<' ';cerr<<" step "<<step_t<<" offset ";
            for(int i:off)cerr<<i<<' ';cerr<<" raw "<<(long long)c[0]<<endl;}
        return false;
    }
    if(j==s.q){assert(n<lower);st.excluded++;return true;}
    if(dep>64){cerr<<"unresolved"<<endl;exit(2);}
    auto b=c;
    for(unsigned i=0;i<b.size();i++)if(s.ids[i][j])b[i]=0;
    if(!split(s,b,j+1,n,dep+1,off,st))return false;
    b=c;
    for(unsigned i=0;i<b.size();i++)if(s.above[j][i]>=0)b[i]+=c[s.above[j][i]];
    off[j]++;
    return split(s,b,j,n+1+(j==4),dep+1,off,st);
}
void check(Stats& st){
    int n=0;for(int i:d)n+=abs(i);
    assert(n%2==0);n/=2;
    const Space& s=step_t?space5:space4;
    vector<I> v;
    for(auto& t:s.ids)v.push_back(slack(t));
    // In each coordinate, forward differences at zero on the integer simplex.
    for(int j=0;j<s.q;j++)for(int r=1;r<=6;r++)for(int i=int(v.size())-1;i>=0;i--){
        auto t=s.ids[i];if(t[j]<r)continue;
        --t[j];v[i]-=v[s.loc.at(t)];
    }
    st.count++;
    if(!split(s,v,0,n,0,{},st))st.bad++;
}
int main(int argc,char**argv){
    // Fix the schedule. Optional k argument checks a single residual order.
    NUM=1020; SLOPE=20; EXTRA=5; B=28; NMIN=39;
    assert(argc==1 || argc==2);
    int high=argc==2?atoi(argv[1]):B, low=argc==2?high:3;
    assert(3<=low && high<=B);
    space4.start(4);space5.start(5);
    cout<<"k,min_n,cones,nonnegative_at_origin,nodes,nonnegative_leaves,excluded_points,depth,bad"<<endl;
    for(k=high;k>=low;k--){
        lower=NMIN-B+k; Stats st;
        for(x[0]=0;x[0]<=B-k;x[0]++)
        for(x[1]=0;x[1]<=x[0];x[1]++)
        for(x[2]=0;x[2]<=x[1];x[2]++){
            int A[4]={};
            for(int i=0;i<4;i++)for(int j=0;j<3;j++)A[i]+=signrow[i][j]*x[j];
            int lo=-*max_element(A,A+4),hi=-*min_element(A,A+4);
            for(int t=lo;t<=hi;t+=2){
                for(int i=0;i<4;i++){assert((A[i]+t)%2==0);d[i]=(A[i]+t)/2;}
                if(t==lo){step_t=-1;check(st);}
                if(t==hi){step_t=1;check(st);}
                if(lo<t&&t<hi){step_t=0;check(st);}
            }
        }
        cout<<k<<','<<lower<<','<<st.count<<','<<st.rootOK<<','<<st.nodes<<','<<st.positive<<','<<st.excluded<<','<<st.depth<<','<<st.bad<<endl;
        if(st.bad)return 1;
    }
}
