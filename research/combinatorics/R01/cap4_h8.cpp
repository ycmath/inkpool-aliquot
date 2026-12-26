// Exact finite certificate for perfect 4-color trees with H <= 8, T <= 2H-4.
// Build: c++ -std=c++17 -O3 cap4_h8.cpp -o cap4 && ./cap4
// No balance constraint. Colors fixed; unordered children, repeated allowed.
#include <array>
#include <cassert>
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
using Counts = array<array<int,16>,16>;
struct Tree {
    Counts p{};   // p[I][d] counts selections with one leaf of each color in nonempty mask I, d internal vertices
    int h=0;
    array<int,4> cell{};  // at most 4 cells through height 4
    Tree(int c) { p[1<<c][0]=1; }
    Tree(const Tree& a, const Tree& b) : h(a.h+1) {
        assert(a.h==b.h && h<=4);
        if (h>2) {
            int n=1<<(h-3);
            for(int i=0;i<n;++i) {cell[i]=a.cell[i]; cell[i+n]=b.cell[i];}
        }
        for(int s=1;s<16;s++) {
            for(int d=0;d<=14;++d) p[s][d+1]=a.p[s][d]+b.p[s][d];
            for(int j=(s-1)&s;j;j=(j-1)&s)
                for(int u=0;u<=7;u++) if(a.p[j][u])
                    for(int v=0;v<=7;v++)
                        p[s][u+v+1]+=a.p[j][u]*b.p[s^j][v];
        }
    }
    int A(int T) const {
        int a=0;
        for(int d=0;d<=T+3;++d) a+=p[15][d];
        return a;
    }
    int norm2() const {
        int s=0;
        for(int m: {3,5,6,9,10,12}) s+=p[m][h]*p[m][h];
        return s;
    }
    bool oneMatching() const {
        for(int m: {3,5,6}) if(p[m][h]==(1<<(h-2)) && p[15^m][h]==(1<<(h-2)))
            return true;
        return false;
    }
};

int D(const Tree& a,const Tree& b,int j) {
    assert(a.h==b.h && a.h==j+1);
    int v=0;
    for(int m=1;m<15;++m) {
        int u=15^m;
        for(int i=j+1;i<=2*j+1;++i)
            for(int k=j+1;k<=3*j+2-i;++k) v+=a.p[m][i]*b.p[u][k];
        if(m==3||m==5||m==6||m==9||m==10||m==12) v+=a.p[m][j+1]*b.p[m][j+1];
    }
    return v;
}
short d1[55][55],d2[1540][1540];
template<std::size_t N> void fillD(short (&d)[N][N], const vector<Tree>& v, int j){
    assert(v.size()==N);
    for(size_t i=0;i<N;++i) for(size_t k=0;k<N;++k) {
        int m=D(v[i],v[k],j);
        assert(m>=0&&m<32768);
        d[i][k]=m;
    }
}
struct Max {
    int val=-1, count=0, rb=0;
    void update(int a,const Tree& w) {
        if(a>val){val=a; count=rb=0;}
        if(a==val) {
            ++count;
            if(w.oneMatching() && w.A(w.h-2)==(1<<(w.h-2))) ++rb;
        }
    }
};
int witness(int h) {
    // Interleaving, evaluated by an independent uncompressed recurrence.
    using Row = array<array<int,40>,16>;
    Row a[4]{};
    for(int i=0;i<4;++i) a[i][1<<i][0]=1;
    for(int k=1;k<=h;++k) {
        Row b[4]{};
        for(int i=0;i<4;++i) {
            const Row &l=a[i],&r=a[(i+(1<<(k-1)))%4];
            for(int m=1;m<16;++m) {
                for(int u=0;u<39;++u) b[i][m][u+1]=l[m][u]+r[m][u];
                for(int j=(m-1)&m;j;j=(j-1)&m)
                    for(int u=0;u<39;++u) for(int v=0;u+v<39;++v) b[i][m][u+v+1]+=l[j][u]*r[m^j][v];
            }
        }
        for(int i=0;i<4;++i) a[i]=b[i];
    }
    int ans=0;
    for(int u=0;u<=2*h-1;++u) ans+=a[0][15][u];
    return ans;
}

struct vec {
  short x[6], y[6], z[6], s[6], c[4], t[4];
  int w;
  vec(const Tree&a,int value): w(value) {
    int i=0;
    for(int m:{3,5,6,9,10,12}) {
        x[i]=a.p[m][4]; y[i]=a.p[m][5]; z[i]=a.p[m][6]; s[i]=x[i]+y[i]+z[i]+a.p[m][7]; ++i;
    }
    i=0;
    for(int m:{1,2,4,8}){
        c[i]=a.p[m][4]; t[i]=a.p[15^m][5]+a.p[15^m][6]+a.p[15^m][7]; ++i;
    }
  }
  int d(const vec& b) const {
    int k=0;
    for(int i=0;i<4;++i) k+=c[i]*b.t[i]+t[i]*b.c[i];
    for(int i=0;i<6;++i) k+=x[i]*b.x[i]+x[i]*(b.s[5-i]-b.x[5-i])+s[i]*b.x[5-i]+y[i]*(b.y[5-i]+b.z[5-i])+z[i]*b.y[5-i];
    return k;
  }
};
vector<vec> vs;
int main() {
    vector<Tree> all={Tree(0),Tree(1),Tree(2),Tree(3)};
    for(int h=1;h<=4;++h) {
        vector<Tree> next;
        Max direct,F,E,G;
        int n=0;
        for(size_t i=0;i<all.size();++i)for(size_t j=i;j<all.size();++j) {
            Tree w(all[i],all[j]);
            if(h==2) w.cell[0]=n;
            ++n;
            if(h<4) next.push_back(w);
            if(h<2) continue;
            direct.update(w.A(2*h-4),w);
            F.update(2*w.A(2*h-3)+w.norm2(),w);
            if(h==4) {
                int s1=0,s2=0;
                for(int v=0;v<55;++v) {
                    int z=0;
                    for(int u:w.cell) z+=d1[u][v];
                    s1=max(s1,z);
                }
                for(int v=0;v<1540;++v) s2=max(s2,d2[i][v]+d2[j][v]);
                E.update(2*w.A(6)+w.norm2()+4*s1,w);
                vs.emplace_back(w,2*w.A(8)+w.norm2()+16*s1+4*s2); G.update(2*w.A(7)+w.norm2()+8*s1+2*s2,w);
            }
        }
        if(h==2) fillD(d1,next,1);
        if(h==3) fillD(d2,next,2);
        if(h>=2) {
            cout<<"h="<<h<<" orbits="<<n<<" maxA="<<direct.val<<" maxF="<<F.val<<" eqF="<<F.count<<"\n";
            assert(witness(h)==direct.val&&witness(h+1)==F.val);
            if(h==4) {
                cout<<"maxE="<<E.val<<" eqE="<<E.count<<" eqE_rainbow_matching="<<E.rb<<"\n";
                cout<<"maxG="<<G.val<<" eqG="<<G.count<<" eqG_rainbow_matching="<<G.rb<<"\n";
                assert(E.val==496&&E.count==3&&E.rb==3);
                assert(G.val==1328&&G.count==3&&G.rb==3);
                cout<<"H6 cap8 upper="<<2*E.val<<" witness="<<witness(6)<<"\n";
                cout<<"H7 cap10 upper="<<4*G.val<<" witness="<<witness(7)<<"\n";
                assert(2*E.val==witness(6)&&4*G.val==witness(7));
            }
        }
        all.swap(next);
    }


 // H8 uses coupled height-4 blocks. Bound w(P)+w(Q)+2D3(P,Q).
 // x,y,z contain pair counts at internal heights 4,5,6. s is all pairs.
 // c is the singleton vector, t counts triples with d<=7 by missing color.
 // With J the complementary-pair permutation, yJ(y'+z')+zJy'
 // is (y+z)J(y'+z')-zJz'. Center the last term at 4 ones.
 // Cauchy on x(I-J)x', (y+z)J(y'+z'), and -(z-4)J(z'-4)
 // gives the separable bound val(P,cQ)+val(Q,cP).
 const int target=3424;
 assert(witness(8)==8*target);
 vector<array<int,4>> colors;
 for(int i=0;i<=16;++i)for(int j=0;j<=16-i;++j)for(int k=0;k<=16-i-j;++k)colors.push_back({i,j,k,16-i-j-k});
 int N=colors.size();
 vector<vector<int>> V(N,vector<int>(N,-1000000));
 vector<vector<vec>> bucket(N);
 for(const auto&p:vs) {
    array<int,4> m={p.c[0],p.c[1],p.c[2],p.c[3]};
    int e=lower_bound(colors.begin(),colors.end(),m)-colors.begin();
    bucket[e].push_back(p);
 }
 auto val=[&](const vec&p,int b){
    int u=p.w;
    for(int i=0;i<6;++i) {
       int l=p.y[i]+p.z[i],d=p.z[i]-4;
       u+=p.x[i]*(p.x[i]-p.x[5-i])+l*l-8*p.z[i]+16+d*d;
    }
    auto&m=colors[b]; int val=u;
    for(int i=0;i<4;++i) val+=2*p.t[i]*m[i];
    for(int i=0;i<4;++i)for(int j=i+1;j<4;++j) {
       int g=(1<<i)+(1<<j); int k=g==3?5:g==5?4:g==9?2:g==6?3:g==10?1:0;
       val+=2*p.x[k]*m[i]*m[j];
    }
    return val;
 };

 for(int a=0;a<N;++a)if(is_sorted(colors[a].begin(),colors[a].end()))
   for(const auto&p:bucket[a])for(int b=0;b<N;++b)
      V[a][b]=max(V[a][b],val(p,b));
 // Group by ordered color populations; sort the first vector by symmetry.
 // Sorting the other vector applies the same color permutation to both.
 int top=0,fail=0;long long deals=0,tries=0;
 for(int a=0;a<N;++a)if(is_sorted(colors[a].begin(),colors[a].end()))for(int b=0;b<N;++b) {
    auto e=colors[a], f=colors[b];
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(f[j]<f[i]){swap(f[i],f[j]);swap(e[i],e[j]);}
    int c=lower_bound(colors.begin(),colors.end(),f)-colors.begin();
    int d=lower_bound(colors.begin(),colors.end(),e)-colors.begin();
    int score=V[a][b]+V[c][d];
    top=max(top,score);
    if(score>2*target){
     ++fail;
     vector<pair<int,int>> P,Q;
     for(int i=0;i<bucket[a].size();i++) if(val(bucket[a][i],b)+V[c][d]>2*target) P.emplace_back(val(bucket[a][i],b),i);
     for(int i=0;i<bucket[b].size();i++) if(val(bucket[b][i],a)+V[a][b]>2*target) Q.emplace_back(val(bucket[b][i],a),i);
     sort(Q.rbegin(),Q.rend());
     deals+=(long long)P.size()*Q.size();
     for(auto i:P)for(auto j:Q) {
       if(i.first+j.first<=2*target)break;
       ++tries;
       const auto&p=bucket[a][i.second]; const auto&q=bucket[b][j.second];
       assert(p.w+q.w+2*p.d(q)<=2*target);
     }
   }
 }
 cout<<"H8 max relaxation="<<top<<" threshold="<<2*target<<" unresolved population pairs="<<fail<<" candidate pairs="<<deals<<" exact residual checks="<<tries<<endl;
 cout<<"H8 cap12 upper="<<8*target<<" witness="<<witness(8)<<endl;
}
