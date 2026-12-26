// Deterministic certificate for arbitrary balanced rows on at most six slots.
// g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined six.cpp -o six
// ./six > six.csv
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
using namespace std;
#ifdef NDEBUG
#error Keep assertions
#endif
using I = long long;
int n, count_by_word[16], sign_product[16][16];
I tested, scale[5], maxima[5];

// Inclusion-exclusion on equality patterns, splitting off the cycle
// of the smallest row index. q is the vector of omitted-color row sums.
I injection_sum(int mask, const int q[16]) {
    if (!mask) return 1;
    const int r = mask & (mask-1);
    const int mobius[4] = {1,-1,2,-6};
    I sum = 0;
    for (int a = r; ; a = (a-1)&r) {
        sum += mobius[__builtin_popcount(a)] * q[(mask^r)|a] * injection_sum(r^a,q);
        if (!a) return sum;
    }
}

// Each omitted color in pattern x gives the same five w-values.
// Test both signs after summing the absolute value over all colors.
void evaluate() {
    ++tested;
    int f[16] = {};
    for (int x=0; x<16; ++x) if (count_by_word[x])
        for (int a=0; a<16; ++a) f[a] += count_by_word[x]*sign_product[x][a];
    assert(f[0]==n);
    for (int a : {1,2,4,8}) assert(!f[a]);
    I val[5][2] = {};
    for (int x=0; x<16; ++x) if (count_by_word[x]) {
        int q[16];
        for (int a=0; a<16; ++a) q[a]=f[a]-sign_product[x][a];
        I w[5];
        for (int j=0; j<=4; ++j) w[j]=injection_sum((1<<j)-1,q)*scale[j];
        for (int j=1; j<=4; ++j) for (int t=0; t<2; ++t)
            val[j][t] += count_by_word[x]*abs(w[j]+(1-2*t)*w[j-1]);
    }
    for (int j=1; j<=4; ++j) for (int t=0; t<2; ++t)
        maxima[j]=max(maxima[j],val[j][t]);
}

// Refine each column type by the next row, allocating exactly n/2 minus signs.
// Iterating over all integer splits enumerates all labeled-row multisets of columns.
void generate(int cells,int i,int need,int left) {
    if (i==cells) {
        assert(!left && !need);
        if (cells==8) evaluate(); else generate(2*cells,0,n/2,n);
        return;
    }
    int a=count_by_word[i]; left-=a;
    for (int j=max(0,need-left); j<=min(need,a); ++j) {
        count_by_word[i]=a-j; count_by_word[i+cells]=j;
        generate(cells,i+1,need-j,left);
    }
    count_by_word[i]=a; count_by_word[i+cells]=0;
}
int main() {
    for (int x=0; x<16; ++x) for (int a=0; a<16; ++a)
        sign_product[x][a]=1-2*(__builtin_popcount(x&a)%2);
    cout<<"n,tables,limit,max01,max12,max23,max34"<<endl;
    I p=2,q=1; // p/q = pi*m_1 at n=2, then updated by n/(n+1)
    for (n=2; n<=24; n+=2) {
        if (n>=10) {
            // Use pi<=355/113 to inflate both odd coefficients (except at n=10).
            I p1=(n-1)*p*113, q1=q*355, g=gcd(p1,q1);
            p1/=g; q1/=g;
            I p3=p1*2*(n-3), q3=q1;
            if (n==10) {
                p1=4*(n-1); q1=21;
                p3=(n-1)*(n-2)*(n-3); q3=14;
            }
            I base=lcm(p1,lcm(p3,3LL*(n-2)*(n-4)));
            scale[0]=base; scale[1]=base/p1*q1; scale[2]=base/(n-2);
            scale[3]=base/p3*q3; scale[4]=base/(3*(n-2)*(n-4));
            tested=0; for (int k=0; k<=4; ++k) maxima[k]=0;
            count_by_word[0]=n;
            generate(1,0,n/2,n);
            cout<<n<<","<<tested<<","<<base*n;
            for (int j=1; j<=4; ++j) {
                assert(maxima[j]<=base*n);
                cout<<","<<maxima[j];
            }
            cout<<endl;
        }
        p*=n; q*=n+1; I g=gcd(p,q); p/=g; q/=g;
    }
}
