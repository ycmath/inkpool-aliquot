#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int m;
struct Pair {int a,b,c,d,t,u;ll J;};
ll base;
ll target;
ll den;

ll count1,count2,count3,count4,count5,eq;
ll eqoff;
ll minD;
string best;
int p[4][4],z[4],d[4][4];
const int ed[6][2]={{0,1},{2,3},{0,2},{1,3},{0,3},{1,2}};
string desc(int w){
 stringstream t;
 for(auto &k:ed)t<<p[k[0]][k[1]]<<" ";
 for(int i:z)t<<i<<" ";
 t<<w;
 return t.str();
}
void scan(int a,int b,int c,int d1,int e,int f,ll D) {
  count2++;

  int v[]={a,b,c,d1,e,f};
  for(int r=0;r<6;r++){
    int i=ed[r][0],j=ed[r][1]; p[i][j]=p[j][i]=v[r];d[i][j]=d[j][i]=(m-abs(v[r]))/2;
  }
  int tc[4]={},zlim[4]={},ell[4]={};
  ll triangles=0;
  for(int i=0;i<4;i++){
     int x=p[(i+1)%4][(i+2)%4],y=p[(i+2)%4][(i+3)%4],q=p[(i+1)%4][(i+3)%4];
     int t=m+x+y+q;
     int low=min({t,m+2*x-x-y-q,m+2*y-x-y-q,m+2*q-x-y-q});
     if(low<0)return;
     tc[i]=t%4;zlim[i]=low;
     triangles+=x*y*q;
     for(int j=0;j<4;j++)ell[i]+=abs(p[i][j]);
  }
  if(D==8){
    for(int i=0;i<6;i+=2) if(d[ed[i][0]][ed[i][1]]+d[ed[i+1][0]][ed[i+1][1]]==0)return;
  }
  count3++;
  ll R=0,Y=0;
  for(int i:v)R+=i*i,Y+=i;
  int h=a*b+c*d1+e*f;
  ll constpart=base+(-m*m+12*m-6)*R-4*m*triangles+(a*b)*(a*b)+(c*d1)*(c*d1)+(e*f)*(e*f)+4*(a*b*c*d1+a*b*e*f+c*d1*e*f);
  ll zlo=0;
  for(int i=0;i<4;i++)zlo+=min(0,4*m+6-4*ell[i])*zlim[i]*zlim[i];
  for(int w=-m;w<=m;w+=2) {
    if((m+Y+tc[0]+tc[1]+tc[2]+tc[3]+w)%4)continue;
    ll J0=constpart-12*h*w+18*w*w;
    if((J0+zlo)*den>D*target)continue;
    int E[8];
    bool ok=true;
    for(int j=0;j<8;j++){
        int u=m+(__builtin_parity(j)?-w:w);
        for(int r=0;r<6;r++)u+=(((j>>ed[r][0])^(j>>ed[r][1]))&1)?-v[r]:v[r];
        if(u<0){ok=false;break;}
        E[j]=u;
    }
    if(!ok)continue;
    count4++;
    for(z[0]=-zlim[0];z[0]<=zlim[0];z[0]+=4)
    for(z[1]=-zlim[1];z[1]<=zlim[1];z[1]+=4)
    for(z[2]=-zlim[2];z[2]<=zlim[2];z[2]+=4)
    for(z[3]=-zlim[3];z[3]<=zlim[3];z[3]+=4){
       bool ok2=true;
       for(int j=0;j<8;j++){
          int u=z[3]; for(int i=0;i<3;i++)u+=((j>>i)&1)?-z[i]:z[i];
          if((E[j]-u)%8|| (E[j]+u)%8||E[j]<abs(u)){ok2=false;break;}
       }
       if(!ok2)continue;
       count5++;
       ll J=J0;
       for(int i=0;i<4;i++){
           J+=(4*m+6)*z[i]*z[i];
           for(int j=0;j<i;j++)J-=8*p[i][j]*z[i]*z[j];
       }
       if(J*den<=D*target) {
          eq++;
          if(m%2){
             int sigma=m%4==1?1:-1;
             for(int i:z)assert(i==0);
             assert(triangles==4*sigma);
             int dist=m%8==1?0:(m%8==5?4:2);
             assert(abs(w-h/3)==dist);
          } else {
             for(int i:z)assert(abs(i)==m%4);
             assert(abs(w)==min(m%8,8-m%8));
          }
          if(R>6*(m%2))eqoff++;
          if(J*den-D*target<minD){
             minD=J*den-D*target;best=desc(w)+" | "+to_string(J)+" / "+to_string(D);
          }
       }
    }
  }
}
int main() {
 int expected[]={1,1,16,1,2,2,16,1};
 for(m=4;m<=64;m++){
  base=7LL*m*m*m*m-36*m*m*m+18*m*m;
  int k=m%2,sign=(m%4==1?1:-1);
  den=3*(m-k)*(m-k);
  target=base;
  if(!k)target+=(m%4==2?16*(4*m+6):0)+18*min(m%8,8-m%8)*min(m%8,8-m%8);
  else target+=-6*m*m+(72-16*sign)*m-39+18*(m%8==5?16:m%8==1?0:4);
  vector<Pair> U;
  for(int a=0;a<=m/2;a++)for(int b=a;b<=m/2;b++){
     int c=m-2*a,d=m-2*b,t=c+d;
     int j=2*a;
     ll v=4LL*a*b*(7*(m+c)*(m+d)-36*(m+t)-16*t)-72LL*c*d*j;
     U.push_back({a,b,c,d,t,4*a*b,v});
  }
  count1=count2=count3=count4=count5=eq=eqoff=0;
  minD=LLONG_MAX;
  for(int i=0;i<U.size();i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){
    // J for a pairing stores three times the lower bound in the text.
    auto x=U[i],y=U[j],z1=U[k];ll D=x.u+y.u+z1.u;
    if(!D||(x.J+y.J+z1.J)*den>3*target*D)continue;
    count1++;
    for(int rot=0;rot<(z1.c==z1.d?1:2);rot++)for(int l:{1,-1})for(int n:{1,-1})for(int p:{1,-1}){
        int e=rot?z1.d:z1.c,f=rot?z1.c:z1.d;
        if((!x.d&&l<0)||(!y.d&&n<0)||(!f&&p<0))continue;
        scan(x.c,x.d*l,y.c,y.d*n,e,f*p,D);
    }
  }
  assert(minD==0 && eqoff==0 && eq==expected[m%8]);
  cout<<m<<" "<<target<<"/"<<den<<" "<<count1<<" "<<count2<<" "<<count3<<" "<<count4<<" "<<count5<<" "<<eq<<" "<<eqoff<<" "<<minD<<" "<<best<<"\n"<<flush;
 }
}
