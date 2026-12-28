// Check the finite part of the three-variable strict monotonicity proof.
// g++ -O3 -std=c++17 verify_monotonicity.cpp -o verify && ./verify
// Optional arguments give the inclusive range of m, e.g. ./verify 1 25.
// Arithmetic is integral throughout. A successful run returns 0.
// A failed upper bound leaves the case unresolved, and is not a counterexample.
#include <algorithm>
#include <cassert>
#include <iostream>

#include <string>


using namespace std;
using Z=long long;
using Wide=__int128;
constexpr Z Q=10000;
Z t(Z n){return n*(n+1)/2;}
Z H(Z n){return n*(n+1)*(n+2)/6;}
Z h(Z n){return (n-1)*n*(n+1)*(n+2)/24;}
Z ceildiv(Z n,Z d){return (n+d-1)/d;}
Z sqrtup(Z n){
 assert(n>=0 && n<1000000000000000000LL);
 Z lo=0,hi=1000000000;
 while(lo<hi){
  Z x=(lo+hi)/2;
  if(x*x>=n)hi=x;else lo=x+1;
 }
 return lo;
}
Z L(Z m,Z d,Z q){return H(d)-H(d-m)+q*(d+1)-q*(q-1)/2;}
Z P(Z m,Z q){return q*(m-q)*(m+2)/2;}
struct Bound{
 Z m,r,D,q,s1,l,F1,G,Bmid;
 Z cnt[8]={};
 // A nonnegative, T an upper bound on A+B; K positive threshold
 bool power(Z K,Z A,Z T,Z factor){
  return K>0 && 2*Wide(K)*K*K>factor*Wide(A)*A*T*T;
 }
 // Test the one-direction bound with discrete column weights.
 bool discrete(Z K,Z A,Z B,Z v){
  // fixed-point upper bounds, scale Q. Only used on small inputs.
  if(m>100 || A>100000)return false;
  Z M[110],lam[110]={};
  for(Z j=1;j<m;j++) M[j]=ceildiv(j*Q+sqrtup((8*j*A+j*j)*Q*Q),2);
  for(Z d=1;d<m;d++){
   Z y=ceildiv(M[d],d+1),c=0,s=0;
   for(Z j=m-1;j>=0;j--){
    if(j)lam[j]=max(0LL,Q-y*(j+1)*Q/M[j]);
    c=max(c,j*lam[j]+s);
    s+=lam[j];
   }
   if(c*A+y*(A+B)+max(0LL,y-c-Q)*v<K*Q)return true;
  }
  return false;
 }
 // The last block of balanced widths when c=1.
 bool endblock(Z K,Z A,Z p,Z v){
  Z a=2*v/(m-p);
  if(A>10000)return false;
  Z j=m-1,M=ceildiv(j*Q+sqrtup((8*j*A+j*j)*Q*Q),2);
  for(Z k=max(1LL,p+a);k<m-a;k++){
   Z n=k-p-a+1;
   if(Wide(k-1)*A*Q*n+Wide(M-(k-1)*Q)*A+Wide(M)*(a+1)*n<Wide(K)*Q*n)return true;
  }
  return false;
 }
 Z w[32]={},e[32]={},b[32]={},a[32]={},complete=0,fallback=0;
 // For each width vector list possible excesses and apply the target loss.
 bool enumerateE(Z i,Z n,Z budget){
  if(i==m){
   ++complete;
   for(Z j=0;j<m;j++){
    a[j]=0;
    while(t(a[j]+1)<=e[j]) ++a[j];
    b[j]=t(w[j]-1)+e[j]-(j+1==m?0:t(w[j+1])+e[j+1]);
   }
   Z loss=0;
   for(Z j=1;j<m;j++)for(Z k=0;k<j;k++){
    Z z=e[k]+e[j];
    loss+=max(0LL,z-(1+a[k])*b[j]);
   }
   return loss>budget;
  }
  Z hi=n;
  if(i)hi=min(hi,e[i-1]*w[i]/(w[i]+1)+(w[i-1]-w[i]-1)*w[i]);
  for(Z v=(i==m-1?n:0);v<=hi;v++){
   e[i]=v;
   if(!enumerateE(i+1,n-v,budget))return false;
  }
  return true;
 }
 // Enumerate the strictly decreasing positive widths with sum s.
 bool enumerateW(Z i,Z s,Z n,Z budget){
  if(i==m)return s!=0 || enumerateE(0,n,budget);
  Z hi=s-t(m-i-1);
  if(i)hi=min(hi,w[i-1]-1);
  for(Z v=m-i;v<=hi && t(v)+H(m-i-1)<=n;v++){
   if((m-i)*v-t(m-i-1)<s)continue;
   Z p=0;
   for(Z k=0;k<i;k++)p+=t(w[k]-v)-t(i-k);
   w[i]=v;
   if(p<=budget&&!enumerateW(i+1,s-v,n-t(v),budget-p))return false;
  }
  return true;
 }
 // Test an interval of possible width sums, with a fixed endpoint length.
 void interval(Z i,Z j){
  if(i>j)return;
  ++cnt[0];
  // A is largest at i, K smallest at j.
  Z c=(i-t(m))/m,p=i-t(m)-c*m;
  Z A=l-L(m,m+c,p);
  if(A<=0)return;
  Z C=(j-t(m))/m,u=j-t(m)-C*m;
  Z K=F1-((m-1)*L(m,m+C,u)-h(m)-P(m,u));
  Z B=m*t(C+1)+m*m/4;
  if(c==C){
   Z x=clamp((m+C+1)/2,p,u);
   B=m*t(c)+x*(m+c+1-x);
  }
  assert(A<=200000000 && A+B<=500000000 && A+Bmid<=500000000 && K<=200000000000LL);
  if(power(K-A-B,A,A+B,9)){++cnt[1];return;}
  if(power(K-3*A-2*Bmid,A,A+Bmid,72)){++cnt[2];return;}
  if(j>i){
   Z x=(i+j)/2;
   interval(i,x);interval(x+1,j);return;
  }
  Z gap=G-P(m,p);
  if(gap<0){++cnt[3];return;}
  Z v=min(A,gap/m);
  if(c==1&&endblock(K,A,p,v)){++cnt[4];return;}
  if(discrete(K,A,B,v)){++cnt[5];return;}
  ++fallback; if(m<=30 && enumerateW(0,i,l,G))return;
  if(++cnt[6]<=6)cout<<"unresolved "<<m<<" D q "<<D<<" "<<q<<" c p "<<c<<" "<<p<<" A "<<A<<" K "<<K<<" G-P "<<gap<<endl;
 }
 // Loop over the r=m+1 comparison shapes and use the largest length in each block.
 void run(Z m0){
  m=m0;r=m+1;
  for(D=r;D<4*r;D++){
   Z maxG=(r+2)*r*r/8+m*D-L(r,D,0)+H(m);
   if(maxG<0)break;
   for(q=0;q<r;q++){
    l=L(r,D,q)+D-q;
    F1=m*(l-D+q)-h(r)-P(r,q);
    G=(m-1)*l-h(m)-F1;
    if(G<0)continue;
    ++cnt[7];
    s1=t(r)+(D-r)*r+q;
    Z J=2*G/(m+2),U=(s1-1-t(m)+J)/m;
    Bmid=J+2*U*J/m;
    interval(t(m),s1-1);
   }
  }
  if(cnt[6]){
   cout<<"m "<<m<<" fb "<<fallback<<" tables "<<complete<<"  ";
   for(auto v:cnt)cout<<" "<<v;
   cout<<endl;
  }
 }
};
// Small normalized slack, m>=1000. The three columns are c_min,
// c_max (zero denotes infinity) and the lower bound for z.
// All linear expressions are scaled by S. The common multiplier in
// the cubed inequality is 2*16^2*S^3.
bool normalized_boxes(){
 constexpr Z S=400000;
 const int rows[][3]={{2,2,3},{3,10,3},{11,30,11},{31,0,31}};
 for(auto &row:rows){
  Z c=row[0],d=row[1],z=row[2];
  Z beta=d? S/4 + t(d+1)*(S/1000) : S/2;
  for(Z j=0;j<2560;j++){
   Z lower=499*max(400*z,25*j+400*c-488);
   Z a=(j+1)*(S/16000); // S times a_right / 1000
   Z slack=lower-(d?a+beta:3*a+2*beta);
   if(slack<=0 ||
      Wide(512)*slack*slack*slack<=Wide(d?9:72)*(j+1)*(j+1)*(a+beta)*(a+beta)*S)
     return false;
  }
 }
 return true;
}

int main(int argc,char**argv){
 if(!normalized_boxes())return 3;
 cout<<"normalized intervals checked: 10240"<<endl;
 int lo=argc>1?stoi(argv[1]):1,hi=argc>2?stoi(argv[2]):999;
 if(lo<1||hi>999||lo>hi)return 2;
 Z unresolved=0,tables=0,fallback=0,c[8]={};
 for(int m=lo;m<=hi;m++){
  Bound x;
  x.run(m);
  unresolved+=x.cnt[6];
  tables+=x.complete;
  fallback+=x.fallback;
  for(int j=0;j<8;j++)c[j]+=x.cnt[j];
 }
 cout<<"blocks with G>=0: "<<c[7]<<"\nintervals visited: "<<c[0]
     <<"\nfirst power test: "<<c[1]<<"\nsecond power test: "<<c[2]
     <<"\npenalty: "<<c[3]<<"\nlast block: "<<c[4]<<"\ndiscrete: "<<c[5]
     <<"\nenumerated sums: "<<fallback<<"\ntables checked: "<<tables<<endl;
 cout<<"range "<<lo<<" .. "<<hi<<" unresolved "<<unresolved<<endl;
 return unresolved?1:0;
}
