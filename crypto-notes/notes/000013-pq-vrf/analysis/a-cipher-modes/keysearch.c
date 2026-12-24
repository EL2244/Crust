// The interpolated key search on our Ascon mode, at full width, with the key unknown in N columns.
// usage: keysearch N F B TRIALS attacks F + 2 + B rounds from one value. N = 64, F = 6, B = 4 would be the full attack.
// With N = 0 it only measures the filter on random 128-bit keys.
// The search needs the whole 320-bit output, which our mode shows and Ascon's standard modes do not, and it still visits every key.
#include "ascon.h"
static int N,F,B,R,col[64]; static u64 h[5],y[5],base[2],size[65][65],xors,evals,passed,found[2],hits;
static void value(u64*x,const u64*k){memcpy(x,h,40);x[1]^=k[0];x[2]^=k[1];FOR(r,R){x[2]^=RC(r);SBOX(u64,x)if(r<R-1)LAM(x,1)}x[3]^=k[0];x[4]^=k[1];}
// Each S-box output is a product of two linear forms plus a third. So five bits after round F + 1 need 30 linear forms after round F.
#define FACTORS(x) {{x[1],x[0]^x[2]^x[4]},{x[1]^x[2],x[1]^x[3]},{x[3],x[4]},{x[0],x[3]^x[4]},{x[1],x[0]^x[4]}}
static uint32_t forward(const u64*k){u64 x[5],s[5];memcpy(x,h,40);x[1]^=k[0];x[2]^=k[1];FOR(r,F)ROUND(u64,x,r)x[2]^=RC(F);memcpy(s,x,40);SBOX(u64,s)
  u64 f[5][2]=FACTORS(x);uint32_t o=0;
  UFOR(i,5){u64 l=s[i]^f[i][0]&f[i][1];o|=(x[i]&1)<<i|((l^l>>ROT[i][0]^l>>ROT[i][1])&1)<<5+i;UFOR(a,2)UFOR(b,2)o|=(f[i][b]>>ROT[i][a]&1)<<10+10*a+5*b+i;}return o;}
static uint32_t backward(const u64*k){u64 x[5];memcpy(x,y,40);x[3]^=k[0];x[4]^=k[1];FOR(r,B)BACK(u64,x,R-1-r)uint32_t o=0;UFOR(i,5)o|=(x[i]&1)<<i;return o;}
static int centre[32],sbox[32];
static int filter(uint32_t a,uint32_t b){return sbox[(centre[a&31]^a>>5^a>>10&a>>15^a>>20&a>>25)&31]==b;}
// A polynomial in n columns, of degree d, is f0 + sum over a of [last column = a]*f_a, stored in that order.
static u64 SZ(int n,int d){return d<0?0:size[n][d>n?n:d];}
static void addin(uint32_t*to,int dt,const uint32_t*from,int df,int n){if(dt<0||df<0)return;
  if(dt>=n&&df>=n){FOR(i,size[n][n])to[i]^=from[i];xors+=size[n][n];return;}
  addin(to,dt,from,df,n-1);FOR(a,3)addin(to+SZ(n-1,dt)+a*SZ(n-1,dt-1),dt-1,from+SZ(n-1,df)+a*SZ(n-1,df-1),df-1,n-1);}
#define STEP(k,n,a) (u64[2]){k[0]^(u64)((a)&1)<<col[n-1],k[1]^(u64)((a)>>1)<<col[n-1]}
static void interpolate(uint32_t*p,int n,int d,const u64*k,uint32_t(*f)(const u64*)){if(!n||!d){*p=f(k);evals++;return;}
  interpolate(p,n-1,d,k,f);FOR(a,3){uint32_t*q=p+SZ(n-1,d)+a*SZ(n-1,d-1);interpolate(q,n-1,d-1,STEP(k,n,a+1),f);addin(q,d-1,p,d,n-1);}}
static uint32_t*T[2][65]; static int deg[2]; static u64 work[2];
static void search(int n,const u64*k){
  if(!n){if(filter(*T[0][0],*T[1][0])){u64 x[5];passed++;value(x,k);if(!memcmp(x,y,40))hits++,memcpy(found,k,16);}return;}
  FOR(a,4){FOR(s,2){int d=deg[s];memcpy(T[s][n-1],T[s][n],4*SZ(n-1,d));xors=0;if(a)addin(T[s][n-1],d,T[s][n]+SZ(n-1,d)+(a-1)*SZ(n-1,d-1),d-1,n-1);work[s]+=xors;}
    search(n-1,STEP(k,n,a));}}
int main(int c,char**v){selftest();N=atoi(v[1]);F=atoi(v[2]);B=atoi(v[3]);R=F+2+B;int trials=atoi(v[4]),ok=0;deg[0]=1<<F-1;deg[1]=1;FOR(i,B-1)deg[1]*=3;
  FOR(a,32){u64 x[5];FOR(i,5)x[i]=a>>i&1;u64 f[5][2]=FACTORS(x);x[2]^=RC(F+1);SBOX(u64,x)FOR(i,5)centre[a]|=(f[i][0]&f[i][1])<<i,sbox[a]|=(x[i]&1)<<i;}
  FOR(n,N+1)FOR(d,n+1)size[n][d]=n?SZ(n-1,d)+3*SZ(n-1,d-1):1;
  FOR(s,2)FOR(n,N+1)T[s][n]=malloc(4*SZ(n,deg[s]));
  FOR(t,trials){u64 k[2]={rnd(),rnd()},m=0;FOR(i,5)h[i]=rnd();value(y,k);
    if(!N){ok+=filter(forward(k),backward(k));k[0]=rnd();k[1]=rnd();passed+=filter(forward(k),backward(k));continue;}
    FOR(i,N){do col[i]=rnd()%64;while(m>>col[i]&1);m|=1ul<<col[i];}FOR(i,2)base[i]=k[i]&~m;
    interpolate(T[0][N],N,deg[0],base,forward);interpolate(T[1][N],N,deg[1],base,backward);hits=0;search(N,base);ok+=hits==1&&!memcmp(found,k,16);}
  double keys=trials*(double)(1ul<<2*N);
  printf("%s%d rounds, %d key bits: right key kept %d of %d; wrong keys pass 1 in %.2f",N?"":"filter only, no search: ",R,N?2*N:128,ok,trials,keys/passed);
  if(N)printf("; XORs a key and polynomial %.3f and %.3f (degrees %d and %d); interpolation points a key %.4f",work[0]/keys,work[1]/keys,deg[0],deg[1],evals/keys);puts("");}
