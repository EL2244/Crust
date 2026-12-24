// The lottery and the clocked signature at full size, written from the design's README, with its own hash format.
// Hashes are SHA-256 compressions on word-aligned blocks. The block counts equal those of the padded hash in ref.py.
// The owner computes its schedule in one lane; the verifier uses sixteen. Gaps use doubles, with no exact fallback.
// gcc -O3 -march=native -fno-strict-aliasing -w own.c -lcrypto -lm
#include "../../model/bench/prims.h"
#include <math.h>
#include <openssl/sha.h>
#define N (1<<20)
typedef struct{u32 w[8];}D; typedef u32x16 V; static const V Z0={0},LANE={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
static D I0; static V IVV[8];
static D C(D cv,const u32*m){SHA256_CTX c;u32 b[16];memcpy(c.h,&cv,32);FOR(i,16)b[i]=__builtin_bswap32(m[i]);SHA256_Transform(&c,(u8*)b);memcpy(&cv,c.h,32);return cv;}
static D step(D x){u32 m[16]={1};memcpy(m+1,&x,32);return C(I0,m);}
static D node(D a,D b){u32 m[32]={2};memcpy(m+1,&a,32);memcpy(m+9,&b,32);return C(C(I0,m),m+16);}
static D pk,acct,beac[N],X[32768],T[32]; static int W,M,E,Hh,L; static const double P=1e-3;
static void block(u32*m,int pos,D x){m[0]=3;m[1]=pos;memcpy(m+2,&pk,32);memcpy(m+10,&x,32);memcpy(m+18,&acct,32);memset(m+26,0,24);}
static D mid(int pos,D x){u32 m[32];block(m,pos,x);return C(C(I0,m),m+16);}
static D draw(D s,int e,int tag){u32 m[16]={0};memcpy(m,beac+e,32);m[8]=e;m[9]=tag;return C(s,m);}
INL double frac(u32 a,u32 b){return (((u64)a<<32|b)+.5)*0x1p-64;}
INL int gap(u32 a,u32 b){return log(frac(a,b))/log1p(-P);}
static void keygen(){int c=1<<Hh;L=N/W*M/c;FOR(k,c){D x;fill(&x,32);for(int j=L-1;j>=0;j--){X[k*L+j]=x;x=step(x);}T[c+k]=x;}
  for(int a=c-1;a;a--)T[a]=node(T[2*a],T[2*a+1]);pk=T[1];}
static int ws[2000],wp[2000],nw;
static void schedule(){nw=0;FOR(k,N/W){int t=k*W;FOR(i,M){D s=mid(k*M+i,X[k*M+i]);int hit=0;
  while(t<(k+1)*W&&!hit){int e=t/E;D u=draw(s,e,0);t+=gap(u.w[0],u.w[1]);if(t<(e+1)*E)hit=1;else t=(e+1)*E;}
  if(!hit)break;ws[nw]=t++;wp[nw++]=k*M+i;}}}
static int ticket(D*p,int pos){p[0]=X[pos];int a=(1<<Hh)+pos/L;FOR(d,Hh)p[1+d]=T[a>>d^1];return 32*(1+Hh);}
static volatile u32 value;
static int verify(int slot,const D*p){static D xs[1600];int base=slot/W*M,j=base%L,n=-1;D x=p[0];xs[0]=x;
  FOR(s,j+M){x=step(x);if(s+1<M)xs[s+1]=x;if(s<j)continue;D r=x;int a=(1<<Hh)+base/L;
    FOR(d,Hh)r=a>>d&1?node(p[1+d],r):node(r,p[1+d]);if(!memcmp(&r,&pk,32)){n=s-j+1;break;}}
  if(n<0)return 0;int t=slot/W*W;V m[32],s[8],o[8];
  if(E==1)FOR(i,n){D sd=mid(base+i,xs[n-1-i]);FOR(k,8)s[k]=Z0+sd.w[k];
    for(int hit=0;!hit;){if(t>slot)return 0;V e=(LANE+t)&(N-1);FOR(k,8)m[k]=(V)_mm512_i32gather_epi32((Z)(e*8+k),beac,4);m[8]=e;FOR(k,7)m[9+k]=Z0;
      sha16x(o,s,m);FOR(l,16){t++;if(o[0][l]>0xff000000&&!gap(o[0][l],o[1][l])){hit=1;break;}}}}
  else for(int i=0;i<n;i+=16){FOR(l,16){u32 b[32];block(b,base+i+l,xs[i+l<n?n-1-i-l:0]);FOR(k,32)m[k][l]=b[k];}
    sha16x(s,IVV,m);sha16x(s,s,m+16);FOR(k,16)m[k]=Z0+(k<8?beac[0].w[k]:0);sha16x(o,s,m);FOR(l,16)if(i+l<n)t+=gap(o[0][l],o[1][l])+1;}
  value=draw(mid(base+n-1,p[0]),slot/E,1).w[0];return t==slot+1;}
// Clocked keys: 1,024 runs of 1,024 slots, eight keys each.
// With -DLONG there are 13 chains of 1,024 values and a three-byte counter, and the verifier runs the clock in a spare lane.
#ifdef LONG
enum{NV=13,TOP=1023,CB=24};
#else
enum{NV=16,TOP=255,CB=16};
#endif
typedef struct{u32 w[4];}S; typedef struct __attribute__((packed)){S clock;u32 ctr:CB;S v[NV],path[13];}Sig;
static S salt,ST[16384],clk[8192]; static D seed[8192];
static S narrow(int tag,int a,const S*in,int n){u32 m[96]={tag,a};memcpy(m+2,&salt,16);memcpy(m+6,in,16*n);D c=I0;FOR(b,(6+4*n+15)/16)c=C(c,m+16*b);return *(S*)&c;}
static void run(S*x,V addr,V from,V to,int len){V m[16]={0},o[8];FOR(k,4){m[2+k]=Z0+salt.w[k];FOR(l,16)m[6+k][l]=x[l].w[k];}m[1]=addr;
  FOR(j,len){m[0]=Z0+(4|j<<8);sha16x(o,IVV,m);V on=(from<=j)&(to>j);FOR(k,4)m[6+k]=o[k]&on|m[6+k]&~on;}FOR(k,4)FOR(l,16)x[l].w[k]=m[6+k][l];}
static S tick(S c,int key,int a,int b){for(int j=a;j<b;j++)c=narrow(4|j<<8,key*32+16,&c,1);return c;}
static void starts(S*x,int key){FOR(i,16)x[i]=narrow(5,i,(S*)(seed+key),2);}
static void sigkeygen(){fill(&salt,16);fill(clk,sizeof clk);fill(seed,sizeof seed);for(int k=0;k<8192;k+=16){S e[16];memcpy(e,clk+k,256);run(e,(LANE+k)*32+16,Z0,Z0+1023,1023);
  FOR(l,16){S x[17];starts(x,k+l);run(x,LANE+(k+l)*32,Z0,Z0+TOP,TOP);x[NV]=e[l];ST[8192+k+l]=narrow(6,k+l,x,NV+1);}}for(int a=8191;a;a--)ST[a]=narrow(7,a,ST+2*a,2);}
static D dmid(int key,S c,int slot,D msg){u32 m[32]={8,key,slot};memcpy(m+3,&pk,32);memcpy(m+11,&salt,16);memcpy(m+15,ST+1,16);memcpy(m+19,&c,16);memcpy(m+23,&msg,32);return C(C(I0,m),m+16);}
static int digits(V*d,D s,int ctr){u32 m[16]={ctr};D h=C(s,m);int t=0;*d=Z0;FOR(i,NV)t+=(*d)[i]=((u16*)&h)[i]&TOP;return t==NV*TOP/2;}
static int sign(Sig*g,int key,S c,int slot,D msg){V d;D s=dmid(key,c,slot,msg);FOR(ctr,1<<CB-3)if(digits(&d,s,ctr)){S x[16];starts(x,key);run(x,LANE+key*32,Z0,d,TOP);
  g->clock=c;g->ctr=ctr*8+key%8;memcpy(g->v,x,16*NV);FOR(l,13)g->path[l]=ST[(8192+key)>>l^1];return 1;}return 0;}
static int check(const Sig*g,int slot,D msg){int key=slot/1024*8+g->ctr%8;V d;if(!digits(&d,dmid(key,g->clock,slot,msg),g->ctr/8))return 0;
  S x[17]={0};memcpy(x,g->v,16*NV);V ad=LANE+key*32;if(NV<16){x[NV]=g->clock;d[NV&15]=slot%1024;ad[NV&15]=key*32+16;}else x[NV]=tick(g->clock,key,slot%1024,1023);
  run(x,ad,d,Z0+TOP,TOP);S r=narrow(6,key,x,NV+1);
  FOR(l,13){int a=(8192+key)>>l;x[a&1]=r;x[~a&1]=g->path[l];r=narrow(7,a/2,x,2);}return !memcmp(&r,ST+1,16);}
#define MED(...) ({double s_[5];FOR(r_,5){double t_=now();__VA_ARGS__;s_[r_]=now()-t_;}qsort(s_,5,8,dcmp);s_[2]/1e6;})
int main(){memcpy(&I0,IV,32);FOR(i,8)IVV[i]=Z0+IV[i];fill(beac,sizeof beac);fill(&acct,32);D p[8],msg;fill(&msg,32);
  int sets[4][4]={{8192,24,1,0},{4096,16,1,3},{256,6,1,4},{N,1498,N,0}};
  FOR(s,4){W=sets[s][0];M=sets[s][1];E=sets[s][2];Hh=sets[s][3];double kg=MED(keygen()),mx=0,sum=0;schedule();int len;
    FOR(i,nw){len=ticket(p,wp[i]);double t=MED(CHECK(verify(ws[i],p)));sum+=t;mx=fmax(mx,t);CHECK(!verify(ws[i]^1,p));ticket(p,wp[i]^1);CHECK(!verify(ws[i],p));}
    ticket(p,N/W*M-1);
    printf("lottery, window %d, %d secrets, %d chains, %d slots a beacon: %d B, %d wins\n  one-lane keygen %.2f ms; verify mean %.2f ms, slowest %.2f; the last secret as a false ticket %.2f\n",W,M,1<<Hh,E,len,nw,kg,sum/nw,mx,MED(verify(N-1,p)));}
  double t=now();sigkeygen();t=(now()-t)/1e6;static int used[1024];double mx=0,sum=0,sg=0;Sig g;
  FOR(i,nw){int r=ws[i]/1024,key=r*8+used[r]++;CHECK(used[r]<=8);S c=tick(clk[key],key,0,ws[i]%1024);sg+=MED(CHECK(sign(&g,key,c,ws[i],msg)));ticket(p,wp[i]);
    double v=MED(CHECK(verify(ws[i],p)&&check(&g,ws[i],msg)));sum+=v;mx=fmax(mx,v);CHECK(!check(&g,ws[i],acct));
    if(sign(&g,key,c,ws[i]-1,msg))CHECK(!check(&g,ws[i]-1,msg));}
  printf("signed lottery: %zu B\n  keygen %.0f ms; sign mean %.2f ms (one-lane counter search); verify mean %.2f ms, slowest %.2f\n",32+sizeof g,t,sg/nw,sum/nw,mx);
  for(int l=10;l<13;l++)printf("chain tree, chains of %d: %d B\n  slowest verify %.2f ms (hashes only)\n",1<<l,32*(21-l),MED({D x=msg;FOR(i,1<<l)x=step(x);FOR(i,21-l)x=node(x,acct);value=x.w[0];}));}
