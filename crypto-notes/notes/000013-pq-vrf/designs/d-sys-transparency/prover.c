// The list proof's sumcheck, for any circuit of circuits.py and at least 2^15 rows. ref.py drives it, and pads its messages.
// No branch or address depends on a secret: tables hold sums of secret bit vectors, and are indexed by public weights.
// clang -O3 -march=native -shared -fPIC prover.c -o prover.so          (AVX-512 and PCLMUL)
#include <immintrin.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
typedef uint64_t u64; typedef __m128i F; typedef u64 V __attribute__((vector_size(64)));      // V: one wire on 512 rows
typedef struct { int type, a, b, depth; } Node; enum { ROW, KEY, XOR, AND };
typedef void (*Oracle)(F *buffer, int n);                   // takes n messages, and leaves one challenge in buffer[0]
#define FOR(i,n) for (long i=0;i<(long)(n);i++)
#define INL static inline __attribute__((always_inline))
static char *base, *top, *end;
static void *mem(size_t n){void*p=top;n=(n+63)/64*64;if(n>end-top)abort();top+=n;return p;}
static void *zeros(size_t n){return memset(mem(n),0,n);}
void reserve(size_t n){top=base=aligned_alloc(1<<21,n);if(!base)abort();end=base+n;madvise(base,n,MADV_HUGEPAGE);}
// ---- GF(2^128) ----
static const F ZERO={0,0}, ONE={1,0}; typedef struct { F l,m,h; } Wide;
#define CL _mm_clmulepi64_si128
INL void mac(Wide*w,F a,F b){w->l^=CL(a,b,0);w->m^=CL(a,b,1)^CL(a,b,16);w->h^=CL(a,b,17);}
INL F red(Wide w){F p={0x87,0},m=w.m^_mm_slli_si128(w.h,8)^CL(w.h,p,1);return w.l^_mm_slli_si128(m,8)^CL(m,p,1);}
INL F mul(F a,F b){Wide w={0};mac(&w,a,b);return red(w);}
static F inv(F a){F r=ONE;FOR(i,127){a=mul(a,a);r=mul(r,a);}return r;}
static F dot(F*a,long step,F*b,long n){Wide w={0};FOR(i,n)mac(&w,a[step*i],b[i]);return red(w);}
static void fold(F*a,long n,F t){FOR(i,n)a[i]=a[2*i]^mul(t,a[2*i]^a[2*i+1]);}
static void eqtab(F*e,F*r,int n){e[0]=ONE;FOR(k,n)FOR(i,1L<<k){F t=mul(e[i],r[k]);e[i+(1L<<k)]=t;e[i]^=t;}}
// ---- weighted sums of wires, as 128 bit planes. Wires go in groups of 24, so z must be readable up to a multiple of 24 ----
typedef uint16_t Plan[128][4];
static Plan *plan(F*w,int n,F scale){Plan*p=zeros((n+23)/24*sizeof(Plan));
  FOR(g,n){F x=mul(w[g],scale);FOR(h,2)for(u64 b=x[h];b;b&=b-1)p[g/24][64*h+__builtin_ctzll(b)][g/6%4]|=64<<g%6;}return p;}
static void combine(V*restrict out,const V*z,int n,Plan*p){V T[4][64];
  for(;n>0;n-=24,z+=24,p++){
    FOR(q,4){const V*x=z+6*q;V o={0},l[8]={o,x[0],x[1],x[0]^x[1],x[2],x[2]^x[0],x[2]^x[1],x[2]^x[1]^x[0]},
      h[8]={o,x[3],x[4],x[3]^x[4],x[5],x[5]^x[3],x[5]^x[4],x[5]^x[4]^x[3]};FOR(i,8)FOR(j,8)T[q][8*i+j]=h[i]^l[j];}
#define AT(q) *(V*)((char*)T[q]+(*p)[j][q])
    FOR(j,128)out[j]^=AT(0)^AT(1)^AT(2)^AT(3);}}
static F *transpose(V*x){                                  // 128 planes become 512 field elements; row 128 q + j goes to 4 j + q
#define SWAP(i,j,s) {V t=(y[i]>>(s)^y[j])&(~0ULL/((1ULL<<(s))+1));y[j]^=t;y[i]^=t<<(s);}
#define EIGHT(s) {FOR(i,4)SWAP(2*i,2*i+1,s) FOR(i,4)SWAP(i+(i&2),i+(i&2)+2,2*s) FOR(i,4)SWAP(i,i+4,4*s)}
  FOR(g,16){V y[8];FOR(i,8)y[i]=x[8*g+i];EIGHT(1)FOR(i,8)x[8*g+i]=y[i];}
  FOR(g,16){V y[8],*p=x+g/8*64+g%8;FOR(i,8)y[i]=p[8*i];EIGHT(8)FOR(i,8)p[8*i]=y[i];}
  FOR(i,64){__m512i a=(__m512i)x[i],b=(__m512i)x[i+64];x[i]=(V)_mm512_unpacklo_epi64(a,b);x[i+64]=(V)_mm512_unpackhi_epi64(a,b);}return (F*)x;}
static F *column(void*out,V*z,int n,Plan*p){memset(out,0,8192);combine(out,z,n,p);return transpose(out);}
// The auditor's work for each row: the weighted sum of the public columns at the point r. Columns are in[vector][column].
void public_sum(F*out,V*in,int n,int nu,F*w,F*r){top=base;F e[64],*E=mem(16L<<(nu-6)),*t=mem(8192);eqtab(e,r,6);eqtab(E,r+6,nu-6);
  Plan*p=plan(w,n,ONE);*out=ZERO;FOR(v,1L<<(nu-9))*out^=mul(e[v%64],dot(column(t,in+v*n,n,p),1,E+v/64*512,512));}
// ---- the first six rounds run on bits: every product is extended from {0,1}^6 to {0,1,infinity}^6 ----
static int G,U,*ga,*gb,p3[7]={1,3,9,27,81,243,729}; static V *Z; static Plan *gates;
static void extend(V*x,int k,V*spare,V*acc){
  if(!k){for(int g=0;g<G;g+=24){FOR(i,24)Z[i]=x[ga[g+i]]&x[gb[g+i]];combine(acc,Z,24,gates+g/24);}return;}
  long h=(long)U<<--k;extend(x,k,spare,acc);extend(x+h,k,spare,acc+128*p3[k]);
  FOR(i,h)spare[i]=x[i]^x[i+h];extend(spare,k,spare+h,acc+256*p3[k]);}
static Oracle oracle; static F ask(int n,F a,F b){F m[2]={a,b};oracle(m,n);return m[0];}
static F round_(F c,F*r,F c0,F c2){F c1=mul(c^c0,inv(*r))^c2,t=*r=ask(2,c1,c2);return c0^mul(t,c1^mul(t,c2));}

void prove(Node*N,int n,V*in,int cols,uint8_t*key,int nu,F*w,F*r,Oracle o){top=base;oracle=o;long nv=1L<<(nu-9),M=nv*8;int D=0;
  // Evaluate the circuit, and keep each wire that a deeper layer uses.
  int *at=zeros(4*n),*last=zeros(4*n),*slot=mem(4*n),*idle=mem(4*n),*kept=mem(4*n),K=0,S=0,I=0;
  FOR(i,n){at[i]=w[i][0]||w[i][1];if(N[i].depth>D)D=N[i].depth;if(N[i].type>=XOR)FOR(s,2){int a=s?N[i].a:N[i].b;last[a]=i;
    if(N[a].depth<N[i].depth&&(N[a].type!=KEY||N[i].type==AND))at[a]=1;}}
  FOR(i,n){slot[i]=I?idle[--I]:S++;if(at[i])kept[K]=i;at[i]=at[i]?K++:-1;
    if(N[i].type>=XOR){if(last[N[i].a]==i)idle[I++]=slot[N[i].a];if(last[N[i].b]==i&&N[i].a!=N[i].b)idle[I++]=slot[N[i].b];}}
  V *st=mem(64*nv*K),(*reg)[4]=mem(256L*S);
  for(long v=0;v<nv;v+=4)FOR(i,n){Node g=N[i];V*x=reg[slot[i]];
    if(g.type>=XOR){V*a=reg[slot[g.a]],*b=reg[slot[g.b]];if(g.type==XOR)FOR(q,4)x[q]=a[q]^b[q];else FOR(q,4)x[q]=a[q]&b[q];}
    else FOR(q,4)x[q]=g.type==ROW?in[(v+q)*cols+g.a]:(V){0}-(u64)key[g.a];
    if(at[i]>=0)FOR(q,4)_mm512_stream_si512((void*)(st+(v+q)*K+at[i]),(__m512i)x[q]);}
  _mm_sfence();int tern[64];FOR(v,64){tern[v]=0;FOR(k,6)tern[v]+=(v>>k&1)*p3[k];}
  int *id=mem(4*n),*use=mem(4*n),*live=mem(4*n);ga=mem(4*n);gb=mem(4*n);Z=mem(64L*(K+96));
  F c=ZERO,e[64],H[729],*W=mem(16*n),*lw=mem(16*n),*E=mem(16*M),*L=mem(1024*M),*Lf=mem(16*M);char*mark=top;
  for(int d=D;d;d--){top=mark;G=U=0;int nl=0;F fixed=ZERO;memset(id,-1,4*n);
    for(long i=n;i--;)if(N[i].depth==d&&N[i].type==XOR)w[N[i].a]^=w[i],w[N[i].b]^=w[i];
    FOR(i,n)if(N[i].type==KEY)fixed^=w[i]&_mm_set1_epi64x(-(long)key[N[i].a]);
      else if(N[i].depth==d&&N[i].type==AND){FOR(s,2){int a=s?N[i].b:N[i].a;if(id[a]<0)use[id[a]=U++]=a;(s?gb:ga)[G]=id[a];}W[G++]=w[i];}
      else if(N[i].depth<d&&(w[i][0]||w[i][1]))lw[nl]=w[i],live[nl++]=at[i];
    FOR(i,24)ga[G+i]=gb[G+i]=0;
    V *acc=zeros(729*8192),*x=mem(8192L*U);Plan*lin=plan(lw,nl,ONE);eqtab(E,r+15,nu-15);
    FOR(ch,nv/64){gates=plan(W,G,E[ch]);
      FOR(v,64){V*s=st+(64*ch+v)*K;FOR(u,U)x[v*U+u]=s[at[use[u]]];FOR(i,nl)Z[i]=s[live[i]];column(L+v*M+512*ch,Z,nl,lin);}
      extend(x,6,x+64*U,acc);}
    eqtab(E,r+6,9);FOR(t,729)H[t]=dot(transpose(acc+128*t),1,E,512);
    eqtab(E,r+6,nu-6);FOR(v,64)H[tern[v]]^=fixed^dot(L+v*M,1,E,M);
    FOR(k,6){eqtab(e,r+k+1,5-k);F c0=ZERO,c2=ZERO;FOR(i,32>>k){c0^=mul(e[i],H[3*tern[i]]);c2^=mul(e[i],H[3*tern[i]+2]);}
      c=round_(c,r+k,c0,c2);FOR(t,p3[5-k])H[t]=H[3*t]^mul(r[k],H[3*t]^H[3*t+1]^H[3*t+2]^mul(r[k],H[3*t+2]));}
    // The other row variables, in the field.
    eqtab(e,r,6);Plan*six=plan(e,64,ONE);F*Y=mem(16*M*U);FOR(m,M)Lf[m]=fixed;FOR(v,64)FOR(m,M)Lf[m]^=mul(e[v],L[v*M+m]);
    FOR(ch,nv/64){FOR(v,64)FOR(u,U)x[65*u+v]=st[(64*ch+v)*K+at[use[u]]];FOR(u,U)column(Y+u*M+512*ch,x+65*u,64,six);}
    for(int k=6;k<nu;k++){long h=1L<<(nu-k-1);eqtab(E,r+k+1,nu-k-1);F c0=dot(Lf,2,E,h),c2=ZERO;
      FOR(g,G){F*a=Y+ga[g]*M,*b=Y+gb[g]*M;Wide s={0},t={0};
        FOR(i,h){mac(&s,E[i],mul(a[2*i],b[2*i]));mac(&t,E[i],mul(a[2*i]^a[2*i+1],b[2*i]^b[2*i+1]));}c0^=mul(W[g],red(s));c2^=mul(W[g],red(t));}
      c=round_(c,r+k,c0,c2);fold(Lf,h,r[k]);FOR(u,U)fold(Y+u*M,h,r[k]);}
    // One inner product over the layer's gates.
    int lg=0;while(1<<lg<G)lg++;F s[32],*A=zeros(16<<lg),*B=zeros(16<<lg);FOR(g,G)A[g]=mul(W[g],Y[ga[g]*M]),B[g]=Y[gb[g]*M];
    F P=dot(A,1,B,G);ask(1,P,P);
    FOR(k,lg){long h=1L<<(lg-k-1);F c0=ZERO,c2=ZERO;FOR(i,h){c0^=mul(A[2*i],B[2*i]);c2^=mul(A[2*i]^A[2*i+1],B[2*i]^B[2*i+1]);}
      s[k]=ask(2,c0,c2);fold(A,h,s[k]);fold(B,h,s[k]);}
    F la=ask(2,*A,*B),mu=ask(0,P,P);c^=P^mul(la,*A)^mul(mu,*B);eqtab(A,s,lg);
    FOR(g,G)w[use[ga[g]]]^=mul(mul(la,A[g]),W[g]),w[use[gb[g]]]^=mul(mu,A[g]);}}
