/* A second program for eKEX, written from the specification and independently of the crate. It plays both parties,
   checks every commitment against its opening and every sample against both last openings, and prints a line of KAT.txt.
   Build: gcc -O3 -march=native -o second second.c     Use: second FILE v     TRACE=1: one line a record on stderr. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;
static long nchecks;
static void die(const char *s){ fprintf(stderr,"error: %s\n",s); exit(1); }
#define CHECK(c,s) do{ nchecks++; if(!(c)) die("check failed: " s); }while(0)
static void *zalloc(size_t n){ n=(n+63)/64*64+64; void *q=aligned_alloc(64,n); if(!q) die("memory"); memset(q,0,n); return q; }
static void le(u8 *d,u64 x,int n){ for(int i=0;i<n;i++) d[i]=x>>(8*i); }

/* ---- SHAKE256 ---- */
static const u64 RC[24]={1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,0x808bULL,0x80000001ULL,0x8000000080008081ULL,
0x8000000000008009ULL,0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,
0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,0x8000000080008081ULL,
0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
static const int ROT[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
#define rol(x,r) ((x)<<(r)|(x)>>((64-(r))&63))
#define KECCAK(name,T) static void name(T *a){ for(int r=0;r<24;r++){ T c[5],b[25]; \
    _Pragma("GCC unroll 5") for(int x=0;x<5;x++) c[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20]; \
    _Pragma("GCC unroll 25") for(int i=0;i<25;i++){ int x=i%5,y=i/5; T t=a[i]^c[(x+4)%5]^rol(c[(x+1)%5],1); b[y+5*((2*x+3*y)%5)]=rol(t,ROT[i]); } \
    _Pragma("GCC unroll 25") for(int i=0;i<25;i++){ int x=i%5,y=i-x; a[i]=b[i]^(~b[y+(x+1)%5]&b[y+(x+2)%5]); } \
    a[0]^=RC[r]; } }
typedef u64 W8 __attribute__((vector_size(64)));
KECCAK(keccak,u64) KECCAK(keccak8,W8)   /* one state, and eight states side by side */
typedef struct{ u64 a[25]; int pos; } Sh;   /* little-endian host assumed */
static void sh_abs(Sh *s,const void *in,size_t n){ const u8 *q=in; u8 *b=(u8*)s->a;
  while(n){ size_t t=136-s->pos; if(t>n) t=n; for(size_t i=0;i<t;i++) b[s->pos+i]^=q[i];
    s->pos+=t; q+=t; n-=t; if(s->pos==136){ keccak(s->a); s->pos=0; } } }
static void sh_out(Sh *s,u8 *out,int n){ u8 *b=(u8*)s->a; if(n>136) die("squeeze"); b[s->pos]^=0x1f; b[135]^=0x80; keccak(s->a); memcpy(out,b,n); }
static void X2(int d,const void *a,size_t na,const void *b,size_t nb,u8 *out,int n){
  Sh s; memset(&s,0,sizeof s); u8 c=d; sh_abs(&s,&c,1); sh_abs(&s,a,na); sh_abs(&s,b,nb); sh_out(&s,out,n); }

/* ---- parameters ---- */
#define W0 24
typedef struct{ int n,A,B,N,k; } Cell;
enum{ LE=64,LS=32,LC=32,LX=95 };   /* bytes of E and seed, of salt and tag, of the confirmation, of the string of bits */
static Cell cell[512]; static int p,M,n1,n2,J,theta,Ur,K0,K1,Fl,tries,io,h,gam,lam[600],inv[64],sq[64]; static u64 p8=1;
static int z0,c1,kt,k0,Vg,nu;
#define LV(t) (cell[M-1-(t)])
static int md(long x){ x%=p; return x<0?x+p:x; }
static int La(const int *x,int t){ long s=0; for(int i=1;i<=t;i+=2) s+=lam[i]*x[t-i]; return md(s); }
static int bitlen(u64 x){ int b=0; while(x){ b++; x>>=1; } return b; }
typedef struct{ int s,u,y,c,q,y1,s1,m; } Step;
static Step step(int t){ Cell a=LV(t),b=LV(t-1); Step e; e.s=a.n>b.n?a.n-b.n:0; e.u=b.n>a.n?b.n-a.n:0; e.y=a.B-b.B; e.c=b.A-a.A;
  e.q=(e.y+e.s-e.u-e.c)/2; e.y1=e.u+e.c<e.y?e.u+e.c:e.y; e.s1=e.u+e.c-e.y1; e.m=e.y1+(e.y-e.y1)/2; return e; }
static void params(const char *fn){ FILE *f=fopen(fn,"r"); if(!f) die("no file"); char l[512],w[64]; int got=0;
  while(fgets(l,512,f)){ if(sscanf(l,"%63s",w)!=1) continue;
    if(!strcmp(w,"prime")) got+=sscanf(l,"%*s %d",&p);
    else if(!strcmp(w,"cell")){ if(M==512) die("too many cells"); Cell *c=&cell[M++]; sscanf(l,"%*s %d %d %d",&c->n,&c->A,&c->B); c->N=c->n+4; c->k=(c->N+c->A-c->B)/2; }
    else if(!strcmp(w,"lock")) got+=sscanf(l,"%*s %d %d %d %d",&n1,&n2,&J,&theta);
    else if(!strcmp(w,"pack")) got+=sscanf(l,"%*s %d %d %d",&z0,&c1,&kt);
    else if(!strcmp(w,"batch")) got+=sscanf(l,"%*s %d %d %d %d %d",&Ur,&K0,&K1,&Fl,&tries); }
  fclose(f); if(got!=13||M<1) die("parameter file");
  { int prime=p>=5&&p<=61&&p%4==1; for(int a=2;a<p&&prime;a++) prime=p%a; if(!prime) die("the prime"); }
  h=(p+1)/2; for(int i=0;i<8;i++) p8*=p; gam=bitlen(p8-1); for(io=1;io*io%p!=p-1;io++);
  for(int a=1;a<p;a++){ sq[a*a%p]=1; for(int b=1;b<p;b++) if(a*b%p==1) inv[a]=b; }
  lam[1]=h; for(int i=2;i<M+3;i++){ long s=0; for(int j=1;j<=i-2;j++) s+=lam[j]*lam[i-1-j]; lam[i]=md(-h*md(s)); }
  CHECK(p%4==1&&p<=61&&cell[0].A==0&&cell[M-1].B==0&&n1%2==0&&Ur<=760&&K0>=1&&K0<=K1&&K1<=Ur&&Fl<=4&&tries>=1&&tries<=255,"parameters");
  for(int t=0;t<M;t++){ Cell c=LV(t); CHECK(c.n%2&&c.A*c.B==0&&(c.N+c.A-c.B)%2==0&&c.N-c.k>=W0&&c.N*(p-1)*(p-1)<(1<<24)&&c.n<=16000,"cell");
    if(t){ Step e=step(t); Cell d=LV(t-1); CHECK(e.y>=0&&e.y+16<=4096&&e.c>=0&&e.q>=0&&e.q<=4096&&d.N+e.c<=16500&&c.N+1+e.m<=19968&&!(c.A>0&&e.q)&&!(d.B>0&&e.c)&&4+e.s<=c.k-W0&&4+e.u<=d.k-W0,"step");
      CHECK(c.k-e.s+e.u+e.c+e.q==d.k,"dimension count"); } }
  Vg=Ur/2; k0=Vg/2+z0+c1; for(nu=1;sq[nu];nu++);
  CHECK(Ur%4==0&&Vg<p*p&&z0>=0&&c1>=0&&k0<=Vg&&kt>=1&&kt<=Vg,"pack parameters");
  for(int t=0;t<M;t++) CHECK(LV(t).A+LV(t).B>=10&&(LV(t).N-LV(t).A-LV(t).B)/2>W0,"pack cell");
}

/* ---- parties, records, digests ---- */
typedef struct{ char name; u8 seed[80],buf[8144],*leaf; int fill; u64 nleaf,len; } Party;
static Party P[2]; static int trace;
static void mkleaf(u64 i,u8 *b,int n,u8 *out){ u8 t[7]; le(t,i,7); X2(5,t,7,b,n,out,64); }
static void feed(Party *a,const u8 *d,size_t n){ a->len+=n;
  while(n){ size_t t=8144-a->fill; if(t>n) t=n; memcpy(a->buf+a->fill,d,t); a->fill+=t; d+=t; n-=t;
    if(a->fill==8144){ a->leaf=realloc(a->leaf,64*(a->nleaf+2)); mkleaf(a->nleaf,a->buf,8144,a->leaf+64*a->nleaf); a->nleaf++; a->fill=0; } } }
static void digest(Party *a,u8 *T){ u64 n=a->nleaf; u8 l[8]; a->leaf=realloc(a->leaf,64*(n+2));
  if(a->fill){ mkleaf(n,a->buf,a->fill,a->leaf+64*n); n++; } le(l,a->len,8); X2(6,a->leaf,64*n,l,8,T,64); }
static void record(int who,const u8 *d,size_t n){ u8 z=0; feed(&P[who],&z,1); feed(&P[who],d,n);
  if(trace){ u8 o[8]; X2(0,d,n,d,0,o,8); fprintf(stderr,"%c %zu ",P[who].name,n+1); for(int i=0;i<8;i++) fprintf(stderr,"%02x",o[i]); fputc('\n',stderr); } }

/* ---- coins ---- */
typedef struct{ u8 hd[87],buf[1088]; u64 g; int pos; } St;
static void st_open(St *s,int who,int use,int round,u32 run){ s->hd[0]=use; le(s->hd+1,round,2); le(s->hd+3,run,4); memcpy(s->hd+7,P[who].seed,LE); s->g=0; s->pos=1088; }
static void refill(St *s){ u64 w[11]; int n=1+LE/8; W8 a[25]={0}; *(u8*)w=4; memcpy((u8*)w+1,s->hd,7+LE);   /* n words, then the block number */
  for(int j=0;j<n;j++) a[j]+=w[j]; for(int l=0;l<8;l++) a[n][l]=8*s->g+l; a[n+1]+=0x1f; a[16]+=1ULL<<63; keccak8(a); memcpy(s->buf,a,1088);
  if(!s->g){ u8 i[8]={5},b[136]; X2(4,s->hd,7+LE,i,8,b,136); for(int j=0;j<17;j++) CHECK(!memcmp(s->buf+8*(8*j+5),b+8*j,8),"stream"); }
  s->g++; s->pos=0; }
static inline int byte(St *s){ if(s->pos==1088) refill(s); return s->buf[s->pos++]; }
static void bytes(St *s,u8 *o,int n){ while(n){ if(s->pos==1088) refill(s); int t=1088-s->pos<n?1088-s->pos:n; memcpy(o,s->buf+s->pos,t); s->pos+=t; o+=t; n-=t; } }
static u64 num(St *s,int n){ u64 x=0; for(int i=0;i<n;i++) x|=(u64)byte(s)<<(8*i); return x; }
static int sym(St *s){ for(int i=0;i<64;i++){ int x=byte(s); if(x<p*(256/p)) return x%p; } die("fail 3 (symbol)"); return 0; }
static void signs(St *s,int n,u16 *o){ int b=0; for(int j=0;j<n;j++){ if(j%8==0) b=byte(s); o[j]=(b>>(j%8))&1?p-1:1; } }
static int cmp64(const void *a,const void *b){ u64 x=*(u64*)a,y=*(u64*)b; return x<y?-1:x>y; }
static void mask(St *s,int n,int *sig,u16 *sg){ u64 *k=zalloc(8*n);
  for(int t=0;;t++){ if(t==8) die("fail 3 (mask)"); for(int j=0;j<n;j++) k[j]=(num(s,8)>>16<<16)|j;
    qsort(k,n,8,cmp64); int eq=0; for(int j=1;j<n;j++) eq|=k[j]>>16==k[j-1]>>16; if(!eq) break; }
  for(int j=0;j<n;j++) sig[j]=k[j]&65535; signs(s,n,sg); free(k); }
static void apply(u16 *x,int n,const int *sig,const u16 *sg){ static u16 t[16384];
  for(int j=0;j<n;j++) t[sig[j]]=sg[j]==1||!x[j]?x[j]:p-x[j]; memcpy(x,t,2*n); }

/* ---- vectors and matrices mod p; rows are padded with zeros to a multiple of 128 ---- */
static int pad(int n){ return (n+127)/128*128; }
static int dot(const u16 *a,const u16 *b,int n){ const int16_t *x=(const int16_t*)a,*y=(const int16_t*)b; int32_t s=0; for(int i=0;i<n;i++) s+=x[i]*y[i]; return s%p; }
static inline u16 red(u16 x,u16 q,u16 m){ u16 r=x-(u16)(((u32)x*m)>>16)*q; return r>=q?r-q:r; }
static void axpy(u16 *restrict a,const u16 *restrict b,int c,int n){ u16 q=p,m=65536/p,d=c; if(!c) return; for(int i=0;i<n;i++) a[i]=red(a[i]+d*b[i],q,m); }
static void scale(u16 *a,int c,int n){ u16 q=p,m=65536/p,d=c; for(int i=0;i<n;i++) a[i]=red(a[i]*d,q,m); }
/* One attempt of Frame: v holds e+16 rows; returns 0 if no vector fits. */
static int frame(int e,u16 *v,int L,int S,u16 *b){ char tk[4096]={0};
  for(int i=0;i<e;i++){ int j,nr=0,g; for(j=0;j<e+16;j++) if(!tk[j]&&sq[nr=dot(v+j*S,v+j*S,L)]) break;
    if(j==e+16) return 0; tk[j]=1; for(g=1;g*g*nr%p!=p-1;g++); memcpy(b+i*S,v+j*S,2*S); scale(b+i*S,g,L);
    for(int l=0;l<e+16;l++) if(!tk[l]) axpy(v+l*S,b+i*S,dot(v+l*S,b+i*S,L),L); }
  return 1; }
/* A commitment: k rows, coordinates 0..N-1, and f(row) in column N. */
typedef struct{ int N,k,S,*piv,*np; u16 *g; } In;
#define ROW(c,i) ((c)->g+(size_t)(i)*(c)->S)
static In *in_newf(int N,int k,int nf){ In *c=zalloc(sizeof *c); c->N=N; c->k=k; c->S=pad(N+nf); c->g=zalloc(2UL*k*c->S); c->piv=zalloc(4*k); c->np=zalloc(4*N); return c; }
static In *in_new(int N,int k){ return in_newf(N,k,1); }
static void in_free(In *c){ if(c){ free(c->g); free(c->piv); free(c->np); free(c); } }
static void others(In *c){ for(int j=0,i=0,o=0;j<c->N;j++) if(i<c->k&&c->piv[i]==j) i++; else c->np[o++]=j; }
typedef u16 V __attribute__((vector_size(64)));
/* Gauss-Jordan elimination; the pivot rows of a block are first reduced among themselves and then clear all other rows. */
static void rref(In *c){ int k=c->k,S=c->S,B=65000/((p-1)*(p-1)),r=0,col=0; if(B>48) B=48;
  u16 *co=zalloc(2*k*64),*tmp=zalloc(2*S),q=p,m=65536/p;
  while(r<k){ int r0=r,o=col/128*128,L=S-o;
    while(r<k&&r-r0<B){ if(col>=c->N) die("fail 4 (dimension)"); int i;
      for(i=r;i<k;i++){ u16 *x=ROW(c,i); u32 s=x[col]; for(int j=r0;j<r;j++) s+=(p-x[c->piv[j]])*ROW(c,j)[col]; if(s%p) break; }
      if(i<k){ if(i!=r){ memcpy(tmp,ROW(c,i),2*S); memcpy(ROW(c,i),ROW(c,r),2*S); memcpy(ROW(c,r),tmp,2*S); }
        u16 *x=ROW(c,r); for(int j=r0;j<r;j++) axpy(x+o,ROW(c,j)+o,md(-x[c->piv[j]]),L);
        scale(x+o,inv[x[col]],L); for(int j=r0;j<r;j++) axpy(ROW(c,j)+o,x+o,md(-ROW(c,j)[col]),L);
        c->piv[r++]=col; }
      col++; }
    int nb=r-r0; for(int i=0;i<k;i++) for(int j=0;j<nb;j++){ int x=ROW(c,i)[c->piv[r0+j]]; co[i*64+j]=x?p-x:0; }
    for(int t=o;t<S;t+=128) for(int i=0;i<k;i++){ if(i>=r0&&i<r) continue; u16 *x=ROW(c,i)+t; V *a=(V*)x,a0=a[0],a1=a[1],a2=a[2],a3=a[3];
      for(int j=0;j<nb;j++){ V *b=(V*)(ROW(c,r0+j)+t); u16 d=co[i*64+j]; a0+=b[0]*d; a1+=b[1]*d; a2+=b[2]*d; a3+=b[3]*d; }
      a[0]=a0; a[1]=a1; a[2]=a2; a[3]=a3; for(int j=0;j<128;j++) x[j]=red(x[j],q,m); } }
  free(co); free(tmp); others(c); }

/* ---- encodings ---- */
static int rowlen(int l){ return (gam*((l+7)/8)+7)/8; }
static u8 *putrow(u8 *o,const u16 *x,int l){ u64 a=0; int n=0;
  for(int i=0;i<l;i+=8){ u64 g=0; for(int j=7;j>=0;j--) g=g*p+(i+j<l?x[i+j]:0); a|=g<<n; for(n+=gam;n>=8;n-=8) *o++=a,a>>=8; }
  if(n) *o++=a; return o; }
static const u8 *getrow(const u8 *o,u16 *x,int l){ u64 a=0; int n=0;
  for(int i=0;i<l;i+=8){ for(;n<gam;n+=8) a|=(u64)*o++<<n; u64 g=a&((1ULL<<gam)-1); a>>=gam; n-=gam; if(g>=p8) die("fail 2");
    u32 d[2]={g%(p*p*p*p),g/(p*p*p*p)}; for(int j=0;j<8;j++){ u32 v=d[j/4]%p; d[j/4]/=p; if(i+j<l) x[i+j]=v; else if(v) die("fail 2"); } }
  if(a) die("fail 2"); return o; }
static void shift(In *c,const u16 *d){ for(int i=0;i<c->k;i++){ u16 *x=ROW(c,i); x[c->N]=(x[c->N]+dot(x,d,c->N))%p; } }

/* ---- charts.  A chart is an In whose d rows are the echelon basis of D in the coordinates (P, x, Q);
   piv = P_0..P_{g-1} and the header pivots; np = the free coordinates and then Q_0..Q_{g-1}. ---- */
#define CG(c) ((c)->k-W0)
#define CR(c) ((c)->N-2*CG(c))
#define CF(c) (CR(c)-W0)
static long bodylen(int N,int d){ long g=d-W0,R=N-2*g; return g*(R-W0)+g*(g-1)/2; }
static int headlen(int N,int d){ return 6+W0*rowlen(N-2*(d-W0)-W0); }
static void tochart(const u16 *x,u16 *o,int N,int g){ int R=N-2*g; u16 q=p,m=65536/p; memcpy(o+g,x,2*R);
  for(int i=0;i<g;i++){ int j=R+2*i; o[i]=red(x[j]+io*x[j+1],q,m); o[g+R+i]=red(h*red(x[j]+(p-io)*x[j+1],q,m),q,m); } }
static void unchart(const u16 *P,const u16 *y,const u16 *Q,u16 *x,int N,int g){ int R=N-2*g; u16 q=p,m=65536/p; memcpy(x,y,2*R);
  for(int i=0;i<g;i++){ int j=R+2*i; x[j]=red(Q[i]+h*P[i],q,m); x[j+1]=red(io*red(Q[i]+(p-h)*P[i],q,m),q,m); } }
static void fromchart(const u16 *o,u16 *x,int N,int g){ unchart(o,o+g,o+N-g,x,N,g); }
static void dualrow(In *c,int j,u16 *v){ memset(v,0,2*c->N); v[c->np[j]]=1; for(int i=0;i<c->k;i++){ int x=ROW(c,i)[c->np[j]]; v[c->piv[i]]=x?p-x:0; } }
static void highsyms(In *D,const u16 *T,u16 *o){ static u16 t[16640]; tochart(T,t,D->N,CG(D));   /* T is the specification's S, up to words of D; writes the N-d symbols */
  for(int i=0;i<D->k;i++) axpy(t,ROW(D,i),md(-t[D->piv[i]]),D->N);
  for(int i=0;i<D->k;i++) CHECK(!t[D->piv[i]],"T is reduced"); for(int j=0;j<D->N-D->k;j++) o[j]=t[D->np[j]]; }
static void highvec(In *D,const u16 *o,u16 *T){ static u16 t[16640]; memset(t,0,sizeof t); for(int j=0;j<D->N-D->k;j++) t[D->np[j]]=o[j]; fromchart(t,T,D->N,CG(D)); }
/* c: any basis of C, with nf functionals in columns N..; gives the chart, and c->k symbols for each functional.  Frees c. */
static In *chart_of(In *c,int high,int d,int nf,u16 *fs){ static u16 v[16640]; int N=c->N,k=c->k,g=d-W0; CHECK(d==(high?N-k:k),"d of a chart"); In *D=in_newf(N,d,nf);
  if(high){ rref(c); for(int j=0;j<d;j++){ dualrow(c,j,v); tochart(v,ROW(D,j),N,g); } }
  else for(int i=0;i<d;i++){ tochart(ROW(c,i),ROW(D,i),N,g); memcpy(ROW(D,i)+N,ROW(c,i)+N,2*nf); }
  rref(D); if(D->piv[g-1]!=g-1||D->piv[d-1]>=g+2*W0) die("fail 4 (chart)");
  for(int a=0;a<nf;a++) if(high){ memset(v,0,sizeof v); for(int i=0;i<k;i++) v[c->piv[i]]=ROW(c,i)[N+a]; highsyms(D,v,fs+(size_t)a*k); }
    else for(int i=0;i<d;i++){ fs[(size_t)a*k+i]=ROW(D,i)[N+a]; ROW(D,i)[N+a]=0; }
  in_free(c); return D; }
/* a basis of C in plain coordinates, with the functionals in columns N.. */
static In *code_of(In *D,int high,int nf,const u16 *fs){ static u16 v[16640]; int N=D->N,d=D->k,g=d-W0,k=high?N-d:d; In *c=in_newf(N,k,nf);
  if(!high){ for(int i=0;i<d;i++){ fromchart(ROW(D,i),ROW(c,i),N,g); for(int a=0;a<nf;a++) ROW(c,i)[N+a]=fs[(size_t)a*k+i]; } return c; }
  for(int j=0;j<k;j++){ dualrow(D,j,v); unchart(v+N-g,v+g,v,ROW(c,j),N,g); }   /* <x,x'> pairs P with Q' and Q with P' */
  for(int a=0;a<nf;a++){ highvec(D,fs+(size_t)a*k,v); for(int j=0;j<k;j++) ROW(c,j)[N+a]=dot(ROW(c,j),v,N); }
  return c; }
static u8 *puthead(u8 *o,In *D){ static u16 t[16640]; int g=CG(D),F=CF(D); u64 m=0; for(int a=0;a<W0;a++) m|=1ULL<<(D->piv[g+a]-g); le(o,m,6); o+=6;
  for(int a=0;a<W0;a++){ for(int j=0;j<F;j++) t[j]=ROW(D,g+a)[D->np[j]]; o=putrow(o,t,F); } return o; }
static In *gethead(const u8 *o,int N,int d){ static u16 t[16640]; In *D=in_new(N,d); int g=CG(D),F=CF(D),i; u64 m=0; memcpy(&m,o,6); o+=6;
  if(__builtin_popcountll(m)!=W0) die("fail 2"); for(i=0;i<g;i++) D->piv[i]=i; for(int j=0;j<48;j++) if(m>>j&1) D->piv[i++]=g+j; others(D);
  for(int a=0;a<W0;a++){ u16 *x=ROW(D,g+a); o=getrow(o,t,F); x[D->piv[g+a]]=1;
    for(int j=0;j<F;j++){ x[D->np[j]]=t[j]; if(t[j]&&D->np[j]<D->piv[g+a]) die("fail 2"); } } return D; }
static void body_of(In *D,u16 *b){ int g=CG(D),F=CF(D); for(int i=0;i<g;i++){ u16 *x=ROW(D,i); for(int j=0;j<F;j++) *b++=x[D->np[j]]; for(int j=0;j<i;j++) *b++=x[D->N-g+j]; } }
static void lift(In *D,u16 *x){ int g=CG(D),R=CR(D); for(int j=0;j<g;j++){ x[j]=0; x[g+R+j]=md(-dot(ROW(D,j)+g,x+g,R)); } }   /* chart coordinates; u is in place */
static void fill(In *D,const u16 *b){ int g=CG(D),R=CR(D),F=CF(D),Q=g+R;   /* Decoding; the header is in D */
  for(int i=0;i<g;i++){ u16 *x=ROW(D,i); x[i]=1; for(int j=0;j<F;j++) x[D->np[j]]=*b++; for(int j=0;j<i;j++) x[Q+j]=*b++; }
  for(int i0=0;i0<g;i0+=32) for(int j=i0;j<g;j++) for(int i=i0;i<i0+32&&i<=j;i++){ int s=dot(ROW(D,i)+g,ROW(D,j)+g,R);
    ROW(D,i)[Q+j]=i==j?md(-h*s):md(-s-ROW(D,j)[Q+i]); }
  for(int a=0;a<W0;a++) lift(D,ROW(D,g+a)); }
/* the field G, and polynomials through k points */
typedef struct{ int a,b; } G2;
static G2 gmul(G2 x,G2 y){ return (G2){(x.a*y.a+nu*x.b*y.b)%p,(x.a*y.b+x.b*y.a)%p}; }
static G2 ginv(G2 x){ int n=inv[md(x.a*x.a-nu*x.b*x.b)]; return (G2){x.a*n%p,md(-x.b*n)}; }
static G2 gdiff(int i,int j){ return (G2){md(i%p-j%p),md(i/p-j/p)}; }
/* body[i] is known for the indices i = ord[0..k-1]; fills in those of ord[k..V-1] */
static void interpolate(u16 **body,const int *ord,int k,long L){ G2 *w=zalloc(sizeof *w*k); u32 *acc=zalloc(4*L);
  for(int i=0;i<k;i++){ G2 x={1,0}; for(int j=0;j<k;j++) if(j!=i) x=gmul(x,gdiff(ord[i],ord[j])); w[i]=ginv(x); }
  for(int r=k;r<Vg;r++){ G2 all={1,0}; for(int j=0;j<k;j++) all=gmul(all,gdiff(ord[r],ord[j])); memset(acc,0,4*L);
    for(int i=0;i<k;i++){ G2 l=gmul(gmul(all,w[i]),ginv(gdiff(ord[r],ord[i]))); u32 a=l.a,b=l.b,n=nu*b%p; const u16 *x=body[ord[i]];
      for(long j=0;j<L;j+=2){ acc[j]+=a*x[j]+n*x[j+1]; acc[j+1]+=a*x[j+1]+b*x[j]; } }
    u16 *o=body[ord[r]]; for(long j=0;j<L;j++) o[j]=acc[j]%p; }
  free(w); free(acc); }

/* ---- one run.  zt is the true opening, known to neither party's code below and used only in checks. ---- */
typedef struct{ u32 r; int al,bo,a,b,xa[4][520],xb[4][520],ok,ans; u16 z[16500],zt[16500],*rr; In *c;
  In *ca,*cb; u16 *fa,*fb,tt[4096]; u8 *rec; size_t nrec; u16 *wd[2]; long score; } Run;   /* Alice's and Bob's chart and syndrome; true values of the
   reduced pairs; the record; the openings of the two cosets (Bob knows number 1-b) */
static u64 rs=88172645463325252ULL; static int rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return (rs>>20)%p; }   /* Marsaglia's xorshift */
static u8 abits[2][128];
static void alicebits(int try){ for(int w=0;w<2;w++){ St s; st_open(&s,w,9,0,try);
    for(int t=0;;t++){ if(t==64) die("fail 3 (bits)"); bytes(&s,abits[w],(Vg+7)/8); int o=0; for(int i=0;i<Vg;i++) o+=abits[w][i/8]>>i%8&1; if(abs(o-Vg/2)<=z0) break; } } }
static void setup(Run *R,u32 r){ R->r=r; R->al=r&1; R->bo=!R->al; St s;
  st_open(&s,R->al,1,0,r); R->a=byte(&s)&1; { int i=r%Ur/2; R->a=abits[R->al][i/8]>>i%8&1; } for(int i=0;i<4;i++) for(int j=0;j<=M+1;j++) R->xa[i][j]=sym(&s);
  st_open(&s,R->bo,1,0,r); R->b=byte(&s)&1; for(int i=0;i<4;i++){ for(int j=0;j<=M+1;j++) R->xb[i][j]=sym(&s); R->xb[i][0]=0; } }
static int off(Run *R,int t,int i){ int g=t+i/2; return t%2==R->b?R->xb[i][g]:md(2*R->xb[i][g+1]+La(R->xb[i],g)); }
static int sig[16500]; static u16 sg[16500],dd[16500],tv[16500];
static void check_z(Run *R,In *D,In *sent,In *c,int q,int from){ int N=c->N,g=CG(D),S=pad(N);   /* D decoded chart, c the code decoded from it */
  CHECK(!memcmp(D->piv,sent->piv,4*D->k),"pivots"); for(int i=0;i<D->k;i++) CHECK(!memcmp(ROW(D,i),ROW(sent,i),2*N),"decoded chart = sender's chart");
  if(R->ok){ for(int i=0;i<c->k;i++) CHECK((dot(ROW(c,i),R->zt,N)+dot(ROW(c,i)+N+1,R->tt,q))%p==ROW(c,i)[N],"the opening fits the syndrome");
    for(int j=from;j<N;j++) CHECK(R->zt[j]==1||R->zt[j]==p-1,"sign vector"); }
  u16 *v=zalloc(2*17*S),*t=v+16*S;
  for(int a=0;a<8;a++){ memset(t,0,2*S); for(int i=0;i<D->k;i++) axpy(t,ROW(D,i),rnd(),N); fromchart(t,v+a*S,N,g);
    for(int i=0;i<c->k;i++) axpy(v+(8+a)*S,ROW(c,i),rnd(),N); }
  for(int a=0;a<8;a++) for(int b=0;b<16;b++) CHECK(dot(v+a*S,v+b*S,N)==0,"D is orthogonal to D and to C");
  free(v); }
static void carry(Run *R,int t){ In *c=R->c,*A=R->ca; Step e=step(t+1); int N=LV(t+1).N,N1=LV(t).N,k1=c->k,un=e.u+e.c,Nr=c->N; u16 *z=R->z; St s; static u16 x[16640],y[16640],tg[4096];
  memset(dd,0,sizeof dd); for(int i=0;i<4;i++) dd[i]=md(-z[i]-La(R->xa[i],t+i/2));
  for(int i=0;i<un+e.q;i++){ int a=i-e.m,j=4+e.s1+2*(a-e.s1),v;
    if(a<0){ memset(x,0,sizeof x); for(int l=0;l<CF(A);l++) x[A->np[l]]=R->rr[i*CF(A)+l]; lift(A,x); fromchart(x,y,N,CG(A)); v=-dot(y,z,N); }
    else v=a<e.s1?z[4+a]:z[j]+io*z[j+1];
    if(i<un) dd[4+i]=md((i<e.u)-v); else tg[i-un]=md(v); }
  shift(c,dd); In *d=in_new(N1,k1); st_open(&s,R->al,6,t,R->r); mask(&s,N1-4,sig,sg);
  for(int i=0;i<k1;i++){ u16 *a=ROW(c,i),*b=ROW(d,i); memcpy(b,a,2*(4+e.u)); memcpy(b+4+e.u,a+4+un,2*(Nr-4-un)); b[N1]=md(a[Nr]-dot(a+Nr+1,tg,e.q)); apply(b+4,N1-4,sig,sg); }
  CHECK(t%2!=R->a&&R->ok,"a relayed commitment has an opening"); for(int j=0;j<Nr;j++) R->zt[j]=(R->zt[j]+dd[j])%p;
  for(int i=0;i<un;i++) CHECK(R->zt[4+i]==(i<e.u),"value of a marked coordinate"); for(int i=0;i<e.q;i++) CHECK(R->tt[i]==tg[i],"value of a reduced pair");
  memmove(R->zt+4+e.u,R->zt+4+un,2*(Nr-4-un)); apply(R->zt+4,N1-4,sig,sg);
  in_free(A); R->ca=chart_of(d,LV(t).A>0,(N1-LV(t).A-LV(t).B)/2,1,R->fa); }
static void header(Run *R,int t,int N,int d){ In *D=in_new(N,d); int g=CG(D),L=CR(D),S=pad(L),e=2*W0,T; St s; st_open(&s,R->al,10,t,R->r);
  u16 *v=zalloc(2UL*(e+16)*S),*b=zalloc(2UL*e*S);
  for(T=0;T<16;T++){ for(int j=0;j<L;j++) for(int i=0;i<e+16;i++) v[i*S+j]=sym(&s); if(frame(e,v,L,S,b)) break; } if(T==16) die("fail 3 (frame)");
  In *u=in_new(L,W0); for(int a=0;a<W0;a++){ memcpy(ROW(u,a),b+2*a*S,2*L); axpy(ROW(u,a),b+(2*a+1)*S,io,L); }
  rref(u); if(u->piv[W0-1]>=2*W0) die("fail 4 (header)");
  for(int i=0;i<g;i++) D->piv[i]=i; for(int a=0;a<W0;a++){ D->piv[g+a]=g+u->piv[a]; memcpy(ROW(D,g+a)+g,ROW(u,a),2*L); } others(D);
  free(v); free(b); in_free(u); in_free(R->ca); R->ca=D; R->ok=0; }
/* G0 is the first run of the half-batch; the run with index i is G0+2i */
static void alice_round(Run *G0,int t){ Cell c=LV(t); int N=c.N,d=(N-c.A-c.B)/2,k=t==M-1?kt:k0,nc=0,o,*ord=zalloc(4*Vg); long L=bodylen(N,d),L1=L+L%2; St s;
  u16 **body=zalloc(8*Vg);
  for(int i=0;i<Vg;i++) if(t<M-1&&t%2!=G0[2*i].a) ord[nc++]=i;
  o=nc; for(int i=0;i<Vg;i++) if(!(t<M-1&&t%2!=G0[2*i].a)) ord[o++]=i; CHECK(nc<=k,"relayed runs fit");
  for(int r=0;r<Vg;r++){ Run *R=G0+2*ord[r]; u16 *b=body[ord[r]]=zalloc(2*L1); R->fa=zalloc(2*c.k); st_open(&s,R->al,11,t,G0[2*r].r);
    if(r<nc){ carry(R,t); body_of(R->ca,b); if(L1>L) b[L]=sym(&s); }
    else{ header(R,t,N,d); if(r<k) for(long j=0;j<L1;j++) b[j]=sym(&s); }
    in_free(R->c); R->c=0; free(R->rr); R->rr=0; }
  interpolate(body,ord,k,L1);
  for(int r=0;r<Vg;r++){ int i=ord[r]; Run *R=G0+2*i; In *D=R->ca; if(r>=nc) fill(D,body[i]);
    st_open(&s,R->al,3,t,R->r); memset(R->z,0,sizeof R->z); for(int j=0;j<4;j++) R->z[j]=R->xa[j][t+j/2]; signs(&s,c.n,R->z+4);
    if(t%2==R->a){ if(c.A) highsyms(D,R->z,R->fa); else for(int j=0;j<d;j++){ fromchart(ROW(D,j),tv,N,CG(D)); R->fa[j]=dot(tv,R->z,N); }
      memcpy(R->zt,R->z,sizeof R->z); R->ok=1; }
    else if(t==M-1){ st_open(&s,R->al,2,0,R->r); for(int j=0;j<d;j++) R->fa[j]=sym(&s); }
    R->nrec=headlen(N,d)+rowlen(c.k)+(i<k?rowlen(L1):0); u8 *w=R->rec=zalloc(R->nrec); w=puthead(w,D); w=putrow(w,R->fa,c.k); if(i<k) w=putrow(w,body[i],L1);
    CHECK(w==R->rec+R->nrec,"length"); free(body[i]); free(R->fa); }
  free(body); free(ord); }
static void bob_reads(Run *G0,int t){ Cell c=LV(t); int N=c.N,d=(N-c.A-c.B)/2,k=t==M-1?kt:k0,*ord=zalloc(4*Vg); long L=bodylen(N,d),L1=L+L%2; u16 **body=zalloc(8*Vg);
  for(int i=0;i<Vg;i++){ Run *R=G0+2*i; ord[i]=i; body[i]=zalloc(2*L1); R->cb=gethead(R->rec,N,d); R->fb=zalloc(2*c.k);
    const u8 *g=getrow(R->rec+headlen(N,d),R->fb,c.k); if(i<k) getrow(g,body[i],L1); free(R->rec); }
  interpolate(body,ord,k,L1);
  for(int i=0;i<Vg;i++){ Run *R=G0+2*i; fill(R->cb,body[i]); free(body[i]); R->c=code_of(R->cb,c.A>0,1,R->fb); if(t<M-1) CHECK(R->ok,"an opening exists"); check_z(R,R->cb,R->ca,R->c,0,4); }
  free(body); free(ord); }
static void commitments(Run *R,int t){ for(int w=0;w<2;w++) alice_round(R+w,t);
  for(int i=0;i<Ur;i++) record(R[i].al,R[i].rec,R[i].nrec);
  for(int w=0;w<2;w++) bob_reads(R+w,t); }
static void reply(Run *R,int t){ In *c=R->c,*D=R->cb; Step e=step(t); Cell c1=LV(t-1); St s;
  int N=c->N,k=c->k,g=CG(D),L=CR(D),F=CF(D),S=pad(L),un=e.u+e.c,Nr=c1.N+e.c,dr=(c1.N-c1.A-c1.B)/2+e.c,k1=c1.k,pl=N-4-e.s,T,high=c1.A>0;
  In *x=in_newf(N,k+e.m,1+e.m); u16 *r=zalloc(2UL*e.m*S),*rp=zalloc(2UL*e.m*N);   /* C+, with f and the co_i in columns N, N+1, .. */
  for(int i=0;i<k;i++) memcpy(ROW(x,i),ROW(c,i),2*(N+1));
  if(e.y){ u16 *v=zalloc(2UL*(e.y+16)*S),*b=zalloc(2UL*e.y*S); st_open(&s,R->bo,4,t,R->r);
    for(T=0;T<16;T++){ memset(v,0,2UL*(e.y+16)*S); for(int j=0;j<F;j++) for(int i=0;i<e.y+16;i++) v[i*S+D->np[j]-g]=sym(&s);
      for(int a=0;a<W0;a++) for(int i=0;i<e.y+16;i++) v[i*S+D->piv[g+a]-g]=md(-dot(v+i*S,ROW(D,g+a)+g,L));
      if(frame(e.y,v,L,S,b)) break; } if(T==16) die("fail 3 (frame)");
    for(int i=0;i<e.m;i++){ int j=i<e.y1?i:e.y1+2*(i-e.y1); u16 *y=r+i*S; memcpy(y,b+j*S,2*S); if(i>=e.y1) axpy(y,b+(j+1)*S,io,L);
      for(int a=0;a<W0;a++) axpy(y,ROW(D,g+a)+g,md(-y[D->piv[g+a]-g]),L);
      memcpy(tv+g,y,2*L); lift(D,tv); fromchart(tv,rp+i*N,N,g); memcpy(ROW(x,k+i),rp+i*N,2*N); ROW(x,k+i)[N+1+i]=1; }
    free(v); free(b); }
  int n=k+e.m;
  for(int j=4+e.s1;j<4+e.s;j+=2){ int i; for(i=n-1;i>=0;i--) if(md(ROW(x,i)[j+1]-io*ROW(x,i)[j])) break; if(i<0) die("fail 4 (kept words)");
    static u16 pv[20000]; memcpy(pv,ROW(x,i),2*x->S); n--; if(i!=n) memcpy(ROW(x,i),ROW(x,n),2*x->S); scale(pv,inv[md(pv[j+1]-io*pv[j])],x->S);
    for(i=0;i<n;i++) axpy(ROW(x,i),pv,md(io*ROW(x,i)[j]-ROW(x,i)[j+1]),x->S); }
  CHECK(n==k1&&Nr==4+un+pl,"size of the reply");
  In *d=in_newf(Nr,k1,1+e.q); st_open(&s,R->bo,5,t,R->r); mask(&s,pl,sig,sg); int neg=t%2!=R->b,q1=e.m-e.y1;
  for(int i=0;i<k1;i++){ u16 *a=ROW(x,i),*y=ROW(d,i); for(int j=0;j<4;j++) y[j]=neg?md(-a[j]):a[j];
    memcpy(y+4,a+N+1,2*e.y1); memcpy(y+4+e.y1,a+4,2*e.s1); memcpy(y+4+un,a+4+e.s,2*pl); y[Nr]=a[N];
    for(int j=0;j<e.q;j++) y[Nr+1+j]=j<q1?a[N+1+e.y1+j]:a[4+e.s1+2*(j-q1)];
    apply(y+4+un,pl,sig,sg); }
  memset(dd,0,sizeof dd); for(int i=0;i<4;i++) dd[i]=off(R,t,i); shift(d,dd); in_free(x); in_free(c);
  if(R->ok){ u16 *z=R->zt; memset(tv,0,sizeof tv); for(int i=0;i<4;i++) tv[i]=md((neg?-z[i]:z[i])+dd[i]);
    for(int i=0;i<un;i++) tv[4+i]=i<e.y1?md(-dot(rp+i*N,z,N)):z[4+i-e.y1];
    for(int j=0;j<e.q;j++){ int l=4+e.s1+2*(j-q1); R->tt[j]=j<q1?md(-dot(rp+(e.y1+j)*N,z,N)):md(z[l]+io*z[l+1]); }
    memcpy(tv+4+un,z+4+e.s,2*pl); apply(tv+4+un,pl,sig,sg); memcpy(z,tv,sizeof tv); }
  long Lb=bodylen(Nr,dr); u16 *fs=zalloc(2UL*(1+e.q)*k1),*b=zalloc(2*Lb); In *E=chart_of(d,high,dr,1+e.q,fs); body_of(E,b);
  size_t len=(size_t)e.m*rowlen(F)+headlen(Nr,dr)+rowlen(Lb)+(size_t)(1+e.q)*rowlen(k1); u8 *buf=zalloc(len),*w=buf;
  for(int i=0;i<e.m;i++){ for(int j=0;j<F;j++) tv[j]=r[i*S+D->np[j]-g]; w=putrow(w,tv,F); }
  w=puthead(w,E); w=putrow(w,b,Lb); for(int a=0;a<=e.q;a++) w=putrow(w,fs+(size_t)a*k1,k1); CHECK(w==buf+len,"length"); record(R->bo,buf,len);
  free(r); free(rp); free(R->fb); in_free(D); R->cb=0; memset(b,0,2*Lb); memset(fs,0,2UL*(1+e.q)*k1);
  const u8 *o=buf; R->rr=zalloc(2UL*e.m*F); for(int i=0;i<e.m;i++) o=getrow(o,R->rr+i*F,F);   /* Alice reads (in full also where she ignores the reply, for the checks) */
  In *A=gethead(o,Nr,dr); o=getrow(o+headlen(Nr,dr),b,Lb); for(int a=0;a<=e.q;a++) o=getrow(o,fs+(size_t)a*k1,k1);
  fill(A,b); R->c=code_of(A,high,1+e.q,fs); check_z(R,A,E,R->c,e.q,4+un); in_free(A); in_free(E); free(buf); free(b); free(fs); }

/* the noise of l samples on n coordinates; sample j starts at e+j*N */
static void noise(St *s,u16 *e,int N,int n,int l){ int a1[64],a2[64]; u16 x[64];
  for(int j=0;j<l;j++) a1[j]=n1,a2[j]=n2;
  for(int i=0;i<n;i++){ u32 d=2*(n-i),lo=65536%d; bytes(s,(u8*)x,2*l);
    for(int j=0;j<l;j++){ int t=0; while(x[j]*d%65536<lo){ if(t++==64) die("fail 3 (noise)"); x[j]=num(s,2); }
      int v=x[j]*d/65536,g=v/2<a2[j]?2:v/2<a2[j]+a1[j]; a2[j]-=g==2; a1[j]-=g==1; e[j*N+i]=g&&v%2?p-g:g; } }
  for(int j=0;j<l;j++){ u16 *y=e+j*N; int w1=0,w2=0,w=0; for(int i=0;i<n;i++) w1+=y[i]==1||y[i]==p-1,w2+=y[i]==2||y[i]==p-2,w+=!!y[i];
    CHECK(w1==n1&&w2==n2&&w==n1+n2,"noise weights"); } }
/* acc[j] = sum over i < k of e[j][at[i]] times row i of G (at = 0: e[j][i]); at most four entries are outside -2..2 */
static void product(u16 *acc,const u16 *G,int S,int k,const u16 *e,int N,const int *at,int l,int (*nz)[2]){
  u16 q=p,m=65536/p,big=32768/p*p; int cn[64],part=(big/p-4*p-1)/2;   /* so many terms fit 16 bits */
  for(int j=0;j<l;j++){ cn[j]=0; for(int i=0;i<k;i++){ int g=e[j*N+(at?at[i]:i)],*z=nz[j*k+cn[j]]; z[0]=i*S; z[1]=g>p-3?g-p:g; cn[j]+=!!g; } }
  for(int t=0;t<S;t+=128) for(int j=0;j<l;j++) for(int i0=0;i0<=cn[j];i0+=part){ V *a=(V*)(acc+j*S+t); if(!i0) memset(a,0,256); V a0=a[0]+big,a1=a[1]+big,a2=a[2]+big,a3=a[3]+big;   /* plus a multiple of p */
    for(int i=i0;i<cn[j]&&i<i0+part;i++){ V *b=(V*)(G+nz[j*k+i][0]+t); u16 d=nz[j*k+i][1]; a0+=b[0]*d; a1+=b[1]*d; a2+=b[2]*d; a3+=b[3]*d; }
    a[0]=a0; a[1]=a1; a[2]=a2; a[3]=a3; for(int i=0;i<128;i++) acc[j*S+t+i]=red(acc[j*S+t+i],q,m); } }

/* ---- the final phase ---- */
static void move(Run *R,const u16 *x,int co0,int co1,u16 *y,int n){ u16 a[2][6]={{x[0],x[1],co0,co1,x[2],x[3]},{co0,co1,x[2],x[3],x[0],x[1]}};
  memcpy(y,a[R->b],12); memcpy(y+6,x+4,2*n); apply(y+6,n,sig,sg); }
static void carried(Run *R,const u16 *x,const int *sp,u16 *y,int n){ move(R,x,0,0,y,n);
  for(int i=0;i<2;i++){ if(R->b) y[2+i]=md(y[2+i]-R->xb[2+i][2]); y[4+i]=md(y[4+i]+sp[2*R->b+i]); } }
static int claim(Run *R,int i){ return R->a?md(-h*R->xa[2+i][0]):R->xa[i][0]; }
static void pair_bob(Run *R){ In *D=R->cb; int N=D->N,d=D->k,n=N-4,g=CG(D),L=CR(D),F=CF(D),S=pad(L),N2=N+2,S2=pad(N2),k=N-d,b=R->b,T,sp[4]; St s; static u16 x[16640],y[16640];
  CHECK(LV(0).A>0&&R->ok,"round 0 is high and has an opening"); u16 *v=zalloc(2UL*18*S),*r=zalloc(2UL*2*S); st_open(&s,R->bo,4,0,R->r);
  for(T=0;T<16;T++){ memset(v,0,2UL*18*S); for(int j=0;j<F;j++) for(int i=0;i<18;i++) v[i*S+D->np[j]-g]=sym(&s);
    for(int a=0;a<W0;a++) for(int i=0;i<18;i++) v[i*S+D->piv[g+a]-g]=md(-dot(v+i*S,ROW(D,g+a)+g,L));
    if(frame(2,v,L,S,r)) break; } if(T==16) die("fail 3 (frame)");
  st_open(&s,R->bo,5,0,R->r); mask(&s,n,sig,sg); In *c=in_newf(N2,d+2,0);
  for(int i=0;i<d;i++){ fromchart(ROW(D,i),x,N,g); move(R,x,0,0,ROW(c,i),n); }
  for(int i=0;i<2;i++){ u16 *u=r+i*S; for(int a=0;a<W0;a++) axpy(u,ROW(D,g+a)+g,md(-u[D->piv[g+a]-g]),L);
    memcpy(y+g,u,2*L); lift(D,y); fromchart(y,x,N,g); move(R,x,i==0,i==1,ROW(c,d+i),n); }
  free(v); free(r); v=zalloc(2UL*8*S2);
  for(int a=0;a<8;a++){ for(int i=0;i<d+2;i++) axpy(v+a*S2,ROW(c,i),rnd(),N2);   /* checker: eight random words against every row */
    for(int i=0;i<d+2;i++) CHECK(dot(v+a*S2,ROW(c,i),N2)==0,"X is self-orthogonal"); }
  free(v); In *E=chart_of(c,0,d+2,0,0); st_open(&s,R->bo,2,0,R->r); for(int i=0;i<4;i++) sp[i]=sym(&s);
  u16 *fs=zalloc(4*k),*z=R->wd[1-b]=zalloc(2*S2); highvec(D,R->fb,x); carried(R,x,sp,y,n); highsyms(E,y,fs+b*k);
  for(int i=0;i<2;i++){ if(b) z[i]=R->xb[i][1]; else z[2+i]=md(-h*R->xb[2+i][1]); z[4+i]=sp[2*(1-b)+i]; }
  st_open(&s,R->bo,3,0,R->r); signs(&s,n,z+6); highsyms(E,z,fs+(1-b)*k);
  carried(R,R->zt,sp,R->wd[b]=zalloc(2*S2),n);   /* checker: the opening of coset b */
  long Lb=bodylen(N2,d+2); u16 *bd=zalloc(2*Lb); body_of(E,bd); size_t len=headlen(N2,d+2)+rowlen(Lb)+2*rowlen(k); u8 *buf=zalloc(len),*w=puthead(buf,E);
  w=putrow(w,bd,Lb); for(int a=0;a<2;a++) w=putrow(w,fs+a*k,k); CHECK(w==buf+len,"length"); record(R->bo,buf,len);
  in_free(D); in_free(R->ca); in_free(R->c); free(R->fb); R->cb=E; memset(bd,0,2*Lb); memset(fs,0,4*k);
  In *A=R->ca=gethead(buf,N2,d+2); const u8 *o=getrow(buf+headlen(N2,d+2),bd,Lb); for(int a=0;a<2;a++) o=getrow(o,fs+a*k,k);   /* Alice reads */
  fill(A,bd); R->fa=fs; free(bd); free(buf);
  CHECK(!memcmp(A->piv,E->piv,4*A->k),"pivots"); for(int i=0;i<A->k;i++) CHECK(!memcmp(ROW(A,i),ROW(E,i),2*N2),"decoded chart = sender's chart");
  for(int a=0;a<2;a++){ u16 *t=R->wd[a]; highsyms(A,t,x); CHECK(!memcmp(x,fs+a*k,2*k),"S(j) is the reduced true word");
    for(int j=6;j<N2;j++) CHECK(t[j]==1||t[j]==p-1,"sign vector");
    CHECK(!t[2-2*a]&&!t[3-2*a],"the other pair is 0"); }
  if(R->a==b) for(int i=0;i<2;i++) CHECK(R->wd[b][2*b+i]==claim(R,i),"value = candidate");
  if(R->a&&b) for(int i=0;i<2;i++) CHECK(R->zt[i]==R->wd[0][i],"last value at round 0"); }
static void samples(Run *R){ In *A=R->ca,*B=R->cb; int N=A->N,D=A->k,g=CG(A),n=N-6,S=pad(D+2),a=R->a,b=R->b,cl[2]={claim(R,0),claim(R,1)}; static u16 co[2][16640]; St s;
  u16 *G=zalloc(2UL*N*S),*e=zalloc(2*64*N),*out=zalloc(2*64*(D+2)),*in=zalloc(2*64*(D+2)),*acc=zalloc(2*64*S); int (*nz)[2]=zalloc(8*64*N); u8 *buf=zalloc((D+2)*rowlen(64));
  for(int j=0;j<D+2;j++){ if(j<D) fromchart(ROW(A,j),tv,N,g); else highvec(A,R->fa+(j-D)*(N-D),tv); for(int i=0;i<N;i++) G[i*S+j]=tv[i]; }
  for(int t=0;t<2;t++){ tochart(R->wd[t],tv,N,g); for(int j=0;j<D;j++) co[t][j]=tv[B->piv[j]]; }
  in_free(A); in_free(B); free(R->fa); st_open(&s,R->al,7,0,R->r); R->score=0;
  for(int j0=0;j0<J;j0+=64){ int l=J-j0<64?J-j0:64;
    for(int i=0;i<2;i++) for(int j=0;j<l;j++) e[j*N+2*a+i]=sym(&s);
    noise(&s,e+6,N,n,l); product(acc,G,S,N,e,N,0,l,nz);
    for(int j=0;j<l;j++){ u16 *mu=e+j*N+2*a; for(int i=0;i<D+2;i++) out[i*64+j]=acc[j*S+i]; out[(D+a)*64+j]=md(acc[j*S+D+a]-mu[0]*cl[0]-mu[1]*cl[1]); }
    u8 *w=buf; for(int i=0;i<D+2;i++) w=putrow(w,out+i*64,l); record(R->al,buf,w-buf);
    const u8 *o=buf; for(int i=0;i<D+2;i++) o=getrow(o,in+i*64,l);   /* Bob reads coset 1-b; the checker reads both */
    u32 sm[2][64]={{0}}; for(int i=0;i<D;i++) for(int j=0;j<64;j++) sm[0][j]+=in[i*64+j]*co[0][i],sm[1][j]+=in[i*64+j]*co[1][i];
    for(int j=0;j<l;j++) for(int t=0;t<2;t++){ int rho=md(in[(D+t)*64+j]+sm[t][j]),y=h*rho%p; u16 *mu=e+j*N+2*a,*z=R->wd[t];
      CHECK(rho==md(dot(e+j*N+6,z+6,n)+(t==a)*(mu[0]*(z[2*a]-cl[0])+mu[1]*(z[2*a+1]-cl[1]))),"decryption");
      if(t==1-b) R->score+=y<md(-y)?y:md(-y); } }
  R->ans=R->score>theta;
  free(G); free(e); free(out); free(in); free(acc); free(nz); free(buf); free(R->wd[0]); free(R->wd[1]); }

/* ---- session ---- */
static u8 bits[2][215],hd[55],tr[2][136]; static int kept[1300],nk,wrong,pair[4]; static u32 runs;
static void batch(int g){ Run *R=zalloc(g*sizeof *R); u8 *o=zalloc(3*g);
  for(int i=0;i<g;i++) setup(R+i,runs++);
  commitments(R,M-1); for(int t=M-1;t>=1;t--){ for(int i=0;i<g;i++) reply(R+i,t); commitments(R,t-1); }
  for(int i=0;i<g;i++) pair_bob(R+i); for(int i=0;i<g;i++) samples(R+i);
  for(int w=0;w<2;w++){ int n=0; for(int i=0;i<g;i++) if(R[i].bo==w) o[n++]=R[i].ans; record(w,o,n); }
  for(int i=0;i<g;i++){ int j=R[i].r%Ur; pair[2*R[i].a+R[i].b]++; if(R[i].ans) continue;
    bits[R[i].al][j/8]|=R[i].a<<j%8; bits[R[i].bo][j/8]|=R[i].b<<j%8; kept[nk++]=j; wrong+=R[i].a!=R[i].b; }
  free(R); free(o); }
static void tcr(int w){ le(hd+1,1,6); X2(8,hd,7+LS,bits[w],LX,tr[w],136); }   /* tag | confirmation | key IR | key RI of the string of party w */
static int flips(int left,int from){ if(!left){ tcr(0); return !memcmp(tr[0],tr[1],LS); }
  for(int i=from;i<nk;i++){ int j=kept[i]; bits[0][j/8]^=1<<j%8; if(flips(left-1,i+1)) return 1; bits[0][j/8]^=1<<j%8; } return 0; }
static void hex(const u8 *d,int n){ putchar(' '); for(int i=0;i<n;i++) printf("%02x",d[i]); }
int main(int ac,char **av){ if(ac<3) die("use: second FILE v"); params(av[1]); int v=atoi(av[2]); trace=getenv("TRACE")&&atoi(getenv("TRACE"));
  { u8 o[4]; X2(0x61,"bc",2,"",0,o,4); CHECK(!memcmp(o,"\x48\x33\x66\x60",4),"SHAKE256(abc)"); }
  static u8 li[12000]; u8 *q=li,E[2][81],he[136],T[128],sp[96];
#define U(x) (le(q,x,4),q+=4)
  U(p); U(M); for(int i=0;i<M;i++){ U(cell[i].n); U(cell[i].A); U(cell[i].B); }
  U(n1); U(n2); U(J); U(theta); U(Ur); U(K0); U(K1); U(Fl); U(tries); U(1); U(Ur); U(4); U(z0); U(c1); U(kt);
  for(int w=0;w<2;w++){ P[w].name="IR"[w]; E[w][0]=w; for(int i=0;i<LE;i++) E[w][1+i]=128*w+i+16*v;
    memcpy(he+68*w,"eKX!",4); X2(1,li,q-li,li,0,he+68*w+4,32); X2(2,E[w],1+LE,he+68*w+4,32,he+68*w+36,32); memcpy(sp+32*w,he+68*w+36,32); }
  for(int w=0;w<2;w++){ X2(3,E[w],1+LE,sp,64,P[w].seed,LE); record(w,he+68*w,68); }
  int done=0;
  for(int try=1;try<=tries&&!done;try++){ nk=wrong=0; memset(bits,0,sizeof bits); alicebits(try);
    batch(Ur);
    fprintf(stderr,"batch %d: kept %d%s, unequal %d; ",try,nk,nk<K0?" (too few)":nk>K1?" (too many)":"",wrong); if(trace) fputc('\n',stderr); if(nk<K0||nk>K1) continue;
    St s; st_open(&s,1,8,0,try); for(int i=0;i<LS;i++) sp[i]=byte(&s); hd[0]=try; memcpy(hd+7,sp,LS); tcr(1);
    memcpy(sp+LS,tr[1],LS); record(1,sp,2*LS); int f=0; while(f<=Fl&&!flips(f,0)) f++;
    CHECK(f<=Fl?f==wrong:wrong>Fl,"number of flips"); u8 b[33]={0}; if(f<=Fl){ b[0]=1; memcpy(b+1,tr[0]+LS,LC); } record(0,b,1+LC); if(!b[0]) continue;
    if(memcmp(b+1,tr[1]+LS,LC)) die("fail 6"); CHECK(!memcmp(tr[0]+LS+LC,tr[1]+LS+LC,64),"equal keys"); done=try;
  }
  digest(P,T); digest(P+1,T+64); char *f=strrchr(av[1],'/');
  printf("%s %d %u %d %llu %llu",f?f+1:av[1],v,runs,done?done:tries,(unsigned long long)P[0].len,(unsigned long long)P[1].len);
  hex(T,16); hex(T+64,16); if(done){ hex(tr[0]+LS+LC,32); hex(tr[0]+LS+LC+32,32); puts(""); } else puts(" no key");
  fprintf(stderr,"checks passed %ld; runs with (a,b) = 00, 01, 10, 11: %d %d %d %d\n",nchecks,pair[0],pair[1],pair[2],pair[3]); return !done; }
