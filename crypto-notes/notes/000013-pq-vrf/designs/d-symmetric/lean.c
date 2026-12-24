// The slim proof with AES trees, and the Ascon VRF on it, end to end. For timing and test vectors only; bench.py builds and runs it.
// With -DASCON=0, only the proof system runs, at -DWITNESS and -DDEGREE.
// -DASCON=1 with -DWITNESS=840 is the Ascon VRF with its self-binding 136-bit key; 832 gives the 128-bit form.
#include "../../model/bench/prims.h"
typedef B128 K;
#define INT(x) _mm_set_epi64x(0,x)
#define ONE INT(1)
#define ALL(b) _mm_set1_epi64x(-(u64)(b))
#define BIT(p,i) (((const u8*)(p))[(i)>>3]>>((i)&7)&1)
#define CL _mm_clmulepi64_si128
#define LD(p) _mm_loadu_si128((const K*)(p))
enum{ L=WITNESS, D=DEGREE, NQ=D>2?D-1:0, NM=NQ+4, FB=L/8-16, KB=16, YB=ASCON?40:16, PKB=56, COLS=20, LINES=2*L+NM+72, BOUND=ASCON&&L==840 };
typedef struct{K l,m,h;} U;
INL void mac(U*u,K a,K b){u->l^=CL(a,b,0);u->m^=CL(a,b,1)^CL(a,b,16);u->h^=CL(a,b,17);}
INL K red(U u){u.m^=CL(u.h,INT(0x87),1)^_mm_slli_si128(u.h,8);return u.l^CL(u.m,INT(0x87),1)^_mm_slli_si128(u.m,8);}
INL K mul(K a,K b){U u={0};mac(&u,a,b);return red(u);}
INL K dot(const K*a,const K*b,int n){U u={0};FOR(i,n)mac(&u,a[i],b[i]);return red(u);}
INL int parity(K a){return __builtin_parityll(a[0]^a[1]);}
static K inv(K a){K r=ONE;FOR(i,127){a=mul(a,a);r=mul(r,a);}return r;}
INL u32 bits(const void*p,int at,int n){u64 x;memcpy(&x,(const u8*)p+at/8,8);return x>>at%8&((1ul<<n)-1);}

typedef struct{const void*p;size_t n;} Part;
static void shake(void*out,int n,u8 tag,const Part*a){u64 s[25]={tag};u8*b=(u8*)s;int at=1;      // SHAKE256
  for(;a->p;a++)for(int i=0;i<a->n;){int m=a->n-i<136-at?a->n-i:136-at;FOR(j,m)b[at+j]^=((const u8*)a->p)[i+j];i+=m;if((at+=m)==136)keccak1(s),at=0;}
  b[at]^=31;b[135]^=128;keccak1(s);memcpy(out,s,n);}
#define HASH(out,n,tag,...) shake(out,n,tag,(Part[]){__VA_ARGS__,{0}})
static void stream(K*o,int n,const K*h){K rk[15];aes256_ks(rk,h[0],h[1]);aesctr(rk,14,o,n,0);}

// ---------------- the relations ----------------
typedef struct{u8 pk[PKB],x[32],y[YB];} Stmt;
static K wide[L] AL;                                            // the witness bits, as masks
static void setbit(int i,u64 b){wide[i]=ALL(b);}

static const int ROT[5][2]={{19,28},{61,39},{1,6},{10,17},{7,41}};
#define RC(r) (0xf0-15*(r))
#define AND(a,b) ((a)&(b))
#define SBOX(T,x,M,one) {T t[5];x[0]^=x[4];x[4]^=x[3];x[2]^=x[1];UFOR(i,5)t[i]=M(x[(i+1)%5]^one,x[(i+2)%5]);UFOR(i,5)x[i]^=t[i]; \
  x[1]^=x[0];x[0]^=x[4];x[3]^=x[2];x[2]^=one;}
#define SBOXI(T,x,M,one) {T t[5];x[2]^=one;x[3]^=x[2];x[0]^=x[4];x[1]^=x[0];UFOR(i,5)t[i]=x[(i+2)%5]^M(x[(i+3)%5]^one,x[(i+4)%5]); \
  UFOR(i,5)t[i]=M(x[(i+1)%5]^one,t[i]);UFOR(i,5)x[i]^=t[i];x[2]^=x[1];x[4]^=x[3];x[0]^=x[4];}
static void lam(u64*x,int times){FOR(t,times)FOR(i,5)x[i]^=ROL(x[i],-(ROT[i][0]<<t)&63)^ROL(x[i],-(ROT[i][1]<<t)&63);}   // 6 times is the inverse
static void ascon(u8*y,u8*mid,const u64*k,const u64*h){u64 x[5];memcpy(x,h,40);if(BOUND)x[0]^=k[0],x[4]^=k[1],x[2]^=k[2]&255;else x[1]^=k[0],x[2]^=k[1];
  FOR(r,12){if(r==6)memcpy(mid,x,40);x[2]^=RC(r);SBOX(u64,x,AND,~0ul)if(r==11)x[3]^=k[0],x[4]^=k[1];lam(x,1);}memcpy(y,x,40);}
INL Z window(const Z*z,int j){Z a=z[j/4%16],b=z[(j/4+1)%16];
  return j%4==0?a:j%4==1?_mm512_alignr_epi64(b,a,2):j%4==2?_mm512_alignr_epi64(b,a,4):_mm512_alignr_epi64(b,a,6);}
INL void lamK(K*s,int times){UFOR(i,5){Z z[16],o[16];UFOR(j,16)z[j]=((Z*)s)[16*i+j];
  UFOR(t,times){UFOR(j,16)o[j]=z[j]^window(z,4*j+(ROT[i][0]<<t))^window(z,4*j+(ROT[i][1]<<t));UFOR(j,16)z[j]=o[j];}UFOR(j,16)((Z*)s)[16*i+j]=z[j];}}
NOINL void mix(K*s){lamK(s,1);} NOINL void unmix(K*s){lamK(s,6);}
static void rc(K*s,int r){FOR(j,8)s[128+j]^=INT(RC(r)>>j&1);}
NOINL void fwd(K*s,int r){rc(s,r);FOR(j,64){K x[5];UFOR(i,5)x[i]=s[64*i+j];SBOX(K,x,mul,ONE)UFOR(i,5)s[64*i+j]=x[i];}mix(s);}
NOINL void back(K*s,int r){unmix(s);FOR(j,64){K x[5];UFOR(i,5)x[i]=s[64*i+j];SBOXI(K,x,mul,ONE)UFOR(i,5)s[64*i+j]=x[i];}rc(s,r);}
NOINL void keyed(K*s,const void*pub,int last,const K*w){u64 m[4][5],p[5];memcpy(p,pub,40);if(last)lam(p,6);else p[2]^=RC(0);
  FOR(k,4){u64*x=m[k];memcpy(x,p,40);x[last?3:!BOUND]^=-(u64)(k&1);x[last||BOUND?4:2]^=-(u64)(k>>1);if(last)SBOXI(u64,x,AND,~0ul)else SBOX(u64,x,AND,~0ul)}
  FOR(i,5){u64 c[3]={m[0][i]^m[1][i],m[0][i]^m[2][i],m[0][i]^m[1][i]^m[2][i]^m[3][i]};
    FOR(j,16){Z z=_mm512_maskz_set1_epi64(_pdep_u32(m[0][i]>>4*j,0x55),1);
      UFOR(k,3)z=_mm512_mask_xor_epi64(z,3*_pdep_u32(c[k]>>4*j,0x55),z,((Z*)w)[(k<2?16*k:2*KB)+j]);((Z*)s)[16*i+j]=z;}}
  if(BOUND&&!last){p[2]^=255;SBOX(u64,p,AND,~0ul)FOR(i,5)FOR(j,8)s[64*i+j]^=w[832+j]&ALL((p[i]^m[0][i])>>j&1);}
  if(last)rc(s,11);else mix(s);}
static u64 MM[320][4] AL;                                       // the public key's two random matrices
static void matrix(const u8*pk,int t){K h[2];HASH(h,32,'M'+t,{pk,16+20*t});stream((K*)MM[160*t],320,h);}
NOINL void masked(K*s,const u8*p,const K*w){K tab[50][16];FOR(t,50){tab[t][0]=INT(0);UFOR(k,4)FOR(j,1<<k)tab[t][j+(1<<k)]=tab[t][j]^w[4*t+k+640*(t>=48)];}
  FOR(j,320){K x=INT(BIT(p,j));UFOR(t,25){u8 b=((u8*)MM[j])[t];x^=tab[2*t][b&15]^tab[2*t+1][b>>4];}s[j]=x;}}
static K call(const K*w,const K*mid,const u64*h,const u8*y,const K*chi){K a[320] AL,b[320] AL,sum=INT(0);
  FOR(half,2){if(half){memcpy(a,mid,sizeof a);if(BOUND&&mid==w+512)masked(b,y,w);else keyed(b,y,1,w);}else{keyed(a,h,0,w);memcpy(b,mid,sizeof b);}
    FOR(r,3)fwd(a,5*half+1+r);FOR(r,2)back(b,5*half+5-r);FOR(j,320)a[j]^=b[j];sum^=dot(a,chi+320*half,320);}return sum;}
static u64 hF[5],hK[5];
static void points(const Stmt*s){if(ASCON){HASH(hF,40,'F',{s,PKB+32});HASH(hK,40,'K',{s,16});}}
enum{CHI=ASCON?1280:0};
static K high(const Stmt*s,const K*w,const K*chi){if(!ASCON)return INT(0);        // the batched constraints of degree above 2, at a point of K^L
  K r=call(w,w+8*KB+64,hF,s->y,chi);r^=call(w,w+512,hK,s->pk+16,chi+640);return r;}
INL int low(int mode,Stmt*s,const K*v,K*a,K*b,K delta){int k=0;     // the quadratic constraints
  FOR(c,L){if(mode==1)a[k]=v[c];b[k++]=mul(v[c],v[c]^delta);}
  if(ASCON)FOR(j,64){K p=v[8*KB+j];if(mode==1)a[k]=v[j]&wide[64+j]^v[64+j]&wide[j]^p;b[k++]=mul(v[j],v[64+j])^mul(p,delta);}
  return k;}
NOINL void keygen(Stmt*s,const u64*k){u8 mid[40];
  HASH(hK,40,'K',{s,16});ascon(s->pk+16,mid,k,hK);
  if(BOUND){u64 x[5];memcpy(x,mid,40);FOR(r,5){x[2]^=RC(r+6);SBOX(u64,x,AND,~0ul)lam(x,1);}memcpy(s->pk+16,x,40);
    FOR(j,320){if(j%160==0)matrix(s->pk,j/160);u64*m=MM[j];s->pk[16+j/8]^=__builtin_parityll(m[0]&k[0]^m[1]&k[1]^m[2]&k[0]&k[1]^m[3]&k[2]&255)<<j%8;}}}
NOINL void evaluate(Stmt*s,u8*w,u8*output,const u64*k){u8 pk[40];memset(w,0,L/8);memcpy(w,k,KB);if(BOUND)w[104]=k[2];points(s);
  if(ASCON){*(u64*)(w+KB)=k[0]&k[1];ascon(s->y,w+KB+8,k,hF);ascon(pk,w+64,k,hK);}
  HASH(output,32,'O',{s,sizeof*s});}

// ---------------- the proof system ----------------
static struct{u32 relation,tau,b,com,depth[20],mod[20];K M,lift[128],liftT[128],Wt[128],f[312],g[312],W[312];} G;
static K salt[2],saltk[15],node[1<<22] AL,rows[132][COLS],total[20][COLS],vander[D][D];
static int oGarb,oAlpha,oPoly,oSeeds,oComs,oDelta,oCtr,size; static u64 threshold; static double grind_ns,trials;
INL void key(K*rk,int kind,int i,int j){aes128_ks(rk,aes1(saltk,14,_mm_set_epi32(0,kind,i,j)));}
INL K sigma(K x){return _mm_shuffle_epi32(x,78)^x&INT(-1);}
INL K fold(K*acc,const K*x){K a=x[2]^x[3],c=x[6]^x[7],h=x[4]^x[5]^c;acc[0]^=x[1]^x[3]^x[5]^x[7];acc[1]^=a^c;acc[2]^=h;return x[0]^x[1]^a^h;}
INL void fold_up(K*acc,const K*sums,int j){K s=fold(acc+3,sums);acc[23]^=s;for(;j;j&=j-1)acc[__builtin_ctz(j)]^=s;}
// Grows the trees, from top and offset (prover) or from the proof. Column 0 is the leaf itself; the rest is its tape.
NOINL void expand(u64x8*digest,const K*top,K offset,const u8*proof){u64x8 s[25]={0};u8 buf[3392] AL;int have=0,at=0,extra=G.com-16;
  FOR(i,G.tau){int n=G.depth[i],hid=proof?bits(proof+oDelta,at,n):-1,cols=1+(8*(extra+FB)+NM*n+127)/128;K rk[COLS+1][11],acc[COLS+1][24];
    if(!proof)node[0]=top[i],node[1]=top[i]^offset;
    FOR(t,n){if(t){key(rk[0],0,i,t);
        if(t<3)FOR(j,1<<t){K e=aes1(rk[0],10,node[j]^INT(j))^sigma(node[j]);node[j+(1<<t)]=node[j]^e;node[j]=e;}
        else for(int j=0;j<1<<t;j+=8){K x[8],*p=node+j;UFOR(a,8)x[a]=p[a]^INT(j)^INT(a);aes8(rk[0],10,x);UFOR(a,8){K o=p[a],e=x[a]^sigma(o);p[a]=e;p[a+(1<<t)]=o^e;}}}
      if(proof)node[hid&((2<<t)-1)^1<<t]=LD(proof+oSeeds+16*(at+t));}
    FOR(c,cols+1)key(rk[c],1,i,c);memset(acc,0,(cols+1)*sizeof*acc);      // key 0 pads, key 1 commits, the others give the tape
    for(int j=0;j<1<<n;j+=64){K in[64] AL,pad[64] AL,sums[8],x[8],*com=(K*)(buf+have);u8*more=buf+have+1024;
      UFOR(a,64)in[a]=node[j+a]^INT(j)^INT(a);
      FOR(g,8)sums[g]=fold(acc[1],node+j+8*g);fold_up(acc[1],sums,j);
#define BLOCKS(c,...) {K lo[3]={acc[c][0],acc[c][1],acc[c][2]};_Pragma("GCC unroll 1")FOR(g,8){UFOR(a,8)x[a]=in[8*g+a];aes8(rk[c],10,x);__VA_ARGS__;}UFOR(a,3)acc[c][a]=lo[a];}
      BLOCKS(0,UFOR(a,8)pad[8*g+a]=x[a];sums[g]=fold(lo,x))fold_up(acc[0],sums,j);
      BLOCKS(1,UFOR(a,8)com[8*g+a]=x[a]^pad[8*g+a])
      BLOCKS(2,UFOR(a,8)pad[8*g+a]^=x[a];sums[g]=fold(lo,x))fold_up(acc[2],sums,j);
      for(int c=3;c<=cols;c++){BLOCKS(c,sums[g]=fold(lo,x))fold_up(acc[c],sums,j);}
      FOR(e,extra){UFOR(a,64)more[64*e+a]=((u8*)(pad+a))[e];}
      if((hid&~63)==j){const u8*p=proof+oComs+i*G.com;com[hid&63]=LD(p);FOR(e,extra)more[64*e+(hid&63)]=p[16+e];}
      for(have+=64*G.com;have>=1344;){FOR(a,21)s[a]^=((u64x8*)buf)[a];keccak8(s);memmove(buf,buf+1344,have-=1344);}}    // eight SHAKE128 streams
    FOR(c,cols){total[i][c]=acc[c+1][23]^(c?acc[0][23]:INT(0));FOR(t,n)rows[at+t][c]=acc[c+1][t]^(c?acc[0][t]:INT(0));}
    if(proof){FOR(a,FB)((u8*)total[i])[G.com+a]^=proof[YB+i*FB+a];FOR(t,n)if(hid>>t&1)FOR(c,cols)rows[at+t][c]^=total[i][c];}
    at+=n;}
  FOR(a,have/64)s[a]^=((u64x8*)buf)[a];s[have/64]^=31;s[20]^=1ul<<63;keccak8(s);memcpy(digest,s,256);}
#define SHARE(row,m,n) bits((u8*)(row)+G.com+FB,(m)*(n),n)
enum{ZS=(L+511)/512};
// The tags of the witness and the masks. The prover passes u and writes the garbled bits; the verifier passes the challenge and reads them.
NOINL void tags(K*v,u8*garb,const K*u,K offset,K challenge){static Z out[128][ZS];static K small[32][16];K label[312];u32 h[312];int T=(G.b+3)/4;
  memset(out,0,sizeof out);
  FOR(t,T){Z tab[16][ZS];memset(tab,0,sizeof*tab);
    FOR(k,4){Z r[ZS]={0};memcpy(r,rows[4*t+k],16);memcpy((K*)r+1,(u8*)rows[4*t+k]+G.com,FB);FOR(j,1<<k)FOR(z,ZS)tab[j+(1<<k)][z]=tab[j][z]^r[z];}
    FOR(j,16)small[t][j]=*(K*)tab[j];
    FOR(r,G.b){int j=((u8*)(G.liftT+r))[t/2]>>t%2*4&15;FOR(z,ZS)out[r][z]^=tab[j][z];}}
  FOR(c,L/8){Z col[2];FOR(r,128)((u8*)col)[r]=((u8*)out[r])[c];UFOR(k,8){UFOR(z,2)((u64*)(v+8*c+k))[z]=_mm512_test_epi8_mask(col[z],_mm512_set1_epi8(1<<k));}}
  FOR(e,312){K x=INT(0);UFOR(t,16){u8 j=((u8*)(G.g+e))[t];x^=small[2*t][j&15]^small[2*t+1][j>>4];}label[e]=x;}
  K keys[624];aesctr(saltk,14,keys,624,1ul<<63);if(u)memset(garb,0,39*NM);
  for(int e=0;e<312;e+=2){K k[4],x[8];UFOR(a,4){k[a]=keys[2*e+a];x[a]=k[a]^label[e+a/2];x[4+a]=x[a]^offset;}
    UFOR(r,10){UFOR(a,4)k[a]=kmix(k[a])^ksub(k[a],RCON[r]);UFOR(a,8)x[a]=r<9?_mm_aesenc_si128(x[a],k[a%4]):_mm_aesenclast_si128(x[a],k[a%4]);}
    UFOR(a,2){int p=e+a;h[p]=(x[2*a]^x[2*a+1])[0];
      if(u){u64 g=(h[p]^(x[4+2*a]^x[5+2*a])[0])&((1<<NM)-1),o;UFOR(m,NM)g^=parity(G.f[p]&u[m])<<m;memcpy(&o,garb+p*NM/8,8);o^=g<<p*NM%8;memcpy(garb+p*NM/8,&o,8);}
      else h[p]^=bits(garb,p*NM,NM)&-parity(G.g[p]&challenge);}}
  FOR(m,NM){K x=INT(0);int at=0;FOR(e,312)x^=G.W[e]&ALL(h[e]>>m&1);
    FOR(i,G.tau){int n=G.depth[i];u32 r=0;for(int t=n;t--;){r=r<<1^SHARE(rows[at+t],m,n);r^=G.mod[i]&-(r>>n);}FOR(t,n)x^=G.Wt[at+t]&ALL(r>>t&1);at+=n;}
    v[L+m]=x;}}
static void begin(const Stmt*s){if(BOUND)FOR(t,2)matrix(s->pk,t);HASH(salt,32,'S',{&G,96},{s,sizeof*s});aes256_ks(saltk,salt[0],salt[1]);}
static K R[4*LINES+8] AL,chi[CHI+8] AL,za[LINES] AL,zb[LINES] AL,pt[L] AL;
static void lines(K*o,const K*z,int n){FOR(t,4)o[t]=dot(R+t*n,z,L+NQ)^z[L+NQ+t]^dot(R+t*n+L+NM,z+L+NM,n-L-NM);}
static K draw(const K*h,u32 ctr){u128 c;HASH(&c,16,4,{h,32},{&ctr,4});return (K)(c&~(u128)0>>128-G.b);}

NOINL void prove(u8*proof,Stmt*s,const u8*w){K offset=LD(w),h[2],coins[48],alpha[4],beta[4],A[D],rk[15],*u=za+L;u64x8 digest[4];
  begin(s);HASH(h,32,'C',{salt,32},{w,16});stream(coins,48,h);expand(digest,coins,offset,0);memcpy(proof,s->y,YB);
  FOR(i,G.tau)FOR(a,FB)proof[YB+i*FB+a]=((u8*)total[i])[G.com+a]^w[16+a];
  FOR(c,L){setbit(c,BIT(w,c));za[c]=wide[c]&ONE;}
  FOR(m,NM){K x=mul(G.M,coins[20+m]&INT((1ul<<128-G.b)-1));int at=0;
    FOR(i,G.tau){u32 r=SHARE(total[i],m,G.depth[i]);FOR(t,G.depth[i])x^=G.lift[at++]&ALL(r>>t&1);}u[m]=x;}
  tags(zb,proof+oGarb,u,offset,ONE);int n=L+NM+low(1,s,zb,za+L+NM,zb+L+NM,INT(0));
  HASH(h,32,1,{salt,32},{digest,256},{proof,oAlpha});stream(R,4*n,h);lines(alpha,za,n);lines(beta,zb,n);
  HASH(h,32,2,{h,32},{alpha,64},{beta,64});memcpy(proof+oAlpha,alpha,64);
  if(D>2){K val[D];stream(chi,CHI,h);                           // A[j] is the coefficient of t^(j+1), where t = 1/Delta
    FOR(p,D){FOR(c,L)pt[c]=za[c]^mul(zb[c],INT(p+1));val[p]=high(s,pt,chi);}
    FOR(j,D)A[j]=dot(vander[j],val,D);FOR(m,NQ)A[m]^=u[m],A[m+1]^=zb[L+m];
    HASH(h,32,3,{h,32},{A,16*D});memcpy(proof+oPoly,A,16*NQ);}
  double t0=now();u32 ctr=0;K c=INT(0);aes256_ks(rk,h[0],h[1]);
  for(u32 j=0;!(c[0]|c[1]);j+=64){K x[64] AL;aesctr(rk,14,x,64,j);Z m=*(Z*)x;UFOR(a,16)m=_mm512_min_epu64(m,((Z*)x)[a]);
    if(_mm512_mask_cmplt_epu64_mask(0x55,m,_mm512_set1_epi64(threshold)))FOR(a,64)if((u64)x[a][0]<threshold&&!(c[0]|c[1]))c=draw(h,ctr=j+a);}
  grind_ns=now()-t0;trials=ctr+1.;memcpy(proof+oDelta,&c,oCtr-oDelta);memcpy(proof+oCtr,&ctr,4);
  int at=0;FOR(i,G.tau){int hid=bits(proof+oDelta,at,G.depth[i]);K x=offset,e[3];
    FOR(t,G.depth[i]){K left=coins[i];if(t){key(rk,0,i,t);left=aes1(rk,10,x^INT(hid&((1<<t)-1)))^sigma(x);}
      K open=left^x&ALL(~hid>>t&1);x^=open;memcpy(proof+oSeeds+16*at++,&open,16);}
    FOR(k,3){key(rk,1,i,k);e[k]=aes1(rk,10,x^INT(hid));}e[1]^=e[0];e[2]^=e[0];memcpy(proof+oComs+i*G.com,e+1,G.com);}}

NOINL int verify(Stmt s,u8*proof,u8*output){K h[2],beta[4],A[D],rk[15],c=INT(0),delta=INT(0);u64x8 digest[4];u32 ctr;
  memcpy(s.y,proof,YB);memcpy(&c,proof+oDelta,oCtr-oDelta);memcpy(&ctr,proof+oCtr,4);if(!(c[0]|c[1]))return 0;
  begin(&s);points(&s);expand(digest,0,ONE,proof);tags(zb,proof+oGarb,0,ONE,c);FOR(r,G.b)delta^=G.lift[r]&ALL(BIT(&c,r));
  int n=L+NM+low(2,&s,zb,za,zb+L+NM,delta);
  HASH(h,32,1,{salt,32},{digest,256},{proof,oAlpha});stream(R,4*n,h);lines(beta,zb,n);FOR(t,4)beta[t]^=mul(LD(proof+oAlpha+16*t),delta);
  HASH(h,32,2,{h,32},{proof+oAlpha,64},{beta,64});
  if(D>2){K t=inv(delta);stream(chi,CHI,h);FOR(i,L)pt[i]=mul(zb[i],t);memcpy(A,proof+oPoly,16*NQ);
    K r=mul(high(&s,pt,chi),delta);FOR(m,NQ)r=mul(r^A[m],delta)^zb[L+m];A[D-1]=r;HASH(h,32,3,{h,32},{A,16*D});}
  aes256_ks(rk,h[0],h[1]);c^=draw(h,ctr);HASH(output,32,'O',{&s,sizeof s});
  return (u64)aes1(rk,14,INT(ctr))[0]<threshold&&!(c[0]|c[1]);}

static double median(double*t,int n){qsort(t,n,8,dcmp);return t[n/2];}
int main(int argc,char**argv){FILE*f=argc==4?fopen(argv[1],"rb"):0;int reps=f?atoi(argv[2]):0;if(reps<1||reps>4096)return puts("usage: PROGRAM TABLE RUNS FLIPS"),2;
  int flips=atoi(argv[3]);CHECK(fread(&G,sizeof G,1,f)==1&&G.tau<=20&&G.b>64&&G.b<128&&G.com>=16&&G.com<=32);
  int depths=0;FOR(i,G.tau){CHECK(G.depth[i]>=6&&G.depth[i]<=22);depths+=G.depth[i];}CHECK(depths==G.b);
  G.relation=ASCON<<1|D<<3|L<<10;threshold=(1ul<<G.b-64)/D;
  oGarb=YB+G.tau*FB;oAlpha=oGarb+39*NM;oPoly=oAlpha+64;oSeeds=oPoly+16*NQ;oComs=oSeeds+16*G.b;oDelta=oComs+G.tau*G.com;oCtr=oDelta+(G.b+7)/8;size=oCtr+4;
  FOR(p,D){K c[D+1]={ONE},den=INT(p+1);FOR(o,D)if(o!=p){for(int j=D;j>=0;j--)c[j]=mul(c[j],INT(o+1))^(j?c[j-1]:INT(0));den=mul(den,INT(o+1^p+1));}
    den=inv(den);FOR(j,D)vander[j][p]=mul(c[j],den);}
  static u8 proof[16384];u8 w[L/8+128] AL,out[32],got[32];u64 k[3]={0},iv[5]={0x0000080100cc0002};Stmt s={0};
  ascon(w,w+40,k,iv);CHECK(*(u64*)w==0x9b1e5494e934d681);          // Ascon-Hash256's initial state, as SP 800-232 lists it
  static double t[4][4096];double best[4]={1e18,1e18,1e18,1e18},gn=0,gt=0,sum=0;
  FOR(pass,3){FOR(i,reps){fill(k,24);fill(s.pk,16);fill(s.x,32);
      double a=now();keygen(&s,k);double b=now();evaluate(&s,w,out,k);double c=now();prove(proof,&s,w);double d=now();
      CHECK(verify(s,proof,got)&&!memcmp(out,got,32));t[3][i]=now()-d;t[0][i]=b-a;t[1][i]=c-b;t[2][i]=d-b-grind_ns;gn+=grind_ns;gt+=trials;sum+=d-b;}
    FOR(j,4){double m=median(t[j],reps);if(m<best[j])best[j]=m;}}
  int bad=0;if(flips<0)FOR(j,8*size){proof[j/8]^=1<<j%8;bad+=verify(s,proof,got);proof[j/8]^=1<<j%8;}
  if(flips&&ASCON){                    // the honest algorithm on a false value, a wrong key, and a wrong witness bit
    FOR(i,8){evaluate(&s,w,out,k);s.y[rnd()%YB]^=1<<i;prove(proof,&s,w);CHECK(!verify(s,proof,got));
      u64 o[3]={k[0]^1<<i,k[1],k[2]};evaluate(&s,w,out,o);prove(proof,&s,w);CHECK(!verify(s,proof,got));
      if(BOUND){o[0]=k[0];o[2]^=1<<i;evaluate(&s,w,out,o);prove(proof,&s,w);CHECK(!verify(s,proof,got));}
      evaluate(&s,w,out,k);w[rnd()%(L/8)]^=1<<i;prove(proof,&s,w);CHECK(!verify(s,proof,got));}}
  printf("{\"bytes\":%d,\"keygen\":%.4f,\"eval\":%.4f,\"work\":%.4f,\"trial_ns\":%.3f,\"prove\":%.4f,\"raw_mean\":%.4f,\"verify\":%.4f,\"proofs\":%d,\"flips\":%d,\"flips_accepted\":%d}\n",
    size,best[0]/1e6,best[1]/1e6,best[2]/1e6,gn/gt,(best[2]+gn/gt*0x1p64/threshold)/1e6,sum/3e6/reps,best[3]/1e6,3*reps,flips<0?8*size:0,bad);}
