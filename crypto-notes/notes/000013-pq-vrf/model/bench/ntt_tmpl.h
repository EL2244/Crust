// Negacyclic degree-256 NTT on W-bit words, prime Q < 2^(W-2), lazy Harvey butterflies. The including file sets W and Q.
// The vector transform works on ONE polynomial (in-register shuffles included) and leaves a permuted order.
#define L (512/W)
#define NV (256/L)
typedef T N(V) __attribute__((vector_size(64)));
#define V N(V)
static T N(w)[2][256],N(ws)[2][256],N(qi),N(sc)[2]; static V N(vw)[2][8][NV/2][2];
static T N(pw)(T a,u64 e){T r=1;for(;e;e/=2,a=(u128)a*a%Q)if(e&1)r=(u128)r*a%Q;return r;}
INL T N(sm)(T x,T w,T s){return (T)((u64)x*w-(u64)(T)((TT)x*s>>W)*Q);} INL T N(sr)(T x){T y=x-2*Q;return y<x?y:x;}
INL V N(vm)(V x,V w,V s,V q){return x*w-(V)MULHI((Z)x,(Z)s)*q;} INL V N(vr)(V x){return (V)MIN((Z)x,(Z)(x-(T)(2*Q)));}
#define VQ V q=(V){0}+(T)Q;__asm__("":"+v"(q));
NOINL void N(ntt_s)(T*a){UFOR(l,8){int n=128>>l;FOR(b,1<<l){T w=N(w)[0][(1<<l)+b],s=N(ws)[0][(1<<l)+b],*p=a+2*n*b;FOR(j,n){T x=N(sr)(p[j]),t=N(sm)(p[j+n],w,s);p[j]=x+t;p[j+n]=x-t+2*Q;}}}}
NOINL void N(mul_s)(T*r,T*a,T*b){T qi=N(qi);FOR(i,256){TT p=(TT)N(sr)(a[i])*N(sr)(b[i]);r[i]=(T)(p>>W)-(T)((TT)(T)((u64)p*qi)*Q>>W)+Q;}}
NOINL void N(ntt_v)(T*p){VQ V a[NV];UFOR(i,NV)a[i]=((V*)p)[i];
  UFOR(l,8){int n=128>>l,d=n>=L?n/L:1;UFOR(k,NV/2){int i=k/d*2*d+k%d;if(n<L)swp((Z*)a+i,(Z*)a+i+1,n*W);
    V x=N(vr)(a[i]),t=N(vm)(a[i+d],N(vw)[0][l][n>=L?k/d*d:k][0],N(vw)[0][l][n>=L?k/d*d:k][1],q);a[i]=x+t;a[i+d]=x-t+(T)(2*Q);}}UFOR(i,NV)((V*)p)[i]=N(vr)(a[i]);}
NOINL void N(intt_v)(T*p){VQ V a[NV];UFOR(i,NV)a[i]=((V*)p)[i];
  UFOR(m,8){int l=7-m,n=128>>l,d=n>=L?n/L:1;UFOR(k,NV/2){int i=k/d*2*d+k%d;V x=a[i],y=a[i+d];a[i]=N(vr)(x+y);
    a[i+d]=N(vm)(x-y+(T)(2*Q),N(vw)[1][l][n>=L?k/d*d:k][0],N(vw)[1][l][n>=L?k/d*d:k][1],q);if(n<L)swp((Z*)a+i,(Z*)a+i+1,n*W);}}
  UFOR(i,NV)((V*)p)[i]=N(vm)(a[i],(V){0}+N(sc)[0],(V){0}+N(sc)[1],q);}
NOINL void N(mac_v)(T*r,T*a,T*b){VQ T qi=N(qi);UFOR(i,NV){V x=((V*)a)[i],y=((V*)b)[i];((V*)r)[i]=N(vr)(((V*)r)[i]+
#if W==32
  (V)mont32((Z)x,(Z)y,(Z)q,_mm512_set1_epi32(qi))
#else
  (V)MULHI((Z)x,(Z)y)-(V)MULHI((Z)(x*y*qi),(Z)q)
#endif
  +q);}}
static void N(run)(void){T g=2,z;while(z=N(pw)(g,(Q-1)/512),N(pw)(z,256)!=Q-1)CHECK(++g<200);u64 iv=1;FOR(i,6)iv*=2-Q*iv;N(qi)=iv;
  FOR(i,256){int r=0;FOR(b,8)r|=(i>>b&1)<<(7-b);FOR(d,2){T w=N(w)[d][i]=N(pw)(z,d?512-r:r);N(ws)[d][i]=((u128)w<<W)/Q;}}
  N(sc)[0]=N(pw)(2,W-8);N(sc)[1]=((u128)N(sc)[0]<<W)/Q;static T ix[256] AL,a[256] AL,b[256] AL,c[256] AL,e[256],f[256],h[256];FOR(i,256)ix[i]=i;
  FOR(l,8){int n=128>>l,d=n>=L?n/L:1;FOR(k,NV/2){int i=k/d*2*d+k%d;if(n<L)swp((Z*)ix+i,(Z*)ix+i+1,n*W);
    FOR(j,L){int t=(1<<l)+ix[i*L+j]/(2*n);CHECK(ix[(i+d)*L+j]==ix[i*L+j]+n);FOR(s,2){N(vw)[s][l][k][0][j]=N(w)[s][t];N(vw)[s][l][k][1][j]=N(ws)[s][t];}}}}
  FOR(i,256){f[i]=a[i]=rnd()%Q;h[i]=b[i]=rnd()%Q;}FOR(i,256)FOR(j,256){u64 t=(u128)a[i]*b[j]%Q;e[(i+j)&255]=(e[(i+j)&255]+(i+j<256?t:Q-t))%Q;}
  N(ntt_v)(a);N(ntt_v)(b);N(mac_v)(c,a,b);N(intt_v)(c);FOR(i,256)CHECK(c[i]%Q==e[i]);
  N(ntt_s)(f);N(ntt_s)(h);N(ntt_s)(e);N(mul_s)(f,f,h);FOR(i,256)CHECK(((u128)f[i]<<W)%Q==e[i]%Q);KEEP(a);KEEP(b);KEEP(c);KEEP(f);KEEP(h);
  BENCH(ID("ntt256_%d_scalar",W),1,N(ntt_s)(f));BENCH(ID("pointwise256_%d_scalar",W),1,N(mul_s)(f,f,h));
  BENCH(ID("ntt256_%d",W),2,N(ntt_v)(a);N(ntt_v)(b));BENCH(ID("intt256_%d",W),2,N(intt_v)(a);N(intt_v)(b));BENCH(ID("pointwise256_%d",W),1,N(mac_v)(c,a,b));}
#undef L
#undef NV
#undef V
#undef W
#undef T
#undef TT
#undef Q
#undef N
#undef MULHI
#undef MIN
