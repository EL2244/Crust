// AES-NI, and Keccak-f[1600] and SHA-256 compression for any lane count (lanes are held transposed).
#pragma once
#include "bench.h"
static const int RCON[10]={1,2,4,8,16,32,64,128,0x1b,0x36};
// Running xor of the four words: (k0, k0^k1, k0^k1^k2, k0^k1^k2^k3).
INL B128 kmix(B128 k){k^=_mm_slli_epi64(k,32);return k^(B128)_mm_shuffle_ps(_mm_setzero_ps(),(__m128)k,0x50);}
INL B128 ksub(B128 k,int rc){return _mm_aesenclast_si128(_mm_shuffle_epi8(k,_mm_set1_epi32(0x0c0f0e0d)),_mm_set1_epi32(rc));}
NOINL void aes128_ks(B128*rk,B128 k){rk[0]=k;UFOR(i,10)rk[i+1]=k=kmix(k)^ksub(k,RCON[i]);}
NOINL void aes256_ks(B128*rk,B128 a,B128 b){rk[0]=a;rk[1]=b;UFOR(i,7){rk[2*i+2]=a=kmix(a)^ksub(b,RCON[i]);
  if(i<6)rk[2*i+3]=b=kmix(b)^_mm_aesenclast_si128(_mm_shuffle_epi32(a,255),_mm_setzero_si128());}}
INL B128 aes1(const B128*rk,int R,B128 x){x^=rk[0];UFOR(r,R-1)x=_mm_aesenc_si128(x,rk[r+1]);return _mm_aesenclast_si128(x,rk[R]);}
INL void aes8(const B128*rk,int R,B128*x){UFOR(j,8)x[j]^=rk[0];UFOR(r,R-1){UFOR(j,8)x[j]=_mm_aesenc_si128(x[j],rk[r+1]);}UFOR(j,8)x[j]=_mm_aesenclast_si128(x[j],rk[R]);}
INL void aesctr(const B128*rk,int R,B128*o,int n,u64 c0){B128 c=_mm_set_epi64x(0,c0),one=_mm_set_epi64x(0,1);
  for(int i=0;i<n;i+=8){B128 x[8];UFOR(j,8){x[j]=c;c+=one;}aes8(rk,R,x);UFOR(j,8)o[i+j]=x[j];}}
// Four fresh AES-128 keys, nb counter blocks under each, with the key schedule computed on the fly.
INL void aes_rekey4(const B128*key,B128*o,int nb){B128 k[4],x[4][4];UFOR(j,4){k[j]=key[j];UFOR(b,nb)x[j][b]=k[j]^_mm_set_epi64x(0,b);}
  UFOR(r,10){UFOR(j,4){k[j]=kmix(k[j])^ksub(k[j],RCON[r]);UFOR(b,nb)x[j][b]=r<9?_mm_aesenc_si128(x[j][b],k[j]):_mm_aesenclast_si128(x[j][b],k[j]);}}
  UFOR(j,4){UFOR(b,nb)o[nb*j+b]=x[j][b];}}
static const u64 KRC[24]={1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a,0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008};
static const int RHO[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
#define ROL(x,n) ((x)<<(n)|(x)>>((64-(n))&63))
#define KROUND(T,A,E,rc) {T c[5],d[5],b[5];UFOR(x,5)c[x]=A[x]^A[x+5]^A[x+10]^A[x+15]^A[x+20];UFOR(x,5)d[x]=c[(x+4)%5]^ROL(c[(x+1)%5],1); \
  UFOR(y,5){UFOR(x,5){int sx=(x+3*y)%5,i=sx+5*x;T t=A[i]^d[sx];b[x]=ROL(t,RHO[i]);}UFOR(x,5)E[x+5*y]=b[x]^(~b[(x+1)%5]&b[(x+2)%5]);}E[0]^=rc;}
#define KECCAK(N,T) NOINL void N(T*s){T a[25],e[25];UFOR(i,25)a[i]=s[i];_Pragma("GCC unroll 1") for(int r=0;r<24;r+=2){KROUND(T,a,e,KRC[r]) KROUND(T,e,a,KRC[r+1])}UFOR(i,25)s[i]=a[i];} \
  NOINL void N##_hash64(T*o,const T*in,int ratew){T s[25];UFOR(i,25)s[i]=i<8?in[i]:(T){0};s[8]^=0x1f;s[ratew-1]^=1ul<<63;N(s);UFOR(i,4)o[i]=s[i];}
static const u32 SK[64]={0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
static const u32 IV[8]={0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
#define RR(x,n) ((x)>>(n)|(x)<<(32-(n)))
#define SHA256C(N,T) NOINL void N(T*o,const T*cv,const T*m){T w[16],s[8];UFOR(i,16)w[i]=m[i];UFOR(i,8)s[i]=cv[i]; \
  UFOR(i,64){if(i>=16){T x=w[(i+1)&15],y=w[(i+14)&15];w[i&15]+=(RR(x,7)^RR(x,18)^x>>3)+w[(i+9)&15]+(RR(y,17)^RR(y,19)^y>>10);} \
   T a=s[-i&7],b=s[(1-i)&7],c=s[(2-i)&7],e=s[(4-i)&7],f=s[(5-i)&7],g=s[(6-i)&7],t=s[(7-i)&7]+SK[i]+w[i&15]+(g^(e&(f^g)))+(RR(e,6)^RR(e,11)^RR(e,25)); \
   s[(3-i)&7]+=t;s[(7-i)&7]=t+(RR(a,2)^RR(a,13)^RR(a,22))+((a&b)|(c&(a|b)));}UFOR(i,8)o[i]=cv[i]+s[i];}
KECCAK(keccak1,u64) KECCAK(keccak4,u64x4) SHA256C(sha1x,u32) SHA256C(sha8x,u32x8)
#ifdef __AVX512F__
KECCAK(keccak8,u64x8) SHA256C(sha16x,u32x16)
#endif
