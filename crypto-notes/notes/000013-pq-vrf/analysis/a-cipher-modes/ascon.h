// Ascon's rounds on words of any vector type T.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64; typedef u64 V __attribute__((vector_size(64)));
#define FOR(i,n) for(long i=0;i<(n);i++)
#define UFOR(i,n) _Pragma("GCC unroll 16") for(int i=0;i<(n);i++)
#define ROR(x,r) ((x)>>((r)&63)|(x)<<(-(r)&63))
#define RC(r) (u64)(0xf0-15*(r))
static const int ROT[5][2]={{19,28},{61,39},{1,6},{10,17},{7,41}};
#define SBOX(T,x) {T t[5];x[0]^=x[4];x[4]^=x[3];x[2]^=x[1];UFOR(q,5)t[q]=~x[(q+1)%5]&x[(q+2)%5];UFOR(q,5)x[q]^=t[q];x[1]^=x[0];x[0]^=x[4];x[3]^=x[2];x[2]=~x[2];}
#define SBOXI(T,x) {T t[5];x[2]=~x[2];x[3]^=x[2];x[0]^=x[4];x[1]^=x[0];UFOR(q,5)t[q]=~x[(q+1)%5]&(x[(q+2)%5]^~x[(q+3)%5]&x[(q+4)%5]);UFOR(q,5)x[q]^=t[q];x[2]^=x[1];x[4]^=x[3];x[0]^=x[4];}
#define LAM(x,times) UFOR(p,times)UFOR(q,5)x[q]^=ROR(x[q],ROT[q][0]<<p)^ROR(x[q],ROT[q][1]<<p);   // six times is the inverse
#define ROUND(T,x,r) {x[2]^=RC(r);SBOX(T,x)LAM(x,1)}
#define BACK(T,x,r) {SBOXI(T,x)x[2]^=RC(r);LAM(x,6)}        // from one S-box layer's output to the previous one's
static u64 seed_=1; static u64 rnd(void){u64 z=seed_+=0x9e3779b97f4a7c15;z=(z^z>>30)*0xbf58476d1ce4e5b9;z=(z^z>>27)*0x94d049bb133111eb;return z^z>>31;}   // SplitMix64
static void selftest(void){u64 x[5]={0x0000080100cc0002};FOR(r,12)ROUND(u64,x,r)if(x[0]!=0x9b1e5494e934d681)abort();   // Ascon-Hash256's initial state, as SP 800-232 lists it
  LAM(x,6)FOR(r,12)BACK(u64,x,11-r)LAM(x,1)if(x[0]!=0x0000080100cc0002||x[4])abort();}
