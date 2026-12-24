// Timing harness. Each BENCH prints one JSON line: median, minimum and 90th percentile of 31 samples of about 1.5 ms.
// Timing code only: nothing here is fit for use as cryptography.
#pragma once
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <immintrin.h>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64; typedef unsigned __int128 u128;
typedef __m128i B128; typedef __m512i Z;
typedef u32 u32x16 __attribute__((vector_size(64))); typedef u64 u64x8 __attribute__((vector_size(64)));
typedef u32 u32x8 __attribute__((vector_size(32)));  typedef u64 u64x4 __attribute__((vector_size(32)));
#define NOINL static __attribute__((noinline,unused))
#define INL static inline __attribute__((always_inline,unused))
#define AL __attribute__((aligned(64)))
#define FOR(i,n) for(int i=0;i<(n);i++)
#define UFOR(i,n) _Pragma("GCC unroll 64") for(int i=0;i<(n);i++)
#define KEEP(p) __asm__ volatile(""::"r"(p):"memory")
#define CHECK(c) do{ if(!(c)){fprintf(stderr,"CHECK FAILED %s:%d %s\n",__FILE__,__LINE__,#c);exit(1);} }while(0)
static double now(void){struct timespec t;clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t);return t.tv_sec*1e9+t.tv_nsec;}
static int dcmp(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return (x>y)-(x<y);}
static u64 rs_=1; INL u64 rnd(void){u64 z=(rs_+=0x9e3779b97f4a7c15);z=(z^z>>30)*0xbf58476d1ce4e5b9;z=(z^z>>27)*0x94d049bb133111eb;return z^z>>31;}   // SplitMix64
NOINL void fill(void*p,size_t n){for(size_t i=0;i<n;i++)((u8*)p)[i]=rnd();KEEP(p);}
#define BENCH(id,ops,...) do{ long it_=1; double s_[31]; int k_=-3; \
  while(k_<31){ double t_=now(); for(long i_=0;i_<it_;i_++){__VA_ARGS__; __asm__ volatile("":::"memory");} t_=now()-t_; \
    if(k_==-3&&t_<1e6){it_*=2;continue;} if(k_>=0)s_[k_]=t_/it_/(ops); k_++; } \
  qsort(s_,31,8,dcmp); printf("{\"id\":\"%s\",\"ns\":%.5g,\"min\":%.5g,\"p90\":%.5g}\n",id,s_[15],s_[0],s_[27]); fflush(stdout);}while(0)
static char idb_[96];
#define ID(...) (snprintf(idb_,96,__VA_ARGS__),idb_)
