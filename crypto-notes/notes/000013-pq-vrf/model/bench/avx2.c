// The same hashes built for AVX2 alone (-march=haswell), to compare with published AVX2 cycle counts.
#include "prims.h"
int main(void){u64x4 k[25];u32x8 m[16],cv[8];fill(k,sizeof k);fill(m,sizeof m);fill(cv,sizeof cv);
  BENCH("shake_x4_avx2",4,keccak4_hash64(k,k,17));BENCH("sha256_x8_avx2",8,sha8x(m,cv,m));}
