// AVX-512 helpers.
#pragma once
#include "bench.h"
INL Z MU(Z a,Z b){Z r;__asm__("vpmuludq %2,%1,%0":"=v"(r):"v"(a),"v"(b));return r;} // asm, since compilers turn chains of these into slow vpmullq
INL Z HI(Z a){return _mm512_shuffle_epi32(a,0xf5);}
INL Z hi32(Z e,Z o){return _mm512_mask_shuffle_epi32(o,0x5555,e,0xf5);}
INL Z mulhi32(Z a,Z b){return hi32(MU(a,b),MU(HI(a),HI(b)));}
INL Z mont32(Z a,Z b,Z q,Z qi){Z e=MU(a,b),o=MU(HI(a),HI(b));return hi32(e-MU(MU(e,qi),q),o-MU(MU(o,qi),q));} // result in (-q,q)
// Transpose 2x2 blocks of the given bit width between two registers.
INL void swp(Z*p,Z*r,int bits){Z a=*p,b=*r;switch(bits){
  case 256:*p=_mm512_shuffle_i64x2(a,b,0x44);*r=_mm512_shuffle_i64x2(a,b,0xee);break;
  case 128:*p=_mm512_permutex2var_epi64(a,_mm512_setr_epi64(0,1,8,9,4,5,12,13),b);*r=_mm512_permutex2var_epi64(a,_mm512_setr_epi64(2,3,10,11,6,7,14,15),b);break;
  case 64:*p=_mm512_unpacklo_epi64(a,b);*r=_mm512_unpackhi_epi64(a,b);break;
  case 32:*p=_mm512_mask_shuffle_epi32(a,0xaaaa,b,0xa0);*r=hi32(a,b);break;
  case 16:*p=_mm512_mask_blend_epi16(0xaaaaaaaa,a,_mm512_slli_epi32(b,16));*r=_mm512_mask_blend_epi16(0xaaaaaaaa,_mm512_srli_epi32(a,16),b);}}
