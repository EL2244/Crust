// NTTs (checked against schoolbook products).
#include "vec.h"
#define W 32
#define T u32
#define TT u64
#define Q 1073479681u
#define N(x) x##32
#define MULHI mulhi32
#define MIN _mm512_min_epu32
#include "ntt_tmpl.h"

int main(void){run32();}
