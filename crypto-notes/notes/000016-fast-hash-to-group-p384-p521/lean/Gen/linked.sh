#!/bin/bash
# linked.sh runs    compiles the flattened text, links it in the place of maps.c and runs the cases of the reference
#                   (one in SHARE of them)
# linked.sh texts   compares the stored texts with those of the four backends
# linked.sh refusals  changes the source to forms that flatten.py does not know, and fails unless it refuses each
set -eo pipefail
cd "$(dirname "$0")/../../code/c"
gen=../../lean/Gen
if [ $1 = texts ]; then  # each line of words.h, with and without its assembly, is one of field/helpers.h
  plain() { sed -E 's/(mov|lea )\{(q?[^|]*)\|[^}]*\}/\1\2/; s/^#define here\(p\) (.*[^ \\]) *\\?$/\1/; s/__extension__ ?//; s/uint64_t/u64/g; s/ //g'; }
  for flags in {-U,-D}__OPTIMIZE__\ {-U,-D}__x86_64__\ {-U,-D}__AVX__\ {-U,-D}__clang__; do
    cat <(cc -E -dM -nostdinc -I$gen/include $flags words.h) <(cc -E -dM -nostdinc $flags - < /dev/null) | sort | uniq -u |
      { ! grep -vxE '#define (WORDS_H ?|INLINE static inline __attribute__\(\(always_inline, unused\)\)|UNROLL _Pragma\("GCC unroll 11"\)|(MOVQ|(here|hold|take)\(p\)) .*)'; }
    printf '#include "words.h"\nhere(p)\n' | cc -E -P -nostdinc -I. -I$gen/include $flags - |
      sed 's/static inline __attribute__((always_inline, unused))/FASTP_INLINE/; s/ here_; })$//; /^typedef uint64_t two /d' | plain |
      { ! grep -vxFf <(plain < field/helpers.h); }
  done
fi
if [ $1 = refusals ]; then
  SOURCE=$(mktemp -d); export SOURCE; trap 'rm -r "$SOURCE"' EXIT
  cp -r *.[ch] *.inc field $SOURCE; python3 $gen/flatten.py 384 portable > /dev/null; python3 $gen/flatten.py 384 portable --runs > /dev/null
  while IFS='@' read -r file change; do
    cp -r *.[ch] *.inc field $SOURCE; sed -i "$change" $SOURCE/$file
    ! cmp -s $file $SOURCE/$file || { echo "no change: $change"; exit 1; }
    ! python3 $gen/flatten.py 384 portable $([ $file != runs.c ] || echo --runs) > /dev/null 2>&1 || { echo "not refused: $change"; exit 1; }
  done <<'END'
field.h@s/typedef uint64_t mask;/typedef uint32_t mask;/
words.h@s/unsigned __int128 u128/__int128 u128/
field.h@s/typedef struct { uint64_t v\[W\]; } fe\[1\];/typedef struct { uint64_t v[W]; } fe[2];/
field.h@s/typedef struct { uint64_t v\[W\]; } fe\[1\];/typedef struct { uint64_t w[W]; } fe[1];/
curve.h@s/{ fe X, Y, Z; } point;/{ fe X, Y, Z; } point[2];/
curve.h@s/{ fe X, Y, Z; } point;/{ fe X; mask Y, Z; } point;/
curve.h@s/fe xx, t;/fe xx, t __attribute__((cleanup(hide)));/
curve.h@s/fe xx, t;/fe xx = {{{1}}}, t;/
curve.h@s/point_add(point \*r,/point_add(point r[2],/
curve.h@s/fe_sqr(xx, x);/fe_sqr(xx, x, x);/
curve.h@s/^#endif/#pragma pack(1)\n#endif/
curve.h@s/^#endif/int f(void) { return 0; }\n#endif/
curve.h@s/^#endif/#include "absent.h"\n#endif/
constants.h@s/static const fe ONE = FE(\(.*\));/static const fe ONE = {FE(\1)[0]};/
constants.h@s/static const fe ONE = FE(\(.*\));/static const fe ONE = {{{\1}, 0}};/
derive.c@s/in + L)/in + sizeof h0)/
derive.c@s/in + L)/in + L ** 1 % 49)/
derive.c@s/mask odd_t = /mask keep = 0; mask odd_t = /
rfc9380.c@s/&q0, &q1)/\&q0, \&q1 + 0)/
rfc9380.c@s/sswu_begin(&s, in);/sswu_begin(\&in, in);/
field.h@s/aligned(64)/aligned(8)/
field.h@s/__attribute__((aligned(64))) fe2/fe2/
curve.h@s/^#endif/typedef struct { fe a, *b; } other;\n#endif/
curve.h@s/^#endif/typedef struct { fe a, b; } other, more;\n#endif/
curve.h@s/^#endif/STEP void other(const fe x[2]) { }\n#endif/
curve.h@s/^#endif/STEP void other(point p) { }\n#endif/
curve.h@s/^#endif/#ifdef __OPTIMIZE__\n#endif\n#endif/
curve.h@s/fe_add(r, t, B);/\n#ifdef __x86_64__\nfe_add(r, t, B);\n#endif/
curve.h@s/^#endif/STEP mask is_square(const fe a) { return 0; }\n#endif/
curve.h@s/^#endif/STEP void fastp384_other(fe r) { }\n#endif/
symbol.h@s/p384_is_square(const uint64_t \*x)/& __asm__("p521_is_square")/
curve.h@s/^#endif/#ifdef _STDINT_H\n#endif\n#endif/
curve.h@s/^#endif/%:ifdef CURVE\n%:endif\n#endif/
curve.h@s/^#endif/??=ifdef CURVE\n#endif/
curve.h@s,^#endif,/**/ #ifdef __OPTIMIZE__\n#endif\n#endif,
curve.h@s/^#endif/#if 0\n#elif __OPTIMIZE__\n#endif\n#endif/
words.h@s/^#ifndef UNROLL/#ifdef __PIC__\n#endif\n&/
field.h@s/return hide(~a);/if (a != 0) { a = 0; } return hide(~a);/
runs.c@s/(n & 1) != 0/(a[0] \& 1) != 0/
runs.c@s/twice = (n - 1) >> 1;/twice = a[0] >> 1;/
runs.c@s/twice = (n - 1) >> 1;/& twice = ld(a, 0);/
runs.c@s/a\[i\] = ld(x, i);/a[x[0]] = ld(x, i);/
runs.c@s/a\[i\] = ld(x, i);/a[i] = x[0] ? 0 : 1;/
END
  exit
fi
for c in 384 521; do
  if [ $1 = texts ]; then
    diff <(python3 $gen/flatten.py $c portable) $gen/p$c.c
    diff <(python3 $gen/flatten.py $c portable --runs) $gen/p${c}Runs.c
    diff <(python3 $gen/flatten.py $c ifma) $gen/p${c}Lanes.c
    # The same text up to the names of the field routines.
    diff <(python3 $gen/flatten.py $c a64 | sed 's/_a64/_portable/g') $gen/p$c.c
    diff <(python3 $gen/flatten.py $c adx | sed 's/_x86/_portable/g') $gen/p$c.c
  else
    for b in portable $(grep -m1 -w avx512ifma /proc/cpuinfo | grep -w avx512_vbmi2 | grep -qw gfni && echo ifma); do
      out=build/flat-$b
      make -s BACKEND=$b OUT=$out $out/libderive.a build/cases/$c.txt
      python3 $gen/flatten.py $c $b --linked | sed 's/\(uint64_t [a-z0-9]*\[\(16\|56\)\]\);/\1 __attribute__((aligned(64)));/g' > $out/flat$c.c
      cc -O1 -w -I. -I$out -DCURVE=$c -DFLAT="\"flat$c.c\"" -c -o $out/flat$c.o $gen/linked.c
      cc $(make -s BACKEND=$b flags) -DCURVE=$c -o $out/run$c test/run.c $out/flat$c.o $out/libderive.a -Wl,--gc-sections
      awk "NR % ${SHARE:-1} == 0" build/cases/$c.txt | $out/run$c | sed "s/^/COUNT P-$c, $b: /"
    done
  fi
done
