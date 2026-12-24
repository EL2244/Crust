# C

The maps of this note and the ones they are compared with. Both curves share one text. A map is a straight-line program of one field operation per statement. The functions `p384_derive` and `p521_derive` in `derive.h` take bytes and return an affine point, by form AC on `ifma` and form C elsewhere. A table exposes every map for tests and measurements.

The language is C99 with GNU extensions, for versions of gcc and clang that have the attribute `zero_call_used_regs`. The targets are x86-64 (the assembly on ELF systems) and AArch64 (Linux and macOS).

| File | Content |
|---|---|
| `derive.h`, `maps.c`, `maps.inc`, `guard.c`, `dit.h` | the interface; the list of maps; processor modes and clearing around a call |
| `derive.c`, `fourth_root.c` | DERIVE and the fourth-root map, in their forms |
| `rfc9380.c`, `others.c` | RFC 9380 from the expanded bytes; the total branch, the two-symbol map, SwiftEC and the sixth-root map |
| `curve.h`, `powers.h`, `powers.inc`, `constants.h` | the curve equation and complete addition; addition chains; constants, written by [constants.py](../reference/constants.py) |
| `field.h`, `words.h` | the field operations, with the bounds on limbs that each takes and gives |
| `symbol.c`, `symbol.h` | the Legendre symbol, alone, in pairs and with an inverse |
| `library.h`, `runs.c` | the binding to the field routines, and runs of squarings |
| [field/](field/) | the field routines in C and assembly |
| [ct/](ct/) | the adapter and input classes for the leak tests of [tools/ct](../../../../tools/ct/README.md) |
| `test/` | tests, a fuzz target, operation counts ([results](../../results/counts.txt)) |

No file but `library.h` and `runs.c` names the routines of [field/](field/). An inversion is a run of the division steps of `symbol.c`.

| Backend | Products | Two powers side by side |
|---|---|---|
| `portable` | C | in turns |
| `adx` | MULX, ADCX, ADOX | in turns (P-384); AVX2 integer products (P-521) |
| `ifma` | as `adx` | AVX-512 IFMA lanes, of 256 bits (P-384) and 512 bits (P-521); single powers run there too, and two symbols run in lanes of 128 bits |
| `a64` | AArch64 assembly | in turns (P-384); one after the other (P-521) |

In turns, the squarings of the two powers alternate, so that the processor overlaps them. All maps and all exponents use the same routines for runs of squarings. For `adx` and `ifma`, the final reductions and the zero test are the portable C.

On Ice Lake the timing of a plain load can depend on the stored word, and on Zen 3 and 4 timing can depend on secrets when a loaded word is used as an address. Hence, for `adx` and `ifma`, the Makefile rewrites the compiler's plain loads as rotations by 0 with a memory operand and routes pops through a vector register. The leak tests are in [ct](ct/); on x86-64 their builds at `-O2` contain no conditional move from memory.

    make BACKEND=adx              # or portable, ifma; a64 on AArch64. build/adx/libderive.a
    make BACKEND=adx test
    test/all.sh test gcc -O2      # every backend that the processor runs, with and without the checks of limb bounds
