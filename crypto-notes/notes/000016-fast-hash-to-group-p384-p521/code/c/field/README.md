# Field routines

Products, squares, sums, reductions and conversions modulo the primes of P-384 and P-521, and runs of squarings. There is no inversion here: the maps invert by the division steps of [symbol.c](../symbol.c).

| File | Content |
|---|---|
| `routines.h` | the formats of elements and the contracts of the routines on one element; those of the runs are in [library.h](../library.h) |
| `portable.c`, `helpers.h` | these routines in C (the P-521 product with 81 multiplications), and the operations on words that they are written in |
| `x86_64.S` | the routines with MULX, ADCX and ADOX; two squarings side by side in AVX2; pairs in AVX-512 IFMA lanes |
| `aarch64.S` | the routines in AArch64 assembly |

The methods are those of note 000002. Its chapter on [scalar code](../../../../000002-fast-p521-p384/writeup/09-field-scalar.md) explains the two folds for P-384 and the product in 54 multiplications for P-521. The chapter on [vector code](../../../../000002-fast-p521-p384/writeup/10-field-vector.md) covers the 48-bit limbs, the windows of limbs and the 29-bit halves; the one on [constant time](../../../../000002-fast-p521-p384/writeup/13-constant-time.md), the rules on loads. [Related work](../../../writeup/related-work.md#implementation) names their sources.

In the routines below, the instruction order and the register choices were found by a [timed search](../../../../000002-fast-p521-p384/writeup/12-search-measure.md) that reorders and renames while keeping every dependency, so these routines do not follow the order of their formulas. Each routine's method is given in the comment above it, and `portable.c` shows the folds and columns in sequence.

| File | Routines in searched order |
|---|---|
| `x86_64.S` | the square for both primes; the product and the loop of squarings for P-521; the AVX2 squarings; the IFMA squarings, in an order for Ice Lake and one for Granite Rapids (`SCHEDULE` in the [Makefile](../Makefile)); the IFMA product for P-384 |
| `aarch64.S` | product, square and the loop of squarings for P-521 |

For the text of `portable.c`, [Lean](../../../lean/README.md#how-the-c-is-read) proves the contracts that the maps need (`Library` in [Program.lean](../../../lean/Spec/Program.lean)), with routines taken as functions on values. For the assembly the contracts are assumed and tested, with [test/field.c](../test/field.c) running each backend on operands at the edges of the contracts and [ct](../ct/) testing it for leaks. The AVX2 squarings read secrets by plain loads.
