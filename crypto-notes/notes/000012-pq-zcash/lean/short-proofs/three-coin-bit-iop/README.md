# Lean for the proof with three challenges

`MooreCorradiLemmas.lean` proves algebraic and counting steps of [a zero-knowledge proof for bit circuits with three challenges](../../../notes/short-proofs/three-coin-bit-iop.md). Each step stands on its own. The probabilities, the compilation and the extraction that join them are argued on paper. All names are in the namespace `ThreeCoinBitLemmas`.

| Step | Lean | What is proved |
|-|-|-|
| Lemma 1 | `corradi`, `corradi_one` | Both bounds, the first with the denominator cleared |
| Lemma 2(a) | `strata_count`, from `strata` | The bound, as a count of draws |
| Lemma 2(b) | `moore_det`, `moore` | The matrix of Frobenius powers of a family is invertible, if the family is linearly independent over the prime field |
| Lemma 3, the remainder | `strand`, `strand_mod`, `strand_unit`, `st_eq` | The formula for the constant coefficient modulo $X^e+\tau$, in characteristic 2. Negative exponents are cleared by a power of $X^e$ |
| Lemma 3, the glue | `mu_coeff` | The formula for the coefficient of $\mu_QQ$ at exponent $P-1$, with negative exponents cleared in the same way |
| Theorem 1, round 2 | `conj`, with `bas_ok` and `lhs_form` | Conjugate claims that hold at enough points determine the fold |
| Lemma 4 | `conj_complete` | The true fold meets every conjugate claim |

`basis_exists` gives the family that `moore` and `conj` ask for in the fields of the page's example: 18 elements of $\mathrm{GF}(2^{18})$ inside $\mathrm{GF}(2^{108})$.
