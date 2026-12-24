# Encryption from lattice decoding with a sublinear gap, in Lean

This project proves the paper's theorems end to end. If bounded-distance decoding with the gap 3*n*<sup>3/4</sup> is hard in the worst case, for all large *n*, then the paper's scheme is secure public-key encryption. As in the paper, solvers and attackers have no advice. The reduction is a Turing machine with fair coins, and such machines also run the scheme to any precision. Their running times are proved. So are the classical results that the paper relies on, in the form in which they are used: Poisson summation on a lattice, LLL reduction, Gaussian sampling, random primes, and the reductions of Lyubashevsky and Micciancio. No published theorem is assumed. The project uses Lean 4.34.1 and Mathlib.

## What to read

[Statements.lean](LatticeGap/Statements.lean) and the four files in [Definitions](LatticeGap/Definitions), under 400 lines in all. Euclidean space, lattices as ℤ-submodules, their duals and real Gaussians are Mathlib's. Finite probability, Turing machines and encryption schemes come from the shared library. [Sanity.lean](LatticeGap/Sanity.lean) shows that the lattice problems have instances, that LLL reduction and the nearest-plane algorithm solve them with the factor 2<sup>*n*</sup>, that a scheme which sends its bit in the clear is not secure, that a distinguisher with unlimited time has advantage at least 1 − 2e<sup>−ℓ/8</sup>, that a lattice meets the hypothesis of the smoothing theorem, and that the parts of the uniform ratio can be far from uniform.

For the proof, begin with [Security.lean](LatticeGap/Security.lean), which puts Theorem 1.1 together from four steps, and then read [the simulators](LatticeGap/Simulation/Simulators.lean) and [the decoder](LatticeGap/Decoder/Decoder.lean).

| Paper | Statement or lemma | Proved in |
|:-|:-|:-|
| The title | `EncryptionFromDecoding` | Existence |
| Construction 8.1, Section 7.3 | `scheme`, `RandomPrimes`, `SchemeIsEfficient` | Sampling, Scheme/Efficient |
| Theorem 1.1, sizes and correctness | `SchemeIsSmall`, `SchemeIsCorrect` | Scheme |
| Theorem 1.1, the reduction | `DistinguisherDecodes` | Security |
| Corollary 11.5 | `SecureUnlessEasy` together with `OtherProblems` | Security, Problems |
| Theorem 10.1 | `Smoothing` | Smoothing/Theorem |
| The uniform ratio of the abstract | `RatioIsUniform` | Simulation/UniformRatio |
| Lemma 7.2, as far as it is used | `theta_eq_dual`, `coset_mass_le`, `le_theta_atWidth`, `theta_atWidth_le`, `tail_mass_le`, `theta_le_of_long`, `theta_le_of_independent` | Gaussian/Mass |
| Lemma 9.2, Proposition 9.4 | `IsNormalized.complete_eq`, `Input.le_pr_decode`, `exists_reduction_decode` | Decoder |
| Lemmas 9.6 and 9.7 | `IsSpread.close_unif`, `IsSpread.pr_related_le` | Simulation |
| Lemmas 10.2 and 10.3 | `spanning_mass_le`, `sum_det_le` | Smoothing |
| Lemmas 11.1 and 11.2 | `hasUniformRatio_coefficientsAndError`, `close_blurredKey_unif` | Simulation |
| Lemmas 11.3 and 11.4 | `keySimulator_simulates`, `cipherSimulator_simulates` | Simulation |

## Where Lean and paper differ

The theorems and the corollary have the paper's constants. Theorem 1.1 is about exact Gaussians, as in the paper (Section 7.3); for the scheme run with fair coins, with ℓ = *n* and to within 2<sup>−*n*</sup>, `EncryptionFromDecoding` states security and a negligible error. The sizes are the O(*n*³) and O(ℓ*n*²) of Theorem 1.1, without the leading constants of Proposition 8.2. The lemmas are proved in the form that the theorems need: Proposition 9.4 is for the scheme's own hybrids and gap, Lemmas 11.3 and 11.4 leave the running time to `exists_reduction_decode`, and Lemmas 10.2 and 10.3 have looser bounds. The remarks of Sections 5 and 6, among them the one on twice as many equations, and the earlier results in Table 1 are not formalized.

The proof takes a few short cuts.

- The key is blurred 2*n* + 1 times instead of O(log *n*), which makes Lemma 11.2 elementary.
- The decoder halves the target in each round and rounds it at the end. It compares each query with the zero query, so it needs no bit θ.
- The sampler for dual vectors is only shown never to exceed the Gaussian density by much, which is all that the analysis uses.
- Completing the square gives a bound on Fourier coefficients for one sample, and the rest of Section 11 is finite. The probability of an abort is bounded by the smoothing theorem's own sum, with no appeal to the covering radius.
- The reduction from GapSVP perturbs by a Gaussian instead of a point of a ball.
- The paper cites LLL reduction with the factor 2<sup>*n*/2</sup>. Lean proves Siegel's variant of it, with the factor (3/2)<sup>*n*/2</sup>, and the reduction uses it only in the sampler for dual vectors.

To check these proofs, run `python3 check.py pke-from-sublinear-gap-bdd` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
