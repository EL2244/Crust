# Unconditional public-key encryption in constant depth: the proofs in Lean

These files prove the main theorem, by the paper's tree scheme with other parameters, and the attacks that show where that scheme stops. They also prove the results of Part III: the scheme with one secret column in each block, the assumption and the candidate of Degwekar, Vaikuntanathan and Vasudevan, and the attacks on these two schemes. Nothing is assumed. The correlation bound is imported from the project `mod-three-correlation-bound`, and the approximation of Razborov and Smolensky (Lemma 7.2, `InSizeDepth.razborov_smolensky`) and the switching lemma (Lemma 12.7, `switching_lemma`) from the shared library. The proofs use Lean 4.34.1 and Mathlib.

## What to read

For Parts I and II, read [Definitions](ConstantDepthEncryption/Definitions.lean) and [Statements](ConstantDepthEncryption/Statements.lean). For Part III, add [Definitions/SparseKeys](ConstantDepthEncryption/Definitions/SparseKeys.lean) and [Statements/SparseKeys](ConstantDepthEncryption/Statements/SparseKeys.lean). Each pair has about 140 lines, and rests on Mathlib and on the shared library's circuits, probability laws and encryption schemes. That library's Turing machines enter only through NP and the attacks in polynomial time. [Main](ConstantDepthEncryption/Main.lean) pairs each statement with its proof.

Theorem 1.1 says only that a scheme exists, so one can trust it without reading the scheme. `Attacks` has the same form, and is weaker than Proposition 4.1 in that it does not name the scheme. The theorems that do name it stand beside their proofs. To trust those, follow the definition of `treeScheme` from [TreeScheme](ConstantDepthEncryption/TreeScheme.lean) down through the folders AllPrimes, NoErrors and Scheme; its two rules are in Security.

For the paper's idea, read `false_claim_hides` in [Scheme](ConstantDepthEncryption/Scheme.lean), then [Security](ConstantDepthEncryption/Security.lean), then TreeScheme. For the idea of Part III, read [SparseKeys/PlantedSum](ConstantDepthEncryption/SparseKeys/PlantedSum.lean).

| In the paper | In Lean | Proved in |
|-|-|-|
| Theorem 1.1 | `EncryptionInConstantDepth` | TreeScheme |
| Proposition 4.1 | `Attacks`; `treeScheme_climbed`, `treeScheme_tabulated` | Limits/Attacks |
| Polynomial time breaks the tree scheme | `treeScheme_broken_in_polynomial_time` | Limits/PolynomialTime |
| Two primes would give NP ⊄ AC⁰[6] | `SecurityNeedsLowerBound`; `two_primes_need_lower_bound` | Limits/TwoPrimes |
| Theorem 1.1 covers prime powers (Section 5) | `PrimePowers` | PrimePowers |
| Many bits under one key | `ManyBits`; for any scheme in AC⁰, `Secure.strings` | ManyBits |
| Lemma 5.1 | `ShallowMap.lookup`, `ShallowMap.sum`, `shallow_interval` | Background |
| Lemmas 6.1 and 6.3 | `orSharing_private` and its neighbours; `lossy_keys` | Scheme/Sharing, Scheme |
| Lemma 7.1, Theorem 7.3 (second half), Proposition 7.4 | `affine_leaves`, `correlation_bound`, `basic_scheme_secure` | Security |
| Lemma 8.2 (ii); (iii) and (iv) | `dealer_one`, `dealer_misfires`; `error_free_shallow` | NoErrors |
| Lemma 8.3, with Lemma 8.2 (i) | `error_free_correct`, `error_free_close` | NoErrors |
| Lemma 9.1, for schemes without errors | `combine_correct`, `combine_secure`, `combine_shallow` | AllPrimes/Combiner |
| A larger circuit can try every key (Section 11) | `BlockSchemeBrokenBySearch` | SparseKeys/Search |
| Gaussian elimination breaks both schemes of Part III (Section 11) | `BlockSchemeBrokenInPolynomialTime`, `CandidateBrokenInPolynomialTime` | SparseKeys/Elimination |
| Theorem 12.2 | `BlockSchemeWorks`, `BlockSchemeSecure` | SparseKeys/BlockCircuits, BlockSecurity |
| Theorem 12.4, Lemma 12.5, Corollary 12.8 | `planted_sum_hidden`, `plantedError_negligible`, `depth_reduction` | SparseKeys/PlantedSum |
| Theorems 12.6 and 13.1 | `block_scheme_hides_bit`, `regular_keys_look_uniform` | SparseKeys/BlockSecurity, Assumption |
| Corollary 13.2, Lemma 13.3 | `SparseKeyAssumption`, `sparse_product_looks_uniform` | SparseKeys/Assumption |
| Proposition 13.5 | `CandidateInAC0`, `CandidateCorrect`, `CandidateSecure` | SparseKeys |

[Sanity](ConstantDepthEncryption/Sanity.lean) and [Sanity/SparseKeys](ConstantDepthEncryption/Sanity/SparseKeys.lean) test the definitions. For example, Theorem 1.1 gives back NP ⊄ AC⁰[p], and (A, Ak) is statistically far from the uniform law that it imitates.

## Where Lean and paper differ

**Counting.** Negations and constants are free here, and the users of Theorem 1.1 have n + 1 gates and wires. [Sanity/NotGates](ConstantDepthEncryption/Sanity/NotGates.lean) sets out the conventions that the paper itself uses, and `encryption_as_printed` states the theorem under them, with its (n + 2)³. Proposition 4.1 uses explicit bounds instead of O(·). Because the users' circuits are built as formulas, Lemmas 5.1, 8.2 and 9.1 bound depth and fan-in, and the numbers of gates that the paper gives for them are not checked.

**The tree scheme.** The trees, the two rules, the sharing and the caps on misfires are the paper's. Some details around them are not:
- The parameters are different (AllPrimes/Parameters), which changes the distance in Lemma 8.3. The scheme works for the primes below H, with a field of degree 2H² for each. A sharing hides the bit from as many shares as the polynomials of its level have coefficients.
- The secret key gives each polynomial by its free coordinates (its *mask*), written as an indicator vector.
- A single sampler that works by intervals is used instead of the several samplers of Lemma 8.2. A sharing of 1 that comes out all zeros becomes all ones. The sharings and decryption each need one more layer, and the depth is still 9.
- The combiner makes one more XOR share and sends it in the clear, so Lemma 8.2 (v) is not needed.

**Polynomial time.** The paper prints the climb as a circuit, and remarks that a computer can do it too. The Turing machine for the tree scheme differs from that circuit: it climbs by looking guesses up, where the circuit interpolates. The family is non-uniform, so the machine is also told the shape of the guess trees. The theorem says that its whole input still has at most n bits.

**Part III.** The proof of Theorem 12.4 follows Section 12.4, except that it gives switches to 2t − 1 of the blocks where the paper discards the others. The size s does not count input gates, and the circuits need not be layered. Lean adds the corollary that a circuit cannot guess which of two sums was planted (`planted_xor`). The two circuits that the paper cites for Proposition 13.5 (i) are built here.

## Not formalized

The worked examples of Part I, and its informal remarks that a taller tree would not fit in the key, that Shamir's rule alone would fall to parity gates, and on how long the key must be to resist a given depth.

To check these proofs, run `python3 check.py unconditional-pke-constant-depth` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
