# Tweakable ciphers in half the rounds, in Lean

This project proves Cogliati and Lee's conjecture. Take a substitution–permutation network of *r* rounds on *w* blocks of *N* values
each, with independent δ-super blockwise universal layers. An attacker makes *q* queries to the cipher and *p* to each S-box, adaptively and in
both directions. Let ε = *w*(*p* + *wq*)δ. If (*r* + 1)²*w*ε ≤ 1/4, its multi-user advantage is at most 64 *r q* (4ε)^*r*. Every
theorem and corollary of the paper is proved with its printed constants, and no result from the literature is assumed. The project
uses Lean 4.34.1 and Mathlib.

## What to read

To trust the results, read [Definitions](TweakableRounds/Definitions.lean) and [Statements](TweakableRounds/Statements.lean).
Beyond Mathlib, they use the shared library's definitions of a finite probability distribution (`Law`, which `Law.equivPMF` identifies
with Mathlib's `PMF` of finite support), of an algorithm with an oracle (`QueryAlg`, with `subst`, `QueryIndist`, `idealPermutation` and
`idealCipher`) and of a Boolean circuit (`Bits`, `HasCirc`), and `Str n` for {0,1}ⁿ.

| In the paper | Statement | Proof |
|-|-|-|
| Theorem 1.1 | `Main` | `main` |
| The advantage is O(q^(r+1)/N^r) | `Conjecture` | `conjecture` |
| Four rounds for 2⁷⁹ queries and a 4 kB sector | `FourRounds` | `four_rounds` |
| The paper's own rows of Table 1; a further round never hurts | `Table`, `FurtherRound` | `table`, `further_round` |
| A block cipher as the S-boxes | `SecretSBoxes`, `SecretSBoxesTimed`, `SecretSBoxesManyKeys` | `secret_sboxes`, `secret_sboxes_timed`, `secret_sboxes_many_keys` |
| Theorem 5.4, Corollary 5.5 | `EveryTranscript`, `General` | `every_transcript`, `general` |
| Corollaries 11.1 and 11.3 | `EvenMansour`, `LRW1` | `even_mansour`, `lrw1` |
| Corollary 11.2 | `LRW2`, `LRW2Timed`, `LRW2ManyKeys` | `lrw2`, `lrw2_timed`, `lrw2_many_keys` |

[Examples](TweakableRounds/Examples.lean) tests the definitions. For every width w < N, a cheap layer meets the hypothesis with
δ = (w + 1)/(N − w). Over GF(2ⁿ), with the powers of a primitive element as its constants `z`, this layer is Cogliati and Lee's TBPE.
On strings of *n* bits, O(*wn*²) gates are enough to reach this δ (`exists_cheap_layer`). On two or more blocks, a fixed map with a key
addition does not meet the hypothesis, and in two or more rounds one layer repeated with the same key meets neither (Forward) nor
(Backward). Both a network without keys and any cipher with a short key lose the game to an attacker that reads the complete S-boxes and tries every key (`keySearch_insecure`). Random matrices give cheap hash families for Corollary 11.2, and with a uniform block added they also give them for 11.1. A uniform
permutation meets the hypotheses on the block cipher, and a fixed one does not.
The programs that the reductions run do compute the two ciphers (`networkProgram_computes`, `cascadeProgram_computes`). Time is measured by the shared library's circuits, with queries counted separately ([Time/Circuits](TweakableRounds/Time/Circuits.lean)). It follows that the library's `StrongPRP` gives a wide cipher that is secure in the library's own sense (`oracleIndist_of_strongPRP`).

## The proof

Start with [AddingUp](TweakableRounds/AddingUp.lean), which puts the four steps together.

| Section | Module | Main steps |
|-|-|-|
| 5 | `Model` | lazy sampling `pr_extension_agreeOn`, `freshCount_mul_ex_le`; the H-coefficient technique `secure_of_pointwiseClose`; it is enough that any *r* of the layers are independent, `forward_backward_of_all_but_one` |
| 6 | `Sampling` | Lemma 6.1 `pr_active_le`; 6.2 `known_eq`, `fresh_input`; 6.4 `one_sub_error_le`; Proposition 6.6 `le_success` |
| 7 | `Entries` | Lemma 7.3 `drift`; Proposition 7.2 `mean_fortune_le` |
| 8 | `Patterns` | Lemma 8.4 `chance_le`; Proposition 8.5 `sum_chance_le` |
| 9 | `Extraction` | Proposition 9.1 `CollidingWalk.exists_pattern`, `Bad.exists_pattern` |
| 10 | `AddingUp` | Lemma 10.1 `meanError_le`, `badChance_le` |
| 11 | `OneBlock`, `SecretKeys` | the three corollaries, and the hybrid argument `hybrid` |
| 1, 11 | `Time` | the same argument for circuits, `timed_hybrid`; a circuit samples a permutation lazily, `simulable_unif`; all the S-boxes as oracles, `timed_many_keys` |

The argument follows the paper, with three simplifications that change the form and the constants of its intermediate statements. The weight of the colliding walks
becomes the probability that one exists, divided by a power of 1 − ε. The procedure aborts before each step with probability equal
to that step's error, where the paper aborts when the errors sum to more than 1/4. That improves the constants of
Proposition 7.2 and Lemma 10.1, and leaves room to count the patterns more crudely than Proposition 8.5 and Lemma 10.1 do.

## Where the statements differ from the paper

- In the theorems on networks that count only queries, blocks lie in any finite set. The set of tweaks may be empty and *q* may be 0,
  so δ ≥ 0 is stated.
- The paper names no machine for the time of its reduction to a block cipher, and the two results that use it come in three forms.
  - `SecretSBoxesTimed` and `LRW2Timed` measure time as the size of a non-uniform Boolean circuit, both in the assumption and in the conclusion.
    Keys and coins are wired in, and queries are counted apart from gates. The paper's "time to answer *q* queries" becomes the
    explicit bound `overhead`, which is generous in its constants. It is **quadratic in *q***, because the circuit passes over all
    the sampled entries at each lookup. A circuit may also hold precomputed tables, and with Hellman's tables about 2^(2*k*/3) gates
    find a *k*-bit key ([Bernstein and Lange](https://eprint.iacr.org/2012/318), Section 2.3, a heuristic count). So the assumption
    can hold only while the number *wq* of blocks is below about 2^(*k*/3), and these two statements go beyond the birthday bound
    only for keys of more than 3*n*/2 bits.
  - `SecretSBoxesManyKeys` and `LRW2ManyKeys` measure time in the same way, but assume that the cipher is secure under *r* keys at once,
    against 2*rwq* queries, with an advantage η that stands for the paper's *r*η. The reduction then samples nothing and its time is
    **linear in *q***, so the same count leaves room for *wq* up to about 2^(2*k*/3).
  - `SecretSBoxes` and `LRW2` are tied to no machine. The *r* reductions are written out as programs, and
    the sum of their advantages stands for *r*η. Their number of queries is proved and their time is not. They draw whole random
    permutations, where the paper samples these lazily.
- `Table` says that each printed level is reached. It does not say that such a level is the largest that Theorem 1.1 gives.

## What is left out

- Cogliati and Lee's bounds, which the paper cites for comparison. So their rows of Table 1, the front page's "down from eight" and
  the crossovers at 24 and 14 rounds are not checked.
- The cited generic attack that makes the exponent optimal on one block. The paper's own step, that key additions are universal
  there, is `keyAddition_superUniversal`.

To check these proofs, run `python3 check.py tweakable-spn-half-rounds` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
