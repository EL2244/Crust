# Merkle's public key is nearly as short as possible, in Lean

All five numbered results of Section 3 are proved, with the paper's constants, and so are the claims of the abstract and
introduction that rest on them. Nothing is assumed: there is no hypothesis from the literature, no `sorry` and no axiom
beyond Lean's standard three. The project uses Lean 4.34.1 and Mathlib.

## What to read

`MerkleKeySize/Definitions.lean` (a KEM with a random oracle, its queries, its security) and `MerkleKeySize/Statements.lean`,
about 240 lines together. Besides Mathlib, they use two notions of the shared library:

- `Law`, a finite probability distribution, with the uniform one `unif` (`Shared.Probability.Definitions`). Laws are Mathlib's
  `PMF`s of finite support (`Law.equivPMF`), with probabilities that are real numbers.
- `QueryAlg`, a decision tree that queries an oracle, with `randomOracle` (`Shared.Cryptography.Definitions.Queries`).

The statements say that schemes and attackers exist, so their constructions need not be trusted.

| In the paper | Statement | Proof |
|-|-|-|
| Theorem 3.3, the attack | `TheAttack` | `Attack` |
| Its cost, O(W√(ab) + Wb) queries | `CostOfTheAttack` | `Attack` |
| O(W√(bW)) queries are enough | `EveDecrypts` | `Attack` |
| Security W² needs Ω(W) bits | `QuadraticSecurityNeedsLinearKey` | `Attack` |
| Ω(T²/W³) bits against T queries | `SecurityNeedsKeyLength` | `Attack` |
| Corollary 3.4, the public key is long | `PublicKeyIsLong` | `Attack` |
| W = Ω(2^(λ/2)) | `SecurityIsAtMostQuadratic` | `Attack` |
| Proposition 3.5, Merkle's puzzles | `MerklePuzzles` | `Merkle` |
| 2.4·10²⁰ and 1.1·10¹⁶ bytes | `KeySizeAt128Bits` | `Merkle` |
| Theorem 3.6, a short public key | `ShortPublicKey` | `Short` |
| The term W√(ab) cannot be dropped | `FirstTermIsNeeded` | `Short` |
| Theorem 3.7, total length | `TotalLength` | `Total` |
| Ω(T/W) bits in total against T queries, so few puzzles withstand about W | `EveDecryptsIfAliceIsNonAdaptive` | `Total` |
| Merkle's total length is nearly optimal | `MerkleTotalLengthIsNearlyOptimal` | `Total` |

The theorem that proves `TheAttack` is `the_attack`, and so on. `Sanity` shows that coins would not help an attacker, that
a key which looks uniform is hard to find, and that an encryption scheme is a KEM. It also tests the definitions on small schemes that send the key in the clear, always or rarely, that output no key, or in which Alice hashes a hash. The hypotheses of the lower
bounds can be met, by `MerklePuzzles` and its corollary `exists_quadratic_security`.

## Where the ideas are

These steps are checked too, but are stated in terms of the proof's own definitions.

| In the paper | In Lean | File |
|-|-|-|
| States, P_σ and π_σ | `State`, `posterior`, `coins` | `Attack/States` |
| Lemma 4.1, the potential: the start and one step | `ex_start_potential_le`, `noticed_add_ex_next_potential` | `Attack/Potential` |
| Lemma 4.2, the forgery | `forge`, `oracles_bind_imagined`, `ex_lies_le` | `Attack/Steering`, `Attack/Forgery` |
| Rehearsals; Steps 2 and 3 | `rehearsal`, `agreement_le_value` | `Attack/Rehearsal` |
| √(bW) lies; Bob misses them; the total | `few_lies`, `ex_afterRuns_exposure_le`, `attack_on_average` | `Attack/Attacker` |
| Construction 6.1 and (6.1) | `Short.scheme`, `walk_sum` | `Short/Construction`, `Short/Correctness` |
| The sealed box | `pr_guess_mask_le` | `Short/Graph` |
| The five events | `pr_keyPoint_le` | `Short/Table`, `Short/Security` |
| Lemma 6.2, for every D ≥ n³, and q in terms of W√a | `Suits.withstands`, `Suits.withstands_sqrt` | `Short` |
| Lemma 7.1 | `chance_le_of_independent` | `Total/Independence` |
| The attack of Section 7 | `round`, `nonAdaptive_attack` | `Total/Attacker` |

## Where Lean and the paper differ

- The number λ of bits of security may be any real. In the bounds on the public key, the ciphertext may be of any type.
  Theorem 3.6 is stated for every advantage ε > 0, in place of 8ε.
- The bounds W = Ω(2^(λ/2)) and, when b > W, Ω(T²/W³) need an attack with O(W²) queries, for which the paper cites Barak and
  Mahmoody. For two messages it is proved here, with the paper's own attacker (`Attack/LongKeys`).
- The attackers are analyzed step by step, as lower bounds on what the best deterministic attacker achieves (`State.value`).
- If a tag fits more than once, Merkle's parties give up, but the paper has them pick a candidate. In Construction 6.1, Alice takes any solution whose tag fits, and continues even if none does. The bounds are the same.
- Lemma 4.2 is merged with the Cauchy–Schwarz step that follows it, and the merged lemma bounds the lies under arbitrary weights.
- In Lemma 6.2, the stopped game is replaced by a comparison with a uniformly random graph, for which it is enough that the
  opened edges have different heads. Event 3 is bounded by relative entropy and symmetry (`Background/Symmetry`), and
  Event 5 by a union over the last nodes. The lemma is proved for the paper's c and p and all larger ones, and Theorem 3.6
  uses rounder values than the least.
- Lemma 7.1 is stated for a function Y of Bob's ciphertext and key, which is how the proof of Theorem 3.7 uses it.
- The figure 2³⁵⁷ is computed from the parameters of Lemma 6.2 and is not stated in Lean.

To check these proofs, run `python3 check.py merkle-public-key-near-optimal` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
