# Random linear codes have optimal list size and alphabet size at once: the Lean proof

Every numbered result of the paper is proved here, with the printed constants, and so are the lower bounds that make the
word "optimal" true. The project uses Lean 4.34.1 and Mathlib. Nothing is assumed beyond Lean's three standard axioms.

## What to read

[Definitions](RandomLinearCodes/Definitions.lean) (four definitions) and [Statements](RandomLinearCodes/Statements.lean).
They depend on Mathlib and on the shared library's rate, list decodability and linear codes (`Shared.Algebra.Codes.Defs`), finite probability (`Shared.Probability.Definitions`) and binary entropy in bits (`Shared.Probability.Entropy.Definitions`).

| Paper | Statement | Proved in |
|:-|:-|:-|
| Theorem 1.1, both assertions | `OneAlphabetForAllLists` | `UpperBounds` |
| Corollary 1.2; its even split, which is the title | `NearCapacity`; `BothAtOnce` | `UpperBounds` |
| Corollary 1.3 | `HighNoise` | `UpperBounds` |
| Theorem 4.1 | `GeneralBound` | `GeneralBound` |
| Average-radius list decoding implies list decoding | `AverageRadiusIsStronger` | `Decodability` |
| A completely random code attains both bounds | `CompletelyRandomCodes` | `CompletelyRandom` |
| The generalized Singleton bound (1.1) | `GeneralizedSingleton` | `LowerBounds/Singleton` |
| The exponential in Theorem 1.1 cannot be removed | `AlphabetMustBeExponential` | `LowerBounds/ExponentialAlphabet` |
| Long codes need lists of size Ω(1/ε) and, unless the lists are exponential, Ω(1/ε) bits | `ListsMustBeLong`, `SymbolsMustBeLong` | `LowerBounds` |
| Proposition 5.1; the three limits of Section 1.3 | `VolumeBound`; `HighNoiseLimits` | `LowerBounds` |
| Between h(R)/ε and (4/η) h(R)/ε bits (end of Section 5) | `BitsNeeded`, `BitsSufficient` | `BitsPerSymbol` |
| Rate 1/2 with 45% errors | `ExampleAchieved`, `ExampleLimits` | `UpperBounds`, `LowerBounds` |

[Sanity](RandomLinearCodes/Sanity.lean) tests the definitions. A random linear code is uniform on the subspaces of dimension
*k*, and its rate in the sense of the lower bounds is *k*/*n*. When the lists have a single word, average-radius list decodability is a bound on the minimum distance. The hypotheses of the lower bounds hold at every rate, and at rate γ/4 under high noise. The code of the numerical example exists over the field of size 2¹³³, but for long codes with lists of 8 or with symbols of 19 bits the event of `ExampleAchieved` has probability 0.

## The proof

| Step | Paper | Lean | File |
|:-|:-|:-|:-|
| A list splits into independent parts | Definition 3.1, Lemma 3.2 | `FlagPartition`, `exists_flagPartition`, `.affineIndependent` | `Potential/FlagPartition` |
| Every coincidence is counted in one split | Definition 3.3, (3.1) | `tree`, `sum_coincidencesBetween`, `sum_dim` | `Potential/Tree` |
| Guessing costs two bits per message | Section 2.4 | `guessing_is_cheap`, `two_bits_per_message` | `Potential/Guessing` |
| The potential is small on average | Definition 3.4, Lemma 3.5 | `potential`, `ex_potential_le`, `ex_potential_le_binomial` | `Potential` |
| Coincidences make the product large | Lemma 3.6 | `le_prod_potential` | `Potential` |
| A union bound for each partition | Lemma 4.2 | `union_bound` | `GeneralBound/UnionBound` |
| No list has too many coincidences | Steps 2 and 3 | `pr_hasBadList_le` | `GeneralBound/BadLists` |
| From a random matrix to a random code | Step 1 | `decodable_of_not_hasBadList`, `randomLinearCode_eq_rowSpace` | `GeneralBound`, `GeneralBound/RandomMatrix` |

## Where the Lean and the paper differ

* A `FlagPartition` remembers the points *p*₀, …, *p*ᵣ that define it, which is how Lemma 4.2 counts them. The choice of
  partitions in Definition 3.3 is a `Splitting`, and the lemmas hold for every one.
* The bound on the guesses is a theorem of its own, as in the overview, and Lemma 3.6 is deduced from it. Steps 2 and 3 of
  Theorem 4.1 are two cases of one computation.
* Three facts that the introduction quotes without proof are proved here. The generalized Singleton bound gets the error term
  (*L* + 1)/*n* once *Rn* ≥ *L*. Alrabiah, Guruswami and Li's lower bound on the alphabet gets an unspecified constant that
  depends on *L* and *R*. A completely random code gets lists of 4/ε messages with symbols of 2/ε bits, except with
  probability *q*⁻ⁿ. Messages may share a codeword; this lowers the rate by at most log(4/ε)/(*n* log *q*) (`codeExists_of_encode`).
* Apart from Proposition 5.1 itself, the lower bounds let the alphabet vary with the length. "Long" means beyond a length that
  is independent of the alphabet and, except in the generalized Singleton bound, unspecified. "Exponential lists" means
  *L* > 2^(*cn*) for some *c* > 0 that depends on *R* and ε. The Ω(1/ε) bits are *R*(1 − *R* − ε)/ε, and the
  example's "almost 20 bits" is 19.85.
* `BothAtOnce` gives a sufficient length, 240/ε², and concludes plain list decodability, to match the lower bounds.
* `BitsSufficient` rounds the dimension *Rn* up, so that it covers irrational rates. The threshold for each fixed ε, before the
  limit is taken, is the lemma `eventually_decodable`, with ηε for ε.

The other results that the paper quotes for comparison are not formalized, and nothing depends on them: the earlier rows of its
table, the one on additive codes in Section 1.1, the work of Rudra and Wootters and of Kumar and Mon in Section 1.3, and those
of Section 6, including the constant that expurgation gives.

## Checking

To check these proofs, run `python3 check.py random-codes-optimal-list-decoding` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
