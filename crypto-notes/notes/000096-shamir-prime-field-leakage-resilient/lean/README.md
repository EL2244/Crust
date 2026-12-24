# Leakage from Shamir's scheme, in Lean

This project proves the conjecture of Benhamouda, Degwekar, Ishai and Rabin, with the paper's other theorems on leakage, the expansion in polynomial relations, and the attacks that show where the theorems stop. It uses Lean 4.34.1 and Mathlib. Nothing is assumed. In particular, the list recovery of Reed–Solomon codes that the paper cites is proved here, and the theorems on sumsets are proved in Mathlib and the shared library. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## What to read

For the main theorem, read the first half of [Definitions/Leakage](ShamirLeakage/Definitions/Leakage.lean) and the first three of the [Statements](ShamirLeakage/Statements.lean). The expansion also needs [Definitions/Relations](ShamirLeakage/Definitions/Relations.lean). The three files have under 400 lines in all. Beyond Mathlib they use only two things, both from the shared library: finite probability (`Law`, `law` and `statDist`, in `Shared.Probability.Definitions`), and the name `LinearCode` for a subspace of the words.

| Paper | Statement | Proved in |
|:-|:-|:-|
| Theorem 1.1: the conjecture | `OneBit`, `Conjecture`, `LogarithmicallyManyBits` | `Leakage/Headline` |
| Theorem 8.2 and Corollary 8.3: with corrupted parties | `LocalLeakage`, `ConstantRatio`, `VanishingRatio` | `Leakage/Local`, `Ratios` |
| Theorem 8.5 and Section 5: adaptive leakage, and repair | `AdaptiveLeakage`, `AdaptiveConstantRatio`, `RepairBandwidth` | `Leakage/Adaptive`, `Repair` |
| Theorem 8.6 and the remark after it: product sets | `ProductSets`, `PolynomialIntersection` | `Leakage/ProductSets`, `Intersection` |
| Proposition 10.2: above one half | `AboveOneHalf` | `AboveOneHalf` |
| Theorem 13.2: the expansion | `Expansion` | `Expansion` |
| Lemma 11.14(b) and Proposition 13.3, as they are used | `FewLargeRelations`, `FewLongRelations` | `Relations/Large`, `Leakage/Estimate` |
| Theorem 13.4: leakage from a coset | `CosetLeakage` | `Leakage/Local` |
| Theorem 10.1 and Proposition 11.2: list recovery | `ReedSolomonListRecovery`, `ListRecovery` | `ListRecovery` |
| Sections 2.1 and 3.1: relations, and the natural attack | `PowerRelations`, `BinaryFieldsFail`, `BaseIsSharp` | `Attacks/` |
| Section 6 and Theorem A.1: the limits | `LogarithmIsSharp`, `LowThresholdsFail`, `OtherCodesFail` | `Attacks/` |

The theorem that proves `OneBit` is `one_bit`, and so on. The files in `Sanity/` test the definitions. They show, for instance, that `shamir` is the usual scheme, that corrupting *t* parties breaks both notions of resilience, that repair schemes exist, that an MDS code gives a threshold scheme and Shamir's is one of these, that relations of too low a degree can miss the whole average, and that the expansion gives Equation (3.2).

## Following the proof

[Main](ShamirLeakage/Main.lean) walks through the argument, naming each step by its Lean name. The core of the paper, the induction on ω, is in [Affine/Spread](ShamirLeakage/Affine/Spread.lean). The folders match the sections of the paper: `Background` is Section 9, `Relations` is 11 and 12, `Leakage` is 13, `Expansion` is 14, `Affine` is 15, `Inverse` is 16 and `ListRecovery` is 17. The comment on a lemma gives its number in the paper, so a search for "Lemma 16.5" leads to it.

## Differences from the paper

- **Weyl's differencing replaces Weil's bound.** It is weaker, but enough, because the theorems assume a huge prime in any case. So `FewLongRelations` has the error 2^(−C/γ) where Proposition 13.3 has 3d/√p. It also has a parameter γ: each relation involves (1 − γ)*k* parties, and the hypothesis has *C*/γ for *C*. `FewLargeRelations` has the hypothesis and the bound with which Lemma 11.14(b) is used.
- **Constants.** Each statement has its own absolute constant `a`, which, like the paper's, is not computed. It absorbs the factor 2 in the hypothesis of Theorem 8.5, and Corollary 8.3 has 2^(a/α) for 1/c(α). Theorem A.1 needs no lower bound on *n*.
- **The lemmas are variants.** Most have other constants or are stated only as they are used. A union bound replaces Lemma 16.1, and Section 17 is done with lattice points in place of volumes and a derivation in place of the recurrence. So Lean confirms the theorems and the route to them, and not each printed estimate along the way. A file's opening comment says where it takes another route.

The formal proofs do not cover the approximate cosine law (2.1), of which `BaseIsSharp` is the exact consequence; the numerical attack on five parties, apart from its identity (3.1); the example of impostors in Section 4; or the earlier work that the paper cites as background, such as the repair scheme of Guruswami and Wootters.

To check these proofs, run `python3 check.py shamir-prime-field-leakage-resilient` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
