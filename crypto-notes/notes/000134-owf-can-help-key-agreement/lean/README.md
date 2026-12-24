# One-way functions can help key agreement, in Lean

There is a primitive, the *helper*, that together with any one-way function gives three-message key agreement, but on its own gives no key agreement and no one-way function. All reductions are uniform, and running times are measured on Turing machines. **Nothing is assumed.** The theorems that the paper cites (Håstad–Impagliazzo–Levin–Luby in its uniform
black-box form, Canetti–Halevi–Steiner, Yao, Levin) are proved here in the forms that are needed. The project uses
Lean 4.34.1, Mathlib and our shared library.

## What to read

All files are under `OneWayHelp/`. To trust the theorems, read these four, about 450 lines.

1. `Definitions/Reductions.lean`: oracle machines, primitives, the types of black-box reduction, uselessness.
2. `Definitions/Standard.lean`: one-way functions and key agreement.
3. `Definitions/Helper.lean`: the helper and its game.
4. `Statements.lean`.

Beyond Mathlib, they use the shared library's Turing machines, encodings, oracle algorithms and finite probability laws.
`Remarks/Statements.lean` adds five remarks and the definitions they need. `Sanity.lean` and
`Remarks/Sanity.lean` test the definitions.

| Paper | Statement | Proof ends in |
|-|-|-|
| Theorem 5.1, first sentence | `HelperIsFalsifiablePrimitive` | `Protocol/Falsifiable` |
| Theorem 5.1(a) | `TogetherTheyGiveKeyAgreement` | `Protocol/Together`, `Main` |
| Its hypothesis can be met (not in the paper) | `BothCanBeSecure` | `Separation/BothSecure` |
| Theorem 5.1(b) | `NoFullyBlackBoxReduction` | `Separation/FullyBlackBox` |
| Theorem 5.1(c), Proposition 13.2 | `NoSemiBlackBoxReduction`, `SeparatingOracle` | `Separation/SemiBlackBox` |
| Corollary 7.6 | `OneWayFunctionsAreNotUseless` | `Conjecture`, `Main` |
| Proposition 14.1 | `HelperSufficesInfinitelyOften` | `Often/Theorem`, `Main` |
| Section 5, collision-resistant hashing | `HashFunctionsAreNotUseless` | `Remarks/Hashing` |
| Its hypothesis can be met (not in the paper) | `hash_and_helper_can_be_secure`, stated in place | `Remarks/Sanity` |
| Section 7, time bounds that depend on the oracle, for Theorem 5.1(b) | `SeparationHoldsForAnyTimeBound` | `Remarks/AnyTimeBound` |
| Section 7.1, any output length | `SeparationsHoldForAnyOutputLength` | `Remarks/AnyLength` |
| Remark 7.7 | `ArbitraryPrimitivesHelpVacuously` | `Remarks/Vacuous` |
| Remark 8.3 | `TrapdoorFunctionsGiveHelper` | `Remarks/Trapdoor` |
| Its hypothesis can be met (not in the paper) | `trapdoor_can_be_secure`, stated in place | `Remarks/IdealTrapdoor` |

Each theorem has the same name as its statement, except that its first letter is lower-case.

## Where the idea is

| Step | Paper | Lean |
|-|-|-|
| Encryption does the sorting | Section 8.2 | `Basic.protocol` in `Protocol/Basic` |
| Eve supplies the passwords | Lemma 8.6 | `wins_or_distinguishes` in `Protocol/Eavesdropper` |
| The generator; amplification | Theorems 8.4, 8.5 | `exists_generator` in `Generator/Main`; `exists_good_solver` in `Protocol/Amplification` |
| The random helper | Section 9.1, Lemma 9.2 | `World/Implementation`, `World/Valid` |
| A hat with blanks | Definitions 9.4 to 9.7 | `Inverter/Value`, `Inverter/Definition` |
| The inverter gives nothing away | Lemma 10.2, Proposition 10.1 | `invert_stable` in `Inverter/Stable`, `helper_secure` in `World/Security` |
| It answers honest queries | Lemma 11.3, Proposition 11.1 | `hat_rarely_large` in `Inverter/Honest`, `exists_sampler` in `World/Sampler` |
| One world for both separations | Section 13 | `exists_world` in `Separation/OneWorld` |
| Two inversions break the helper | Sections 3.2 and 14 | `Often/TwoInversions` |

`Machines/` has the rules by which running times with an oracle are proved.

## Where Lean and the paper differ

**Statements.** The paper's λ is κ.

- Definition 7.3 lies between two notions of reduction in Lean. Theorem 5.1(a) is proved for the stricter one, and
  Theorem 5.1(b) rules out the more generous one. A time bound that depends on the oracle is expressed by letting the
  machine depend on it, since a clock can be added once the oracle is fixed. Only part (b) needs a statement for this:
  the machines of part (c) already depend on the oracle, and those of part (a) have one bound.
- Corollary 7.6 holds in the presence of any class that contains the helper, and the agreement probability may be as high
  as 1 − 2^−(ℓ+10), above the paper's 1 − 2^−ℓ.
- `Primitive.Falsifiable` would let a challenger rewind the adversary. The helper's challenger, `Helper.wins`, visibly
  does not, and each of its messages takes polynomial time by itself (`challenger_is_interactive` in `Sanity`).
- The helper's adversary is given a number that rounds up to κ. Parts (a) to (c) of Theorem 5.1 also hold when it is
  given κ alone (`together_with_exactHelper` and `exactHelper_alone` in `Remarks/Rounding`).
- One-way functions preserve lengths, as in Section 7.1. Corollary 7.6(a) also holds for values of ℓᶜ bits
  (`wideFunctions_not_useless` in `Remarks/Sanity`).
- Hash keys have ℓᶜ bits, for any c. A trapdoor function has uniform inputs of ℓ bits and is inverted without error, and
  its trapdoor, description and values have ℓᶜ bits, for any c ≥ 1.

**Proofs.** The helper and the protocol are the paper's, with κ a fixed power of ℓ, rounded up. The two oracles of the
separation, which occur in no statement, are variants. So the lemmas of Sections 9 to 13 are not checked as printed. All
but Lemmas 12.5 to 12.7 have counterparts here, which cite their numbers.

- Exactly one index of each pair is safe, instead of each index with probability one half.
- A query to the inverter is a weighted set of conceivable preimages, instead of a circuit.
- A strategy earns the square root of the number of preimages and pays a fraction of it for each action, instead of
  earning the logarithm and paying a fixed price. Hypercontractivity and Minkowski's inequality then replace the entropy
  argument of Section 12.
- Compactness replaces the Borel–Cantelli lemma, so every probability space is finite. For Theorem 5.1(c), the helper hides the final
  answers of the attacks instead of the inverter itself.
- Amplification needs no estimates: the solver is good with noticeable probability over its own first choices, which is
  less than Theorem 8.5 states and is enough for the reduction. Proposition 14.1 needs no distributional inverters.

**Not formalized.** The paragraph on advice (Section 5.2) has no statement. The statement that a falsifiable primitive stays secure alongside a random function (Remark 7.7) is proved only for the helper, and for one oracle (`BothCanBeSecure`).

To check these proofs, run `python3 check.py owf-can-help-key-agreement` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
