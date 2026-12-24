# LPN implies LWE with a small modulus, in Lean

The paper's three theorems are proved end to end, from their hardness assumptions alone. No published theorem is assumed. The project uses Lean 4.34.1, Mathlib and the shared library. Theorem 1.3 imports the last steps of the companion paper from its project, `decoding-to-lwe`, as the paper does.

## What to read
[Definitions.lean](LpnToLwe/Definitions.lean) and [Statements.lean](LpnToLwe/Statements.lean), under 200 lines together. Circuits, Turing machines, LPN, LWE, the discrete Gaussian and one-wayness are those of the shared library. The assumptions, all against circuits, are `LPNHard`, `OneWayFunctionExists Subexponentially`, `SubexponentialLPN`, `LinearSpaceOneWay` and the two weak forms of one-wayness. [Main.lean](LpnToLwe/Main.lean) explains the proof and is the guide to the folders.

| Result | Statement | Proved in |
|:-|:-|:-|
| Theorem 1.1 | `FromLPNAlone` | Main |
| Theorem 1.2 | `WithOneWayFunction` | Main |
| Theorem 1.2 with LPN as the one-way function (Lemma 14.2) | `FromSubexponentialLPN` | Main |
| Theorem 1.3 | `NearlySquareRoot` | NearlySquareRoot |
| Learning with rounding (Proposition 11.3), for the moduli of Theorems 1.1 and 1.2 | `RoundingFromLPNAlone`, `RoundingWithOneWayFunction` | Main |
| Theorems 1.2 and 1.3 from the weak one-wayness of Definition 14.1 | `WithWeakOneWayFunction`, `NearlySquareRootWithWeakOneWayFunction` | Main, NearlySquareRoot |

Each proof has the name of its statement, with a small first letter. [Sanity.lean](LpnToLwe/Sanity.lean) shows that the conclusions are about computation: with enough samples, learning with rounding is statistically far from uniform, and so is LWE when the modulus is at least 24 times the width. It also shows that the definitions can fail. Gaussian elimination breaks LPN at the rate 1/*k*, LWE modulo an even number at the width 1/(2√(ln *n*)), and rounding from such a modulus to itself. A machine that copies its input meets the bounds on time and space in Theorem 1.3 and is not one-way.

## The steps
| Paper | Lean | Folder |
|:-|:-|:-|
| 7.2, lifting LPN digit by digit | `system_digits` | LPN |
| 8.4, the XOR trick as a gate | `exists_productGate` | Circuits |
| 8.5, 8.6, garbling | `garble`, `Garbled.solves`, `Garbled.hides` | Garbling |
| 8.8, 8.9, readers run programs | `exists_monomialReader`, `Reader.run` | Circuits |
| 9.1, 9.2, 9.3, the three uses of LPN | `lpnInstance_secure`, `lpnInstance_error`; `HardLPN.hasPad`; `lock_erases`, `lock_opens` | LPN |
| 10.2, the reduction | `reduction` | Reduction |
| 11.1, 11.2, 11.3, Gaussian errors and rounding | `SmallErrorsAreHard.lweHard`, `.independent`, `.lwrHard` | Errors |
| 12.1, the determinant code | `determinantReader` | Determinant |
| Section 13 | `smallErrors_of_lpn` | FromLPNAlone.lean |
| 14.2, 14.4, the generator | `SubexponentialLPN.oneWayFunctionExists`, `generator_of_goodLength` | OneWay, Generator |
| 15.3, 15.5, 17.1, fewer shares | `Kit.has_of_parties`, `HasInstance.halving`, `Kit.LogarithmicSizes.has` | Shares |
| 15.6, from 128 shares to a uniform matrix | `hasHardSystem` | Reduction |
| 16.1, the code for short seeds | `matchingReader` | Matching |
| Section 17.2 | `smallErrors_of_oneWay` | WithOneWayFunction.lean |
| 18.2 (b), the companion paper's steps | the last two parts of `DecodingToLWE.four_implications` | imported |
| 18.3, 18.5, 18.6, subset sum | `subsetSum_hard`, `hasRelation`, `HasRelation.hasInstance` | SubsetSum, Relation |

## Where the Lean differs from the paper
In Definition 14.1, a program outputs 0 at its unmarked steps, all programs of a distribution have the same space and time, and λ may be replaced by any larger number. The probability of failure need only be 2^(−λ/100), not 2^(−λ/200). This margin leaves an attacker half of its gates for a change of encoding (`goodLength_of_margin`). The other differences are inside the proofs.

- **No reduction from search to decision** (Lemma 7.3). Proposition 10.2 gives a pseudorandom system directly, and Section 11 starts from that, for moduli up to *n*. Where the paper conditions a search problem on an event, we run the distinguisher on two copies (`AffIndist.cond`).
- **The attacker's size is fixed first,** so the constructions are statements about one length, with no diagonal arguments. The circuit size of affine reductions is counted once, in Basic/Indistinguishable, instead of at each step.
- **Polynomial factors are cruder.** For example, 15.6 has *k*¹⁰⁴ for *k*¹⁷, 18.3 has lists of length *n*²⁸ for *n*¹¹, 10.2 has a reader on at least *k*⁶ bits for 2*k*, and the generator of 14.4 takes some polynomial time. Gates have about *Q* checks for each group of shares where the paper has *Q*/2.
- **Some statements have only the generality in which they are used.** These are Definition 15.1, Proposition 18.3 and Lemma 7.2, which is stated for independent copies of one linear system. A shared instance (Definition 8.1) is secure given the sum of the revealed shares. Condition (iii) of 11.1 bounds the generating function of an error, as a noise level does. This requires more than the bound that the paper gives on the tail of the error.
- **Some steps take a shorter route.** Lemma 12.4 is not needed. Subset sum modulo 2 comes straight from LPN, without the decoding problem of 18.1 and 18.2 (a). Both 11.1 and 11.4 use the same finite geometric series, and 16.5 works with a paraboloid rather than a sphere.

To check these proofs, run `python3 check.py lpn-to-lwe` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
