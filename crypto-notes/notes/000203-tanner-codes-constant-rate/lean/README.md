# Tanner codes in Lean

This project proves the paper's theorems from end to end: the rate and distance of the twisted codes, the hypergraphs of large girth, and the codes of the appendices. Nothing is assumed. In particular, the consequence of Dickson's theorem that the paper uses is proved here. The project uses Lean 4.34.1 and Mathlib.

## What to read

`Tanner/Definitions.lean` and `Tanner/Statements.lean` say what is proved. They take linear codes, with their rate and distance, and Reed–Solomon codes from `Shared/Algebra/Codes/Defs.lean` in the shared library. The rest is Mathlib's, including the groups SL(n, K), the projective line `OnePoint K`, products of subspaces and the girth of a graph. Nothing else has to be trusted for the results in the table below. `Tanner/Examples.lean` tests the definitions. It shows that the twist leaves the graph unchanged, and derives arbitrarily long codes with q = 64, local rate 3/8, rate at least 1/64 and relative distance at least 15/64, good codes with good products in every characteristic, and hypergraphs with three parts and local rate 1/2. The generators of Dinur, Liu and Zhang satisfy the hypotheses of `RateOnCosetComplex`. The file also contains objects that fail: the code without the twist, which for K = F has only the constants up to local rate 1/2; a regular graph without expansion, distance or girth; a code without short parity checks; and Reed–Solomon codes under products of twists.

| Paper | Statement | Proof |
|:-|:-|:-|
| Theorem 1.1: the code on the projective line | `CodeOnProjectiveLine` | `Line.lean` |
| Its footnote and the abstract: large regular graphs | `CodeOnRegularGraph`, `ArbitrarilyLarge` | `Line.lean` |
| Good low-density codes with good products | `CodewordsMultiply`, `ShortParityChecks`, `ProductsOnProjectiveLine`, `GoodProducts` | `Products.lean` |
| Theorem 3.2: the rate, for any matrices of square zero | `RateBound`, `RateBoundEqualFactors`, `OffsetBounds` | `Rate.lean` |
| Proposition 3.4: codewords on the cover | `CodewordsOnCover` | `Rate.lean` |
| Theorem 4.1 and Corollary 4.2: expansion and distance | `GraphsExpand`, `DistanceBound` | `Distance.lean` |
| Theorem 5.3 and Remark 5.4: large girth | `HereditaryRate`, `LogarithmicGirth`, `RateUpperBound` | `Girth.lean` |
| Section 6: the complexes of Dinur, Liu and Zhang | `RateOnCosetComplex` | `CosetComplex.lean` |
| Theorem A.1: products of Frobenius twists | `ProductsOfTwists` | `Twists.lean` |

The theorem that proves `RateBound` is `rate_bound`, and so on. The longer proofs have their steps in a folder of the same name, and the offsets are bounded in `Rate/Offsets.lean`. By `projectiveLineCode_eq`, the code of Theorem 1.1 is the code of a group action.

## Following the proof

Start with `Series/Taylor.lean`. A *Taylor expansion* puts a power series on each edge, so that a step along a vertex translates the series. `Series.lean` uses the infinite product W to show that every function has one (`IsSquareZero.hasTaylor`). Sections 3 and 4 both rest on this fact. The partial products converge to W by `Series.jet_W`, and Lemma 3.3 is split between `Series.excess_W` and `Series.coeff_translate_W`. The root of an expansion is a codeword on the cover (`Rate/Root.lean`), and Stepanov's method counts expansions (`Distance.lean`).

The lemmas of the appendices are in `Twists/`, with the definitions that they use:

| Paper | Lean |
|:-|:-|
| Lemma B.2 | `mem_group_iff`, `mem_centralTerm_iff`, `card_group`; for the quotients, `occurs_of_traceless`, `hasLeadingPart_zero_iff` and `HasLeadingPart.mul`, `.commutator`, `.traceless` |
| Lemma B.4 | `Saturated.joinedIn_coset`, `Covering.large_of_nearlyFills` |
| Corollary B.5 | `Saturated.large`, `Saturated.connected`, `mixing` |
| Lemmas C.1 and C.2 | `exists_sharesRuns`, `product_localCode_le`, `relDistance_product_localCode`; for fewer than r factors, `SharesRuns.of_le` |
| Lemma C.4 | `exists_independent_translates`, `le_rate_code` |

## Differences from the paper

- Some statements are a little more general. The group need only contain the steps, and Theorem 4.1 holds for every component of the cover of any Ω, and for the graph itself when that is connected and regular. `GoodProducts` holds over every large field of square order.
- The later proofs use Lemma 3.3 through polynomials that agree with W to any given precision (`Series.translate_W`).
- The proof of Theorem 4.1 needs no eigenvector. The next vertex at which to raise the order of vanishing is found by averaging.
- In place of Dickson's list of subgroups, `Line/` shows that the steps generate SL₂(K) whenever q > 3, by counting fixed points and applying Hua's identity.
- The partition in Lemma C.1 comes from the Chinese remainder theorem, so the probability that a random one fails is not formalized.
- Theorem A.1 is stated for all large fields of characteristic two, and includes the short parity checks. In Lemma C.2 the inequality for the degree is weak. In Lemma C.4 the independence of translates comes from a fixed vector, and in Lemma B.4 a covering is given by its total space.

The dimensions in Figure 1 are computed by the accompanying code, and are not proved here.

To check these proofs, run `python3 check.py tanner-codes-constant-rate` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
