# Low-degree dealers need exponential shares, in Lean

This project proves all three theorems of the paper, with the printed constants. In particular, for each fixed *d* ≥ 1 and
almost every access structure, shares that are polynomials of degree *d* over a finite field have a total length of at least
2^(*n*/(*d*+1) − log *n*) bits. It also proves that the exponent is tight for *d* = 1 and 2, by constructing schemes that
the paper only cites. Nothing is assumed. The project uses Lean 4.34.1 and Mathlib.

To trust it, read [Definitions](LowDegreeSharing/Definitions.lean) and [Statements](LowDegreeSharing/Statements.lean).
Beyond Mathlib, they use only the shared library's finite distributions and statistical distance
(`Shared.Probability.Definitions`) and its name for a function that is given by a polynomial of low degree (`HasDegreeLE`,
in `Shared.Algebra.MvPolynomial.Defs`). To see the idea, start at
[LowerBound/Count](LowDegreeSharing/LowerBound/Count.lean).

| In the paper | Statement | Proved in |
|-|-|-|
| The theorem of the introduction | `ExponentialShares` | LowerBound |
| The exponent is tight for *d* = 1, 2 | `ExponentIsTight` | Tightness |
| A billion bits for 100 parties | `HundredParties` | LowerBound |
| The sum of products (Section 2.1) | `NoExactShortSeed` | Examples |
| Degrees that grow (Section 3) | `SuperpolynomialShares`, `ShortSharesNeedHighDegree`, `QuasipolynomialSharesNeedHighDegree` | LowerBound |
| Long secrets (Section 3) | `CheapSharingNeedsLongSecrets` | LowerBound |
| Theorem 4.4 | `ExplicitLowerBound` | LowerBound |
| Proposition 4.8 | `FewShortSchemes` | LowerBound/Count |
| Theorem 5.2, and its tightness for *d* = 1, 2 | `DisclosureLowerBound`, `DisclosureIsTight` | Disclosure, Tightness/TwoServers |
| Theorem 6.1, and why it is needed | `CoinsLowerBound`, `SignHasNoDegree` | Coins, Examples |

Lemmas 4.5, 4.6, 4.7 and 6.2 are `pr_not_roughCopy`, `DegreeLE.comp_affine`, `card_groupTuples_le` (with
`exists_cyclicProduct`, a form of Mathlib's structure theorem for finite abelian groups) and `ex_copyError_coins`.

Five more statements test the definitions. Ordinary polynomials have low functional degree, also when several fields are
used side by side (`PolynomialsHaveLowDegree`). Polynomial dealers have low degree in the paper's two senses
(`KindsOfDealers`, `PolynomialsInCoins`). Every access structure has a linear scheme (`LinearSchemesExist`), and there are
index functions (`IndexFunctionsExist`). [Sanity](LowDegreeSharing/Sanity.lean) adds cases that meet or fail them. A scheme realizes only one access structure, and Shamir's scheme is linear and short. Every function has a protocol of degree 1 for any number of servers. A recovery that tosses coins counts at twice its error, and quadratic dealers beat linear ones. A dealer of random signs modulo 3 falls under Theorem 6.1, yet has no degree for any choice of the groups.

## Where Lean and the paper differ

- **Tightness.** The published schemes rest on Korshunov's description of almost all monotone functions. Here a short
  entropy argument shows that a typical access structure is decided in o(*n*) layers (`almostAll_close_sizes`), which is
  enough. The size 2^(*n*/(*d*+1) + o(*n*)) is stated as 2^(*n*/(*d*+1) + η*n*) for every η > 0. The statements bound the
  degree of the dealer, as polynomials over the field of two elements, or of the servers, in the sense of Definition 4.2.
  The published schemes and protocols also reconstruct with degree *d*, which is not stated here.
- Lemma 4.7 is proved with 2^(3*B*+*n*) in place of 2^(6*B*+2*n*+2), and Lemma 6.2 with the constant 2 in place of 3.
- The figure for 100 parties allows both errors to be as large as 1/4.
- Parties and servers are numbered from 0, so the server with the database is server 0.

## Not formalized

Remark 6.3, which modifies a protocol of Beimel, Farràs and Lasri, and the other results that the paper quotes as
background, such as the subexponential scheme of unrestricted degree and the scheme for long secrets, together with the
remarks in Sections 1 and 3 that combine them. No theorem here depends on them.

To check these proofs, run `python3 check.py low-degree-dealers-exponential-shares` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
