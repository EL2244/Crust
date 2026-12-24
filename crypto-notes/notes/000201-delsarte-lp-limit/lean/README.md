# The limit of Delsarte's linear program, in Lean

This project proves both theorems of the paper, at every distance and for all binary codes.

```lean
def Limit : Prop :=
  ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), Tendsto (fun N : ℕ => logb 2 (LP N δ) / N) atTop (𝓝 (curve δ))

def Gap : Prop :=
  ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ c > 0, ∀ᶠ N : ℕ in atTop, ∀ code : Finset (Fin N → Bool),
    Code.DistanceAtLeast (code : Set (Fin N → Bool)) (δ * N) → code.card ≤ (2 : ℝ) ^ ((curve δ - c) * N)
```

The project uses Lean 4.34.1 and Mathlib, and assumes nothing beyond Lean's three standard axioms. Of the theorems that the paper's proofs quote, the Plünnecke–Ruzsa inequality is in Mathlib. The Balog–Szemerédi–Gowers theorem and Pinsker's inequality are proved in the shared library, the standard facts about the MacWilliams transform are proved here, and the others are avoided.

## What to read

[Definitions](DelsarteLimit/Definitions.lean) and [Statements](DelsarteLimit/Statements.lean) are about a hundred lines each, and the two theorems need only the first half of either. Besides Mathlib, they use one line of the shared library: `Code.DistanceAtLeast C d` says that any two distinct words of C are at Hamming distance at least d. [Sanity](DelsarteLimit/Sanity.lean) tests the definitions. It shows, for example, that the program's value at length 7 and distance 3 is the size of the Hamming code, and that a bias in remainders modulo p is the same thing as a ripple at some frequency 2πm/p with 0 < m < p. It also shows that the hypotheses can be met and that they matter: there are codes of every size that are at most N times binomial, below the curve there are solutions without ripples, and a code can ripple if it is far from binomial or if p = 2.

| In the paper | Statement | Proved in |
| --- | --- | --- |
| Delsarte's bound (Section 1.1) | `DelsarteBound` | Codes/Bound |
| The shape of the curve (Section 1.2) | `Branches`, `CurveShape` | Curve/Shape |
| Salmon's closed form of the rate (Section 1.2) | `ClosedForm` | Curve/ClosedForm |
| The curve's value 0.3496 at δ = 1/4 | `AtAQuarter` | Curve/Value |
| **Theorems 1.1 and 1.2**, and their consequence | `Limit`, `Gap`, `Overestimate` | Main |
| The short distances can be erased (Proposition 9.1) | `Erasure` | Erasing/LowerBound |
| On the curve, a sequence is at most binomial up to weight N/2, and ripples (Lemma 13.2) | `NoExcess`, `Ripples` | Ripples/OnTheCurve |
| So it is biased modulo every large prime (Section 4) | `CurveIsBiased` | Ripples/Biased |
| A bias spreads to the lowest frequency (Lemma 12.1) | `BiasSpreads` | Bias/Spreads |
| A code is not biased (Theorem 13.1) | `CodesAreUnbiased` | Codes/Unbiased |

To follow the proof, start at [Main](DelsarteLimit/Main.lean), and then read [Sheet/Properties](DelsarteLimit/Sheet/Properties.lean), which lists all that the analysis needs to know about the ring. The folders follow Part II: Curve and Sheet are Sections 7 and 8, Erasing is Section 9, Contours and Excess are Section 10, and Ripples, Bias and Codes are Sections 11, 12 and 13. Proposition 7.1 corresponds to `exists_sheet`, Lemmas 10.2 and 10.3 to `Sheet.flux_le` and `Sheet.le_flux`, and Propositions 10.4 and 11.1 to `Sheet.no_excess` and `Sheet.ceiling_reached`.

## Where the route differs

- The paper maps a slit disc onto its ring. We stay in the slit disc, so we need no Jordan curves and never show that the map is one-to-one. The contours are not drawn: they exist by the minimum principle. The paper's Cases A and B become one case.
- Farkas' lemma and the maximum principle replace Hörmander's theorem.
- An explicit Poisson kernel replaces the theorems of Runge and of Hartogs and Rosenthal.
- The Cauchy–Schwarz inequality replaces the appeal to the first MRRW bound in Lemma 13.2.

Three statements say a little more than Part II does. `Erasure` hits the size exactly and keeps every remaining entry nearly binomial, `CurveIsBiased` gives a ripple at the frequency 2πm/p itself and not merely nearby, and `CodesAreUnbiased` is uniform over the codes. `NoExcess` and `Ripples` cover every feasible sequence, as the introduction says, where Lemma 13.2 speaks of codes.

## What is left out

The intermediate results of Sections 7, 8, 10 and 11 are proved only as far as this route needs them. In particular, Lemmas 7.3, 7.4 and 8.3 do not appear, Lemma 10.2 is only the bound that it gives on the integral of a term, Lemma 10.3 is only a lower bound with a weaker polynomial factor, Proposition 10.4 is only its first sentence, and Proposition 11.1 is proved for the erased sequence and not for its dual. `Ripples` gives the two ends of its arc of weights and frequencies, but not a formula for the points in between. The numerical tables, the values of other authors' bounds and the comparisons of Section 5 are not formalized.

To check these proofs, run `python3 check.py delsarte-lp-limit` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
