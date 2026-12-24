import MatchingSDP.Definitions

/-!
# The results

The numbers are those of the paper. A bound `2^Ω(n)` is written out as `2 ^ (c * n)`, with a real exponent, for some
`c > 0` and all large `n`.
-/

namespace MatchingSDP

open Finset Filter
open SimpleGraph (completeGraph)
open scoped Classical Pointwise

/-! ## Perfect matching -/

/-- **Theorem 1.1.** Every semidefinite formulation of the perfect matching polytope of `Kₙ` has size `2^Ω(n)`. -/
def PerfectMatchingBound : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even n →
    NeedsSize (perfectMatchingPolytope (completeGraph (Fin n))) (2 ^ (c * n))

/-- **Theorem 1.1, second part.** The same holds for graphs of degree at most three that are computable in logarithmic
space. -/
def DegreeThreeBound : Prop :=
  ∃ Γ : ∀ n, SimpleGraph (Fin n), ComputableInLogSpace Γ ∧ (∀ n v, (Γ n).degree v ≤ 3) ∧
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even n → NeedsSize (perfectMatchingPolytope (Γ n)) (2 ^ (c * n))

/-- **Theorem 5.3, with the degree three of Proposition 6.2.** The bound survives lowering the 1 in the odd-set
inequalities to `1 - ε`. It holds (a) for the psd rank of their slack matrix, and (b) for every set that lies between
the perfect matchings and the weakened inequalities. -/
def OddSetBound : Prop :=
  ∃ Γ : ∀ n, SimpleGraph (Fin n), ComputableInLogSpace Γ ∧ (∀ n v, (Γ n).degree v ≤ 3) ∧
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even n → ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      PsdRankAtLeast (slackMatrix (Γ n) ε) ((1 - ε) * 2 ^ (c * n)) ∧
      ∀ K : Set (Sym2 (Fin n) → ℝ), (∀ M, (Γ n).IsPerfectMatching M → incidence M ∈ K) →
        (∀ x ∈ K, ∀ U : Finset (Fin n), Odd #U → 1 - ε ≤ ∑ e ∈ cut U, x e) →
        NeedsSize K ((1 - ε) * 2 ^ (c * n) - 1)

/-- The hypotheses of Theorem 5.4: `G` is a `d`-regular multigraph without loops and with edge expansion `h`, and `L`
exceeds a bound that depends on `d` and `h` but not on the number of nodes. -/
structure Admissible {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E) (d : ℕ) (h : ℝ) (L : ℕ) : Prop where
  loopless : G.IsLoopless
  regular : G.IsRegularOfDegree d
  three_le_degree : 3 ≤ d
  three_le_card : 3 ≤ Fintype.card V
  expansion_pos : 0 < h
  expander : G.IsEdgeExpander h
  enough_decoys : (2 : ℝ) ^ (d + 4) * (d + 4) ^ 2 * ((2 : ℝ) ^ (16 * d * (3 * d + 2) / h : ℝ)) ^ 4 ≤ L

/-- **Theorem 5.4.** The explicit bound `(1 - ε) 4^v / n` for the graph `Γ(G, L)`, which has `n = v (d + 2L)`
vertices. -/
def GadgetGraphBound : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (d : ℕ) (h : ℝ) (L : ℕ), Admissible G d h L →
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      PsdRankAtLeast (slackMatrix (gadgetGraph G (d + 2 * L)) ε)
        ((1 - ε) * 4 ^ Fintype.card V / (Fintype.card V * (d + 2 * L)))

/-- **Remark 5.12.** The bound loses only a factor 2 if each entry of the slack matrix is changed by up to
`2^(-v/2-1)`. -/
def PerturbedBound : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (d : ℕ) (h : ℝ) (L : ℕ), Admissible G d h L →
    ∀ S : Matrix _ _ ℝ,
      (∀ U M, |S U M - slackMatrix (gadgetGraph G (d + 2 * L)) 0 U M| ≤ 2 ^ (-(Fintype.card V : ℝ) / 2 - 1)) →
      PsdRankAtLeast S (4 ^ Fintype.card V / (2 * (Fintype.card V * (d + 2 * L))))

/-! ## Other polytopes -/

/-- **Corollary 6.1(b).** The traveling salesman polytope needs size `2^Ω(n)`. -/
def TravelingSalesmanBound : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, NeedsSize (travelingSalesmanPolytope n) (2 ^ (c * n))

/-- **Corollary 6.1(c).** So do the stable set polytopes of some graphs of bounded degree on `n` vertices. -/
def StableSetBound : Prop :=
  ∃ (G : ∀ n, SimpleGraph (Fin n)) (Δ : ℕ), (∀ n v, (G n).degree v ≤ Δ) ∧
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, NeedsSize (stableSetPolytope (G n)) (2 ^ (c * n))

/-- **Corollary 6.1(d).** So does the correlation polytope. -/
def CorrelationBound : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, NeedsSize (correlationPolytope n) (2 ^ (c * n))

/-- **Corollary 6.1(d).** So does the cut polytope. -/
def CutBound : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, NeedsSize (cutPolytope n) (2 ^ (c * n))

/-- **Corollary 6.1(e).** Approximating the matching polytope within a factor `1 + ε` needs size `2^Ω(min(n, 1/ε))`. -/
def ApproximateMatchingBound : Prop :=
  ∃ c > (0 : ℝ), ∃ t₀ : ℝ, ∀ (n : ℕ) (ε : ℝ), 0 < ε → t₀ ≤ min (n : ℝ) (1 / ε) →
    ∀ K, matchingPolytope (completeGraph (Fin n)) ⊆ K → K ⊆ (1 + ε) • matchingPolytope (completeGraph (Fin n)) →
      NeedsSize K (2 ^ (c * min (n : ℝ) (1 / ε)))

/-! ## Tightness -/

/-- A linear formulation is a semidefinite one of the same size. So the lower bounds hold for it too. -/
def LinearIsSemidefinite : Prop :=
  ∀ (ι : Type) (K : Set (ι → ℝ)) (r : ℕ), HasLinearFormulation K r → HasFormulation K r

/-- **The bounds are tight up to the constant in the exponent**, even among linear formulations. For large `n`, each
polytope of Corollary 6.1(a)–(d) has one of size `3^n`. -/
def UpperBounds : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∀ Γ : SimpleGraph (Fin n), HasLinearFormulation (perfectMatchingPolytope Γ) (3 ^ n)) ∧
    HasLinearFormulation (travelingSalesmanPolytope n) (3 ^ n) ∧
    (∀ G : SimpleGraph (Fin n), HasLinearFormulation (stableSetPolytope G) (3 ^ n)) ∧
    HasLinearFormulation (correlationPolytope n) (3 ^ n) ∧
    HasLinearFormulation (cutPolytope n) (3 ^ n)

/-! ## A lifting theorem, and Max-3SAT -/

/-- **Proposition 7.1.** If a pseudo-expectation believes that a nonnegative function is negative, then the pattern
matrix of the function has large psd rank, already for tables of constant size. -/
def PatternMatrixBound : Prop :=
  ∀ (v k : ℕ) (f : (Fin v → Bool) → ℝ), (∀ z, 0 ≤ f z ∧ f z ≤ 1) → Cube.DegreeLE f (2 * k) →
    ∀ pE (η : ℝ), IsPseudoExpectation pE k → 0 < η → pE f = -η →
      ∀ (Λ : ℝ) (L : ℕ), 1 ≤ Λ → 16 * Λ ^ 4 ≤ L → PsdRankAtLeast (patternMatrix f L) (η * Λ ^ (k + 1) / 8 ^ v)

/-- **Corollary 7.2.** A `(1 - ε, 1/2 + ε)`-approximation for Max-3XOR needs size `2^Ω(n)`. Here and below, the
guarantee is asked only on the simple instances, so the bounds hold whether or not a constraint may be repeated. -/
def Max3XorBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ (r : ℕ) (R : Relaxation xor3 n r), R.Achieves (simpleInstances n) (1 - ε) (1 / 2 + ε) → (2 : ℝ) ^ (c * n) ≤ r

/-- **Corollary 7.2.** A `(1 - ε, 7/8 + ε)`-approximation for Max-3SAT needs size `2^Ω(n)`. -/
def Max3SatBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ (r : ℕ) (R : Relaxation or3 n r), R.Achieves (simpleInstances n) (1 - ε) (7 / 8 + ε) → (2 : ℝ) ^ (c * n) ≤ r

/-- **Corollary 7.2, as the introduction puts it.** A relaxation of Max-3SAT needs size `2^Ω(n)` to improve on the ratio
`7/8` by any constant. -/
def Max3SatRatioBound : Prop :=
  ∀ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ (r : ℕ) (R : Relaxation or3 n r), R.HasRatio (simpleInstances n) (7 / 8 + δ) → (2 : ℝ) ^ (c * n) ≤ r

end MatchingSDP
