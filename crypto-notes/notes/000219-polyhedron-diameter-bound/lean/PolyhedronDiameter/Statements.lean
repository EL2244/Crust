import PolyhedronDiameter.Definitions.Polyhedra
import PolyhedronDiameter.Definitions.LayerSystems
import PolyhedronDiameter.Definitions.Abstractions

/-!
# The statements

The first three need only Mathlib and `Definitions/Polyhedra.lean`. Since Δ takes its values in `ℕ∞`, a real bound on it is
written with a floor. Mathlib's `ediam` is the diameter of a graph, which is infinite if some two vertices are not joined.
-/

namespace PolyhedronDiameter
open Finset Real

/-! ## Polyhedra -/

/-- **The abstract.** Any two vertices of a polyhedron of dimension d ≥ 2 with n facets are joined by a path of
n^O(√log d) edges. -/
def ShortPaths : Prop :=
  ∃ C : ℝ, ∀ (m d n : ℕ) (Q : Set (Fin m → ℝ)), IsPolyhedron Q → dim Q = d → 2 ≤ d → (facets Q).encard = n →
    ∀ u v : vertices Q, ∃ p : (graph Q).Walk u v, p.IsPath ∧ (p.length : ℝ) ≤ (n : ℝ) ^ (C * √(logb 2 d))

/-- **Theorem 1.1, first bound:** Δ(d, n) ≤ (2n)^(C √log 2d). -/
def DiameterBound : Prop :=
  ∃ C : ℝ, ∀ d n : ℕ, 1 ≤ d → d ≤ n → Δ d n ≤ ⌊(2 * n : ℝ) ^ (C * √(logb 2 (2 * d)))⌋₊

/-- **Theorem 1.1, second bound:** Δ(d, n) ≤ n^((10√6 + o(1)) √log d) as d → ∞, uniformly in n ≥ d. -/
def AsymptoticDiameterBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d n : ℕ, d₀ ≤ d → d ≤ n → Δ d n ≤ ⌊(n : ℝ) ^ ((10 * √6 + ε) * √(logb 2 d))⌋₊

/-! ## Layer systems -/

/-- F(d, n) is the length of a layer system, and none is longer. -/
def LargestLength : Prop := ∀ d n, IsGreatest (lengths d n) (F d n)

/-- **Proposition 2.5.** Every convex sequence of rank at most d on n elements, of length t ≥ M(r, d), has a minor of
length at least t / M(r, d) whose support has at most n / 2^r elements. -/
def LongMinor : Prop :=
  ∀ r d n : ℕ, 1 ≤ r → 1 ≤ d → 1 ≤ n →
    ∀ 𝒦 : List (Family (Fin n)), IsConvex 𝒦 → RankAtMost (unionOf 𝒦) d → M r d ≤ 𝒦.length →
      ∃ ℳ, IsMinor ℳ 𝒦 ∧ (𝒦.length / M r d : ℝ) ≤ ℳ.length ∧ #(support (unionOf ℳ)) ≤ (n / 2 ^ r : ℝ)

/-- **Theorem 2.6:** F(d, n) ≤ M(r, d) F(d, ⌊n / 2^r⌋). -/
def Recursion : Prop :=
  ∀ r d n : ℕ, 1 ≤ r → 1 ≤ d → 1 ≤ n → F d n ≤ M r d * F d (n / 2 ^ r)

/-- **Corollary 9.1(a).** -/
def IteratedBound : Prop :=
  ∀ r d n : ℕ, 1 ≤ r → 1 ≤ d → d ≤ n → F d n ≤ M r d ^ (⌊logb 2 n / r⌋₊ + 1)

/-- **Corollary 9.1(b).** -/
def LogarithmicBound : Prop :=
  ∀ r d n : ℕ, 1 ≤ d → d ≤ n → r = ⌈√(logb 2 (2 * d) / 6)⌉₊ →
    logb 2 (F d n) ≤ (logb 2 n + r) * (60 * r + 245 + 30 * logb 2 r)

/-- The first bound of Theorem 1.1 holds for F. -/
def LengthBound : Prop :=
  ∃ C : ℝ, ∀ d n : ℕ, 1 ≤ d → d ≤ n → (F d n : ℝ) ≤ (2 * n : ℝ) ^ (C * √(logb 2 (2 * d)))

/-- So does the second. -/
def AsymptoticLengthBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d n : ℕ, d₀ ≤ d → d ≤ n → (F d n : ℝ) ≤ (n : ℝ) ^ ((10 * √6 + ε) * √(logb 2 d))

/-! ## What F bounds

These hold for all d and n. The paper states them for n ≥ d ≥ 1. -/

/-- **Lemma 9.2:** Δ(d, n) < F(d, n). -/
def PolyhedronBound : Prop := ∀ d n : ℕ, Δ d n < F d n

/-- **Corollary 9.3(a).** A connected layer family of dimension d on n symbols has at most F(d, n) terms. -/
def ConnectedLayerFamilyBound : Prop :=
  ∀ (d n : ℕ) (ℒ : List (Family (Fin n))), IsConnectedLayerFamily d ℒ → ℒ.length ≤ F d n

/-- **Corollary 9.3(b).** A locally connected graph of sets of at most d symbols out of n has diameter less than
F(d, n). -/
def SetGraphBound : Prop :=
  ∀ (d n : ℕ) (X : Set (Finset (Fin n))) (G : SimpleGraph X), (∀ A ∈ X, #A ≤ d) → LocallyConnected G →
    G.ediam < F d n

/-- The dual graph of a normal complex of dimension d - 1 on n vertices has diameter less than F(d, n). -/
def NormalComplexBound : Prop :=
  ∀ (d n : ℕ) (K : Family (Fin n)), IsComplex K → IsPure K d → IsNormal K → (dualGraph K).ediam < F d n

end PolyhedronDiameter
