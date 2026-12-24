import ReversibleCircuits.Definitions
import Shared.Cryptography.Definitions.Queries
/-!
# What is proved

The paper's two theorems and five of its remarks are named propositions here, and `ReversibleCircuits.Main` proves them all.
Nothing is assumed.
-/
namespace ReversibleCircuits
open Set Matrix Cryptography

/-- The numbers of wires and strings to which the theorems apply. The printed theorems have `2 ≤ t`, which is needed only to
show that many gates are necessary. -/
structure InRange (n t : ℕ) : Prop where
  wires : 14 ≤ n
  pos : 0 < t
  le_max : t ≤ 2 ^ n - 2

/-- For two or more strings, `Θ(n (n t + s))` independent steps are sufficient and necessary for pointwise `2⁻ˢ`-closeness to
`t`-wise independence. The two constants are absolute. -/
def HasTightGateCount (step : ∀ n, RandomPerm n) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ n t, InRange n t → 2 ≤ t → ∀ s : ℝ, 0 < s → ∀ r : ℕ,
    (C * (n * (n * t + s)) ≤ r → PointwiseClose (circuit (step n) r) t (2 ^ (-s))) ∧
    (PointwiseClose (circuit (step n) r) t (2 ^ (-s)) → c * (n * (n * t + s)) ≤ r)

/-! ## Random gates -/

/-- **Theorem 1.1, the gap.** -/
def AllToAllGap : Prop :=
  ∀ n t, InRange n t → spectralGap (allToAll n) t ∈ Icc (1 / (4 * n + 128) : ℝ) (3 / n)

/-- **Theorem 1.1, the number of gates.** -/
def AllToAllCount : Prop := HasTightGateCount allToAll

/-- The sufficient and the necessary number of these gates with their constants, as displayed in Section 4. The lower bound
comes from following `j` pairs of strings through the circuit. -/
def ExplicitCount : Prop :=
  ∀ n t, InRange n t → ∀ s : ℝ, 0 < s → ∀ r : ℕ,
    let close := PointwiseClose (circuit (allToAll n) r) t (2 ^ (-s))
    let j : ℕ := min t (2 ^ n / 2) / 2
    (Real.log 2 * (4 * n + 128) * (n * t + s) ≤ r → close) ∧
    (close → (n - 3) / 3 * Real.log 2 * max s ((n - 1) * j - 1) ≤ r)

/-! ## Other gates, lines and brickwork -/

/-- **Theorem 3.2 (a)** for width-2 simple permutations. -/
def WidthTwoGap : Prop :=
  ∀ n t, InRange n t → spectralGap (widthTwo n) t ∈ Icc (1 / (4 * n + 128) : ℝ) (1 / n)

/-- **Theorem 3.2 (a)** for gates on adjacent wires. -/
def NearestNeighbourGap : Prop :=
  ∀ n t, InRange n t → spectralGap (nearestNeighbour n) t ∈ Icc (1 / 10 ^ 4 / (n - 2) : ℝ) (1 / (n - 2))

/-- **Theorem 3.2 (a)** for brickwork: three layers shrink every bias by a constant factor. -/
def BrickworkGap : Prop :=
  ∀ n t, InRange n t → biasNorm (brickwork n) t ^ 2 ≤ 1 / (1 + 1 / 10 ^ 4 / 16)

/-- **Theorem 3.2 (b)** for width-2 simple permutations. -/
def WidthTwoCount : Prop := HasTightGateCount widthTwo

/-- **Theorem 3.2 (b)** for gates on adjacent wires. -/
def NearestNeighbourCount : Prop := HasTightGateCount nearestNeighbour

/-- **Theorem 3.2 (b)** for brickwork: depth `O(n t + s)` suffices, and depth `Ω(n t)` is necessary. The depth is `3 r`. -/
def BrickworkDepth : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ n t, InRange n t → 2 ≤ t → ∀ s : ℝ, 0 < s → ∀ r : ℕ,
    (C * (n * t + s) ≤ r → PointwiseClose (circuit (brickwork n) r) t (2 ^ (-s))) ∧
    (PointwiseClose (circuit (brickwork n) r) t (2 ^ (-s)) → c * (n * t) ≤ r)

/-! ## Five remarks -/

/-- From Section 1: pointwise `ε`-closeness limits to `ε` the advantage of any attacker who makes `t` queries, even adaptively
and in both directions. -/
def FoolsAttackers : Prop :=
  ∀ (n t : ℕ) (μ : RandomPerm n) (ε : ℝ), t ≤ 2 ^ n → 0 ≤ ε → PointwiseClose μ t ε →
    QueryIndist t ε (μ.map bothWays) (idealPermutation (Str n))

/-- From Section 1: the theorem goes up to the largest possible `t`. For the two remaining values, there is no gap. -/
def NoGapBeyond : Prop :=
  ∀ n t, 4 ≤ n → t = 2 ^ n - 1 ∨ t = 2 ^ n → spectralGap (allToAll n) t = 0

/-- From Section 1: on all tuples, with or without repeated strings, and for every `t`, the transition operator of a random gate
is within `1 - 1 / (4 n + 128)` of that of a uniform even permutation. -/
def MomentGap : Prop :=
  ∀ n t, 14 ≤ n →
    let even : RandomPerm n := law fun π : alternatingGroup (Str n) => π
    ‖toEuclideanCLM (𝕜 := ℝ) (transition (allToAll n) t - transition even t)‖ ≤ 1 - 1 / (4 * n + 128)

/-- Remark 2.5: the lower bound on the gap survives if all but a fraction `60 / (2 n + 64)` of the gates are
affine. -/
def MostlyAffineGap : Prop :=
  ∀ n t, InRange n t → 1 / (4 * n + 128) ≤ spectralGap (mostlyAffine n (60 / (2 * n + 64))) t

/-- From Section 3, the conjecture of Feng and Ippoliti: for controlled flips on a circle of `n + 3` wires, the largest eigenvalue
on biases is `1 - Θ(1 / n)`. The operator is symmetric but need not be positive semidefinite, so the bound is on its quadratic
form and not on its norm. Both bounds are stated first for tuples, and then for the walk on sets of `t` strings. -/
def NeighbourFlipGap : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n t, InRange (n + 3) t →
    let T := transition (neighbourFlip n) t
    (∀ f, IsBias f → f ⬝ᵥ T *ᵥ f ≤ (1 - c / (n + 3)) * f ⬝ᵥ f) ∧
    (∃ f, IsBias f ∧ f ≠ 0 ∧ T *ᵥ f = (1 - 1 / (2 * (n + 3)) : ℝ) • f) ∧
    let sets : Finset (Finset (Str (n + 3))) := .powersetCard t .univ
    let step (F : Finset (Str (n + 3)) → ℝ) (S : Finset (Str (n + 3))) := (neighbourFlip n).ex fun π => F (S.map π.toEmbedding)
    (∀ F, ∑ S ∈ sets, F S = 0 → ∑ S ∈ sets, F S * step F S ≤ (1 - c / (n + 3)) * ∑ S ∈ sets, F S * F S) ∧
    ∃ F, ∑ S ∈ sets, F S = 0 ∧ (∃ S ∈ sets, F S ≠ 0) ∧ ∀ S, step F S = (1 - 1 / (2 * (n + 3))) * F S

end ReversibleCircuits
