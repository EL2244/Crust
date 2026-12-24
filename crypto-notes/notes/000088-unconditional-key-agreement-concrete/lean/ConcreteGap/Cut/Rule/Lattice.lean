import ConcreteGap.Cut.Rule.Mixtures

/-!
# The law of a message, by sums

Given the values `z` at a vertex and `z₀` at its parent, the law of its message is a double integral over the values at its
children. Here the integrals are replaced by sums over a lattice. The result is again a mixture of Gaussians in `z` and in
`z₀`, so that the same can be done one level higher.
-/

noncomputable section
namespace ConcreteGap.Messages
open MeasureTheory Real
open ENNReal (ofReal)
open scoped ENNReal

/-- A Markov field, the width `h` of a type, the number `N` of positive types that are not pinned, and the factor `keep` that
is lost when an integral is replaced by a sum. -/
structure Lattice extends MarkovField where
  (h keep : ℝ)
  N : ℕ

namespace Lattice
variable (L : Lattice)

/-- The square of `σEdge`. -/
def vEdge : ℝ := 1 - L.ρ 1 ^ 2

/-- The square of `σDiff`. -/
def vDiff : ℝ := (1 + L.b₂) / 2 * L.vEdge

/-- The square of `σMean`. -/
def vMean : ℝ := (1 - 2 * L.b₂) * L.vDiff

/-- The precision of one value of the field, given all the others. -/
def precision : ℝ := 1 / L.vEdge + (L.b₁ ^ 2 + 3 * L.b₂ ^ 2) / L.vMean

/-- The lattice is fine enough for the field. -/
structure Fine : Prop extends L.Valid where
  h_pos : 0 < L.h
  keep_nonneg : 0 ≤ L.keep
  resolves : Resolves L.keep L.h (1 / L.σ ^ 2 + L.precision)⁻¹

/-- The joint density of the values `z₁` and `z₂` at the two children. -/
def density (z z₀ z₁ z₂ : ℝ) : ℝ≥0∞ :=
  ofReal (bell (4 * L.vMean) (z₁ + z₂ - 2 * (L.b₁ * z - L.b₂ * z₀))) * ofReal (bell L.vDiff ((z₁ - z₂) / 2))

/-- The points over which we sum. -/
abbrev points : Weighting ℝ := midpoints L.keep L.h

/-- The law of the type. -/
abbrev types (z : ℝ) : Weighting ℤ := .of fun τ => typeChance L.h L.σ τ z

/-- The messages of the two children, if `E` is the law of one message. -/
def children (E : ℝ → ℝ → Weighting ℤ) (z z₀ : ℝ) : Weighting (ℤ × ℤ) :=
  L.points.bind fun z₁ => L.points.bind fun z₂ => ((E z₁ z).prod (E z₂ z)).scale (L.density z z₀ z₁ z₂)

/-- A lower bound for the law of the last message. Below a pinned vertex there is nothing to sum. -/
def law : List Round → (z z₀ : ℝ) → Weighting ℤ
  | [], _, _ => .point 0
  | U :: Us, z, z₀ => (L.types z).bind fun τ =>
    (if Free L.N τ then L.children (law Us) z z₀ else .point (0, 0)).map fun n => U.message L.N τ (n.1 + n.2)

variable {L}

theorem sum_children (E : ℝ → ℝ → Weighting ℤ) (z z₀ : ℝ) (g : ℤ × ℤ → ℝ≥0∞) :
    (L.children E z z₀).sum g = L.points.sum fun z₁ => L.points.sum fun z₂ =>
      L.density z z₀ z₁ z₂ * (E z₁ z).sum fun n₁ => (E z₂ z).sum fun n₂ => g (n₁, n₂) := rfl

theorem sum_law_cons (U : Round) (Us : List Round) (z z₀ : ℝ) (f : ℤ → ℝ≥0∞) :
    (L.law (U :: Us) z z₀).sum f = ∑' τ, typeChance L.h L.σ τ z *
      if Free L.N τ then (L.children (L.law Us) z z₀).sum fun n => f (U.message L.N τ (n.1 + n.2))
      else f (U.message L.N τ 0) := by
  rw [law, Weighting.sum_bind, Weighting.sum_of]
  refine tsum_congr fun τ => ?_
  split <;> rfl

theorem density_comm (z z₀ z₁ z₂ : ℝ) : L.density z z₀ z₁ z₂ = L.density z z₀ z₂ z₁ := by
  rw [density, density, add_comm z₁, ← bell_neg L.vDiff, ← neg_div, neg_sub]

/-! ## The two signs are treated alike -/

theorem sum_points_neg (f : ℝ → ℝ≥0∞) : (L.points.sum fun z => f (-z)) = L.points.sum f := by
  rw [sum_midpoints, sum_midpoints]
  refine (tsum_reflect (-1) _).symm.trans (tsum_congr fun i => congrArg (ofReal (L.keep * L.h) * f ·) ?_)
  push_cast
  ring

theorem density_neg (z z₀ z₁ z₂ : ℝ) : L.density (-z) (-z₀) (-z₁) (-z₂) = L.density z z₀ z₁ z₂ := by
  rw [density, density, ← bell_neg, ← bell_neg L.vDiff]
  congr 3 <;> ring

theorem law_neg {Us : List Round} (odd : ∀ U ∈ Us, U.IsOdd) (z z₀ : ℝ) (f : ℤ → ℝ≥0∞) :
    (L.law Us (-z) (-z₀)).sum f = (L.law Us z z₀).sum fun n => f (-n) := by
  induction Us generalizing z z₀ f with
  | nil => rfl
  | cons U Us ih =>
    obtain ⟨last, earlier⟩ := List.forall_mem_cons.1 odd
    rw [sum_law_cons, sum_law_cons, ← tsum_reflect (-1)]
    refine tsum_congr fun τ => congrArg₂ _ (typeChance_neg ..) (if_congr (by unfold Free; omega) ?_ ?_)
    · rw [sum_children, sum_children, ← sum_points_neg]
      refine Weighting.sum_congr _ fun z₁ => ?_
      rw [← sum_points_neg]
      simp only [density_neg, ih earlier, ← neg_add, last.message]
    · rw [← last.message, neg_zero]

/-! ## The law is a mixture of Gaussians -/

namespace Fine
variable (fine : L.Fine) {a : ℝ}
include fine

theorem vEdge_pos : 0 < L.vEdge := by
  have := fine.b₁_pos
  have := fine.b₂_pos
  have : L.b₁ / (1 + L.b₂) < 1 := (div_lt_one (by positivity)).2 fine.b₁_lt
  exact sub_pos.2 (pow_lt_one₀ (a := L.b₁ / (1 + L.b₂)) (by positivity) this two_ne_zero)

theorem vDiff_pos : 0 < L.vDiff := mul_pos (by linarith [fine.b₂_pos]) fine.vEdge_pos

theorem vMean_pos : 0 < L.vMean := mul_pos (by linarith [fine.b₂_lt]) fine.vDiff_pos

theorem density_in_parent (z z₁ z₂ : ℝ) : Mixture (L.b₂ ^ 2 / L.vMean) fun z₀ => L.density z z₀ z₁ z₂ := by
  have := fine.vMean_pos
  exact ((Mixture.ofBell (by positivity) (2 * L.b₂) fun _ => by ring).mul_const _).mono (le_of_eq (by field_simp; ring))

theorem density_in_vertex (z₀ z₁ z₂ : ℝ) : Mixture (L.b₁ ^ 2 / L.vMean) fun z => L.density z z₀ z₁ z₂ := by
  have := fine.vMean_pos
  exact ((Mixture.ofBell (by positivity) (-2 * L.b₁) fun _ => by ring).mul_const _).mono (le_of_eq (by field_simp; ring))

theorem density_in_child (z z₀ z₂ : ℝ) : Mixture (1 / L.vEdge + L.b₂ ^ 2 / L.vMean) fun z₁ => L.density z z₀ z₁ z₂ := by
  have mean := fine.vMean_pos
  have diff := fine.vDiff_pos
  have edge := fine.vEdge_pos
  refine ((Mixture.ofBell (by positivity) 1 fun _ => by ring).mul (.ofBell diff (1 / 2) fun _ => by ring)).mono ?_
  have diff_inv : 1 / L.vDiff = (1 - 2 * L.b₂) / L.vMean := by rw [div_eq_div_iff diff.ne' mean.ne', vMean]; ring
  have edge_inv : 1 / L.vEdge = (1 - 2 * L.b₂) * (1 + L.b₂) / 2 / L.vMean := by
    rw [div_eq_div_iff edge.ne' mean.ne', vMean, vDiff]; ring
  exact le_of_eq (by linear_combination diff_inv / 4 - edge_inv)

theorem children_in_parent (E : ℝ → ℝ → Weighting ℤ) (z : ℝ) {g : ℤ × ℤ → ℝ → ℝ≥0∞} (hg : ∀ n, Mixture a (g n)) :
    Mixture (L.b₂ ^ 2 / L.vMean + a) fun z₀ => (L.children E z z₀).sum fun n => g n z₀ :=
  .sum L.points fun z₁ => .sum L.points fun z₂ => (fine.density_in_parent z z₁ z₂).mul (.sum ((E z₁ z).prod (E z₂ z)) hg)

theorem law_in_parent (Us : List Round) (z : ℝ) {f : ℤ → ℝ → ℝ≥0∞} (hf : ∀ n, Mixture a (f n)) :
    Mixture (L.b₂ ^ 2 / L.vMean + a) fun z₀ => (L.law Us z z₀).sum fun n => f n z₀ := by
  have := fine.vMean_pos
  have alone (n : ℤ) := (hf n).mono (b := L.b₂ ^ 2 / L.vMean + a) (le_add_of_nonneg_left (by positivity))
  cases Us with
  | nil => exact alone 0
  | cons U Us =>
    simp only [sum_law_cons]
    refine .sum (L.types z) fun τ => ?_
    split
    · exact fine.children_in_parent _ z fun n => hf _
    · exact alone _

theorem children_in_vertex (Us : List Round) (z₀ : ℝ) (g : ℤ × ℤ → ℝ≥0∞) :
    Mixture ((L.b₁ ^ 2 + 2 * L.b₂ ^ 2) / L.vMean) fun z => (L.children (L.law Us) z z₀).sum g := by
  simp only [sum_children]
  refine .sum L.points fun z₁ => .sum L.points fun z₂ => ?_
  exact ((fine.density_in_vertex z₀ z₁ z₂).mul (fine.law_in_parent Us z₁ fun n₁ => fine.law_in_parent Us z₂ fun n₂ =>
    .const le_rfl (g (n₁, n₂)))).mono (le_of_eq (by ring))

theorem law_in_vertex (Us : List Round) (z₀ : ℝ) (f : ℤ → ℝ≥0∞) :
    Smooth L.h L.σ ((L.b₁ ^ 2 + 2 * L.b₂ ^ 2) / L.vMean) fun z => (L.law Us z z₀).sum f := by
  have := fine.vMean_pos
  cases Us with
  | nil =>
    refine (Smooth.types fun _ => .const (by positivity) (f 0)).congr fun z => ?_
    simp [← lintegral_typeOf fine.h_pos fine.σ_pos z fun _ => f 0, law]
  | cons U Us =>
    simp only [sum_law_cons]
    refine .types fun τ => ?_
    split
    · exact fine.children_in_vertex Us z₀ _
    · exact .const (by positivity) _

/-- The value at a vertex occurs in the law of its message and in the densities at its parent. -/
theorem smooth_mul_law {g : ℝ → ℝ≥0∞} (hg : Mixture (1 / L.vEdge + L.b₂ ^ 2 / L.vMean) g) (Us : List Round) (z₀ : ℝ)
    (f : ℤ → ℝ≥0∞) : Smooth L.h L.σ L.precision fun z => g z * (L.law Us z z₀).sum f := by
  rw [show L.precision = 1 / L.vEdge + L.b₂ ^ 2 / L.vMean + (L.b₁ ^ 2 + 2 * L.b₂ ^ 2) / L.vMean by rw [precision]; ring]
  exact (fine.law_in_vertex Us z₀ f).mul hg

theorem sum_le_lintegral {f : ℝ → ℝ≥0∞} (hf : Smooth L.h L.σ L.precision f) : L.points.sum f ≤ ∫⁻ z, f z :=
  hf.sum_le_lintegral fine.h_pos fine.σ_pos fine.resolves

/-- The double sum over the children is at most the double integral. -/
theorem children_le (Us : List Round) (z z₀ : ℝ) (g : ℤ × ℤ → ℝ≥0∞) :
    (L.children (L.law Us) z z₀).sum g ≤ ∫⁻ z₁, ∫⁻ z₂,
      L.density z z₀ z₁ z₂ * (L.law Us z₁ z).sum fun n₁ => (L.law Us z₂ z).sum fun n₂ => g (n₁, n₂) := by
  rw [sum_children]
  refine (fine.sum_le_lintegral (.sum _ fun z₂ => fine.smooth_mul_law (fine.density_in_child z z₀ z₂) Us z _)).trans
    (lintegral_mono fun z₁ => fine.sum_le_lintegral ?_)
  simp only [density_comm z z₀ z₁, (L.law Us z₁ z).sum_comm]
  exact fine.smooth_mul_law (fine.density_in_child z z₀ z₁) Us z _

end Fine
end Lattice
end ConcreteGap.Messages
