import WorstCaseEquivalence.Lattice.Projection
import WorstCaseEquivalence.Sensitivity.Stripes

/-!
# A subspace that the center preserves meets every irreducible piece

Over the reals, a rational component splits into the pieces of Lemma 7.3(c), which are Galois conjugates. A rational
subspace that the center preserves has the same dimension in each of them. So the average over `G × G` of the orthogonal
projection onto it is a multiple of `Π`, which is the form in which we prove this.
-/

noncomputable section
namespace WorstCaseEquivalence
open Equiv Matrix Module

variable {n : ℕ} {G : Subgroup (Perm (Fin n))} {E z : Square ℚ n}

/-- A matrix as a vector that is indexed by positions. -/
def entriesOf : Square ℚ n →ₗ[ℚ] Position n → ℚ := ⟨⟨fun X p => X p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-! ## Orthogonal projections -/

/-- The inner product of two matrices. -/
private def inner : LinearMap.BilinForm ℚ (Square ℚ n) :=
  (LinearMap.mul ℚ _).flip.compr₂ (traceLinearMap (Fin n) ℚ ℚ) ∘ₗ (transposeLinearEquiv (Fin n) (Fin n) ℚ ℚ).toLinearMap

private theorem inner_apply (Y X : Square ℚ n) : inner Y X = (X * Yᵀ).trace := rfl

private theorem inner_comm (X Y : Square ℚ n) : inner X Y = inner Y X := by
  simp only [inner_apply, trace_mul_transpose_eq_sum, mul_comm]

private theorem exists_orthogonal_projection (U : Submodule ℚ (Square ℚ n)) :
    ∃ π : Operator ℚ n, (∀ X, π X ∈ U) ∧ ∀ Y ∈ U, ∀ X, inner Y (π X) = inner Y X := by
  have compl : IsCompl U (inner.orthogonal U) :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun X Y => (inner_comm Y X).trans).2 <|
      Submodule.disjoint_def.2 fun X hX h => eq_zero_of_trace_mul_transpose (h X hX)
  exact ⟨U.projection _ compl, U.projection_apply_mem compl, fun Y hY X =>
    (sub_eq_zero.1 ((map_sub ..).symm.trans (U.sub_projection_mem compl X Y hY))).symm⟩

/-- The orthogonal projection `Y` of a unit vector has entries at most 1. -/
private theorem abs_le_one_of_inner {Y : Square ℚ n} {a b : Fin n} (h : inner Y Y = inner Y (single a b 1)) (i j : Fin n) :
    |Y i j| ≤ 1 := by
  have le (i j) : Y i j * Y i j ≤ Y a b :=
    (entry_mul_self_le_trace Y i j).trans_eq (by simpa [inner_apply, trace_single_mul] using h)
  have := le a b
  have := le i j
  exact abs_le.2 ⟨by nlinarith [sq_nonneg (Y a b - 1)], by nlinarith [sq_nonneg (Y a b - 1)]⟩

private theorem inner_projection (hE : IsComponent G E) {Y : Square ℚ n} (hY : Y ∈ component G E) (X : Square ℚ n) :
    inner Y (componentProjection G E X) = inner Y X := by
  rw [inner_apply, inner_apply, trace_mul_comm, hE.trace_mul_projection (hE.transpose_mem_component hY), trace_mul_comm]

theorem IsComponent.abs_complement_le (hE : IsComponent G E) (p p' : Position n) :
    |(single p.1 p.2 1 - componentProjection G E (single p.1 p.2 1) : Square ℚ n) p'.1 p'.2| ≤ 1 := by
  refine abs_le_one_of_inner (a := p.1) (b := p.2) ?_ _ _
  rw [map_sub (inner _), inner_comm _ (componentProjection G E _), map_sub (inner _),
    inner_projection hE (componentProjection_mem _), sub_self, sub_zero]

/-! ## Averaging an operator over `G × G` -/

variable (G) in
private def twirl (φ : Operator ℚ n) : Operator ℚ n := groupAverage ℚ G fun g => groupAverage ℚ G fun g' =>
  sandwich (permMatrix ℚ g⁻¹) (permMatrix ℚ g') ∘ₗ φ ∘ₗ sandwich (permMatrix ℚ g) (permMatrix ℚ g'⁻¹)

private theorem twirl_apply (φ : Operator ℚ n) (X : Square ℚ n) :
    twirl G φ X = groupAverage ℚ G fun g => groupAverage ℚ G fun g' =>
      permMatrix ℚ g⁻¹ * φ (permMatrix ℚ g * X * permMatrix ℚ g'⁻¹) * permMatrix ℚ g' := by
  simp only [twirl, groupAverage.apply, LinearMap.comp_apply, sandwich_apply]

private theorem invariant_twirl (φ : Operator ℚ n) : IsInvariantOperator G (twirl G φ) where
  left h hh X := by
    simp only [twirl_apply, groupAverage.mul_left]
    rw [eq_comm, ← groupAverage.comp_mul_right hh]
    simp [permMatrix_mul, ← mul_assoc]
  right h hh X := by
    simp only [twirl_apply, groupAverage.mul_right]
    refine groupAverage.congr fun g _ => ?_
    rw [eq_comm, ← groupAverage.comp_mul_right (G.inv_mem hh)]
    simp [permMatrix_mul, mul_assoc]

private theorem trace_twirl (hz : IsCentral G z) (φ : Operator ℚ n) :
    LinearMap.trace ℚ _ (LinearMap.mulLeft ℚ z ∘ₗ twirl G φ) = LinearMap.trace ℚ _ (LinearMap.mulLeft ℚ z ∘ₗ φ) := by
  let t : Operator ℚ n →ₗ[ℚ] ℚ := LinearMap.trace ℚ _ ∘ₗ LinearMap.mulLeft ℚ (LinearMap.mulLeft ℚ z)
  refine (groupAverage.map t _).trans (groupAverage.eq_const charAbove_rat fun g hg =>
    (groupAverage.map t _).trans (groupAverage.eq_const charAbove_rat fun g' _ => ?_))
  refine (LinearMap.trace_mul_comm _ (LinearMap.mulLeft ℚ z ∘ₗ sandwich (permMatrix ℚ g⁻¹) (permMatrix ℚ g') ∘ₗ φ) _).trans
    (congrArg _ (LinearMap.ext fun X => ?_))
  simp only [End.mul_apply, LinearMap.comp_apply, sandwich_apply, LinearMap.mulLeft_apply, ← mul_assoc, hz.comm g hg]
  simp [mul_assoc]

open Classical in
private theorem twirl_single (φ : Operator ℚ n) (p p' : Position n) : twirl G φ (single p.1 p.2 1) p'.1 p'.2 =
    (∑ g : G, ∑ g' : G, φ (single (g.1 p.1) (g'.1 p.2) 1) (g.1 p'.1) (g'.1 p'.2)) / Nat.card G ^ 2 := by
  have move (g g' : Perm (Fin n)) : permMatrix ℚ g * single p.1 p.2 1 * permMatrix ℚ g'⁻¹ = single (g p.1) (g' p.2) 1 := by
    ext i j
    simp only [mul_permMatrix_apply, permMatrix_mul_apply, single, of_apply, Perm.eq_inv_iff_eq]
  simp only [twirl_apply, move, groupAverage, Matrix.smul_apply, Matrix.sum_apply, mul_permMatrix_apply, permMatrix_mul_apply,
    inv_inv, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The average of a projection onto `U` is a multiple of `Π`. -/
private theorem twirl_projection (hE : IsComponent G E) {U : Submodule ℚ (Square ℚ n)} (le : U ≤ component G E)
    (stable : ∀ z, IsCentral G z → ∀ X ∈ U, z * X ∈ U) {π : Operator ℚ n} (range : ∀ X, π X ∈ U) (fixed : ∀ X ∈ U, π X = X)
    (factors : ∀ X, π (componentProjection G E X) = π X) (X : Square ℚ n) :
    (finrank ℚ (component G E) : ℚ) • twirl G π X = (finrank ℚ U : ℚ) • componentProjection G E X := by
  obtain ⟨mem, unit⟩ := hE.mem_component.1 (componentProjection_mem X)
  have same : twirl G π X = twirl G π (componentProjection G E X) := by
    rw [twirl_apply, twirl_apply]
    refine groupAverage.congr fun g hg => groupAverage.congr fun g' hg' => ?_
    rw [← hE.invariant_projection.left g hg, ← hE.invariant_projection.right _ (G.inv_mem hg'), factors]
  rw [same, hE.eq_smul_of_traces charAbove_rat (t := finrank ℚ U) (invariant_twirl π) (fun X => ?_) (fun z hz => ?_) mem, unit]
  · rw [twirl_apply]
    refine groupAverage.mem fun g hg => groupAverage.mem fun g' hg' => ?_
    rw [← hE.projection_eq_self (le (range _)), ← hE.invariant_projection.left _ (G.inv_mem hg),
      ← hE.invariant_projection.right _ hg']
    exact componentProjection_mem _
  · rw [trace_twirl hz]
    exact hE.trace_proportional charAbove_rat hz (fun X hX => (hE.mem_component.1 (le hX)).2) stable
      (fun X => stable z hz _ (range X)) fun X hX => congrArg (z * ·) (fixed X hX)

/-- **A nonzero subspace `U` of the component that the center preserves meets every irreducible piece of the component.** Together
with the orthogonal complement of the component, it meets every piece of the space of matrices. -/
theorem IsComponent.meetsEveryPiece (hE : IsComponent G E) {U : Submodule ℚ (Square ℚ n)} (le : U ≤ component G E) (ne : U ≠ ⊥)
    (stable : ∀ z, IsCentral G z → ∀ X ∈ U, z * X ∈ U) {V : Submodule ℚ (Position n → ℚ)} (inside : ∀ X ∈ U, entriesOf X ∈ V)
    (outside : ∀ X, entriesOf (X - componentProjection G E X) ∈ V) : MeetsEveryPiece G V := by
  obtain ⟨π, range, orthogonal, factors⟩ : ∃ π : Operator ℚ n, (∀ X, π X ∈ U) ∧ (∀ Y ∈ U, ∀ X, inner Y (π X) = inner Y X) ∧
      ∀ X, π (componentProjection G E X) = π X := by
    obtain ⟨π, range, orthogonal⟩ := exists_orthogonal_projection U
    exact ⟨π ∘ₗ componentProjection G E, fun X => range _,
      fun Y hY X => (orthogonal Y hY _).trans (inner_projection hE (le hY) X),
      fun X => congrArg π (hE.projection_eq_self (componentProjection_mem X))⟩
  have average := twirl_projection hE le stable range (fun X hX => sub_eq_zero.1 <| eq_zero_of_trace_mul_transpose <| by
    rw [← inner_apply, map_sub, orthogonal _ (sub_mem (range X) hX), sub_self]) factors
  have one_le : (1 : ℚ) ≤ finrank ℚ U := Nat.one_le_cast.2 (Submodule.one_le_finrank_iff.2 ne)
  obtain ⟨c, nonneg, c_le, average⟩ : ∃ c : ℚ, 0 ≤ c ∧ c ≤ n ^ 2 ∧ ∀ X, c • twirl G π X = componentProjection G E X :=
    ⟨finrank ℚ (component G E) / finrank ℚ U, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_self (Nat.cast_nonneg _) one_le).trans (mod_cast finrank_le_sq _),
      fun X => by rw [div_eq_inv_mul, mul_smul, average, inv_smul_smul₀ (one_pos.trans_le one_le).ne']⟩
  -- The operator `c π + (1 - Π)` has its values in `V`, and its average is the identity.
  let ω : Operator ℚ n := c • π + (.id - componentProjection G E)
  have apply (X) : ω X = c • π X + (X - componentProjection G E X) := rfl
  have round (X) : twirl G ω X = X := by
    have affine (f : Perm (Fin n) → Square ℚ n) (Y) : (groupAverage ℚ G fun g => c • f g + Y) = c • groupAverage ℚ G f + Y := by
      conv_rhs => rw [← groupAverage.const (G := G) charAbove_rat Y]
      simp only [groupAverage, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_comm c]
    conv_rhs => rw [← add_sub_cancel (componentProjection G E X) X]; enter [1]; rw [← average]
    simp only [twirl_apply, ← affine]
    refine groupAverage.congr fun g hg => groupAverage.congr fun g' hg' => ?_
    rw [apply, hE.invariant_projection.right _ (G.inv_mem hg'), hE.invariant_projection.left g hg, ← sub_mul, ← mul_sub, mul_add]
    simp only [← mul_assoc, permMatrix_inv_mul]
    simp [add_mul, mul_assoc]
  refine ⟨fun p => entriesOf (ω (single p.1 p.2 1)), fun p => ?_, fun p p' => ?_, fun p p' => ?_⟩
  · exact add_mem (V.smul_mem c (inside _ (range _))) (outside _)
  · have first := abs_le_one_of_inner (orthogonal _ (range (single p.1 p.2 1)) _) p'.1 p'.2
    have second := hE.abs_complement_le p p'
    have one : (1 : ℚ) ≤ n ^ 2 := one_le_pow₀ (mod_cast p.1.pos)
    refine (abs_add_le (c * π (single p.1 p.2 1) p'.1 p'.2) _).trans ((add_le_add le_rfl second).trans ?_)
    rw [abs_mul, abs_of_nonneg nonneg]
    linarith [mul_le_of_le_one_right nonneg first]
  · refine (twirl_single ω p p').symm.trans ?_
    simp only [round, single, of_apply, Prod.ext_iff]

end WorstCaseEquivalence
