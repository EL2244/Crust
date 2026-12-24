import WorstCaseEquivalence.Lattice.Integrality

/-!
# The projection onto a component, and the values of its character

The projection `Π` onto `𝓜` is a multiple of the operator that sends `X` to the mean of `tr (X g⁻¹) • E g`. In the paper, the
character values `χ(h)` lie in a number field. Here they are central matrices with rational entries.
-/

noncomputable section
namespace WorstCaseEquivalence
open Equiv Matrix Module
open scoped Nat

variable {n : ℕ} {G : Subgroup (Perm (Fin n))} {E X Y : Square ℚ n} {g h : Perm (Fin n)}

variable (G E) in
/-- The degree of the character, divided by its multiplicity. -/
def frameRatio : ℚ := (E.rank : ℚ)⁻¹ * finrank ℚ (component G E)

variable (G E) in
/-- The orthogonal projection `Π` onto the component. -/
def componentProjection : Operator ℚ n := frameRatio G E • frameOperator G E

variable (G E) in
/-- The central matrix that acts on the component as `χ(h)`, divided by the multiplicity of `χ`. -/
def characterValue (h : Perm (Fin n)) : Square ℚ n := frameRatio G E • classAverage G (permMatrix ℚ h)

theorem frameRatio_nonneg : 0 ≤ frameRatio G E := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem isCentral_characterValue (hh : h ∈ G) : IsCentral G (characterValue G E h) :=
  (isCentral_classAverage (groupAlgebra.perm_mem hh)).smul _

theorem permMatrix_mem_integerMatrices (g : Perm (Fin n)) : permMatrix ℚ g ∈ integerMatrices :=
  mem_integerMatrices.2 ⟨_, castMatrix_permMatrix g⟩

namespace IsComponent
variable (hE : IsComponent G E)
include hE

omit hE in
theorem _root_.WorstCaseEquivalence.componentProjection_mem (X : Square ℚ n) : componentProjection G E X ∈ component G E :=
  Submodule.smul_mem _ _ (frameOperator_mem E X)

theorem projection_of_mem (hX : X ∈ groupAlgebra ℚ G) : componentProjection G E X = E * X := by
  rw [componentProjection, LinearMap.smul_apply, frameRatio, mul_smul, hE.tight_frame charAbove_rat hX,
    trace_eq_rank_of_mul_self hE.idem, inv_smul_smul₀ (Nat.cast_ne_zero.2 hE.rank_pos.ne')]

theorem projection_eq_self (hX : X ∈ component G E) : componentProjection G E X = X :=
  have h := hE.mem_component.1 hX
  (hE.projection_of_mem h.1).trans h.2

theorem invariant_projection : IsInvariantOperator G (componentProjection G E) where
  left g hg X := by simp [componentProjection, hE.invariant_frameOperator.left g hg]
  right g hg X := by simp [componentProjection, hE.invariant_frameOperator.right g hg]

/-- An element of the component cannot tell a matrix from its projection. -/
theorem trace_mul_projection (hY : Y ∈ component G E) (X : Square ℚ n) :
    (Y * componentProjection G E X).trace = (Y * X).trace := by
  classical
  have trace (X : Square ℚ n) : (componentProjection G E X).trace = (X * E).trace := by
    conv_rhs => rw [hE.eq_average]
    simp only [componentProjection, frameRatio, LinearMap.smul_apply, frameOperator_apply, groupAverage, Matrix.mul_smul,
      Finset.mul_sum, trace_smul, trace_sum]
    rw [← Equiv.sum_comp (Equiv.inv G)]
    simp [mul_comm]
  obtain ⟨mem, unit⟩ := hE.mem_component.1 hY
  rw [← hE.invariant_projection.mul_left mem, trace, trace_mul_cycle, unit]

theorem transpose_mem_component (hY : Y ∈ component G E) : Yᵀ ∈ component G E := by
  obtain ⟨mem, unit⟩ := hE.mem_component.1 hY
  refine hE.mem_component.2 ⟨groupAlgebra.transpose_mem mem, ?_⟩
  rw [← hE.transpose_eq hE.idem, ← transpose_mul, hE.commute mem, unit]

/-- **Products of character values have integer traces,** since these are the traces of the maps `X ↦ h X g` on the component. -/
theorem trace_characterValue_mem_integers (hh : h ∈ G) (hg : g ∈ G) :
    (E * characterValue G E h * permMatrix ℚ g).trace ∈ integers := by
  have comm : componentProjection G E ∘ₗ sandwich (permMatrix ℚ h) (permMatrix ℚ g) =
      sandwich (permMatrix ℚ h) (permMatrix ℚ g) ∘ₗ componentProjection G E := LinearMap.ext fun X => by
    simp [hE.invariant_projection.right g hg, hE.invariant_projection.left h hh]
  have idem : componentProjection G E ∘ₗ componentProjection G E = componentProjection G E :=
    LinearMap.ext fun X => hE.projection_eq_self (componentProjection_mem X)
  have integer := operator_trace_mem_integers idem
    (isOfFinOrder_sandwich (isOfFinOrder_permMatrix h) (isOfFinOrder_permMatrix g)) comm
  rw [End.mul_eq_comp, comm, componentProjection, LinearMap.comp_smul, map_smul, trace_comp_frameOperator] at integer
  rw [characterValue, Matrix.mul_smul, Matrix.smul_mul, trace_smul, hE.mul_classAverage, classAverage, groupAverage.mul_right,
    groupAverage.trace]
  refine (groupAverage.congr (F := ℚ) (G := G) (M := ℚ) fun x _ => ?_).subst
    (motive := fun y => frameRatio G E • y ∈ integers) integer
  rw [sandwich_apply, trace_mul_comm, ← hE.comm h hh]
  simp only [mul_assoc]

/-! ## Denominators -/

private theorem denominator_average {f : Perm (Fin n) → Square ℚ n} (integer : ∀ g ∈ G, f g ∈ integerMatrices) :
    ((n ! ^ 2 : ℕ) : ℚ) • frameRatio G E • groupAverage ℚ G f ∈ integerMatrices := by
  have dvd : E.rank * Nat.card G ∣ n ! ^ 2 := sq n ! ▸ mul_dvd_mul (Nat.dvd_factorial hE.rank_pos E.rank_le_width)
    (by simpa [Fintype.card_perm] using G.card_subgroup_dvd_card)
  refine smul_mem_integerMatrices_of_dvd ?_ dvd
  rw [groupAverage, smul_smul, smul_smul]
  refine smul_mem_integerMatrices (Subring.mem_bot.2 ⟨finrank ℚ (component G E), ?_⟩) (sum_mem fun g _ => integer g.1 g.2)
  have := charAbove_rat.card_ne_zero G
  have : (E.rank : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hE.rank_pos.ne'
  rw [frameRatio]
  push_cast
  field_simp

theorem denominator_characterValue (h : Perm (Fin n)) : ((n ! ^ 2 : ℕ) : ℚ) • characterValue G E h ∈ integerMatrices :=
  hE.denominator_average fun _ _ => by simp only [← permMatrix_mul, permMatrix_mem_integerMatrices]

theorem denominator : ((n ! ^ 2 : ℕ) : ℚ) • E ∈ integerMatrices := by
  rw [hE.eq_average]
  refine hE.denominator_average fun g hg => smul_mem_integerMatrices ?_ (permMatrix_mem_integerMatrices g)
  obtain ⟨t, ht, -⟩ := hE.exists_trace_eq_int hE.idem (G.inv_mem hg)
  exact ⟨t, ht.symm⟩

theorem denominator_projection (hX : X ∈ integerMatrices) :
    ((n ! ^ 4 : ℕ) : ℚ) • componentProjection G E X ∈ integerMatrices := by
  have := hE.denominator_average (f := fun g => (X * permMatrix ℚ g⁻¹).trace • (((n ! ^ 2 : ℕ) : ℚ) • E * permMatrix ℚ g))
    fun g _ => smul_mem_integerMatrices (trace_mem_integers (mul_mem hX (permMatrix_mem_integerMatrices _)))
      (mul_mem hE.denominator (permMatrix_mem_integerMatrices g))
  convert this using 1
  simp only [componentProjection, LinearMap.smul_apply, frameOperator_apply, groupAverage, Finset.smul_sum, Matrix.smul_mul,
    smul_smul]
  exact Finset.sum_congr rfl fun g _ => by congr 1; push_cast; ring

end IsComponent
end WorstCaseEquivalence
