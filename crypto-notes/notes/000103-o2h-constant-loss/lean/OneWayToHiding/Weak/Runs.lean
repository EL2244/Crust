import OneWayToHiding.Measured.Potential

/-! # A run with weak measurements

A weak measurement that reports nothing multiplies the crucial part of the state by ζ (Definition 14.1). So ζ = 0 is an
ordinary measurement, and ζ = 1 is none at all. This file compares the same run at two values of ζ, in terms of the total
crucial mass A(ζ) that its measurements meet. -/

noncomputable section
namespace OneWayToHiding.Weak
open Matrix Shared.Quantum
variable {ι : Type} [Fintype ι] [DecidableEq ι] (ζ ζ' : ℝ)

open Classical in
/-- The Kraus operator of the outcome 0. -/
def damp (E : ι → Prop) : Op ι := diagonal fun i => if E i then (ζ : ℂ) else 1

theorem damp_mulVec (E : ι → Prop) (ψ : Ket ι) (i : ι) [Decidable (E i)] :
    (damp ζ E *ᵥ ψ) i = if E i then ζ * ψ i else ψ i := by
  rw [damp, mulVec_diagonal]
  by_cases h : E i <;> simp [h]

/-- A unitary, or a weak measurement of an event. -/
inductive Move (ι : Type) [Fintype ι] [DecidableEq ι]
  | apply (U : Op ι) (unitary : IsUnitary U)
  | look (E : ι → Prop)

namespace Move

def op : Move ι → Op ι
  | apply U _ => U
  | look E => damp ζ E

def projector : Move ι → Op ι
  | apply _ _ => 0
  | look E => proj E

def looks : Move ι → ℕ
  | apply _ _ => 0
  | look _ => 1

def inv : Move ι → Move ι
  | apply U h => apply Uᴴ (IsIsometry.conjTranspose h)
  | look E => look E

variable (m : Move ι) (ψ χ : Ket ι)

theorem inv_inv : m.inv.inv = m := by cases m <;> simp [inv]

theorem projector_inv : m.inv.projector = m.projector := by cases m <;> rfl

theorem op_inv : m.inv.op ζ = (m.op ζ)ᴴ := by
  cases m with
  | apply => rfl
  | look E =>
    simp only [inv, op, damp, diagonal_conjTranspose]
    congr 1; ext i; by_cases h : E i <;> simp [h]

theorem op_sub : m.op ζ *ᵥ ψ - m.op ζ' *ᵥ ψ = ((ζ - ζ' : ℝ) : ℂ) • (m.projector *ᵥ ψ) := by
  classical
  cases m with
  | apply => simp [op, projector]
  | look E => ext i; by_cases h : E i <;> simp [op, projector, damp_mulVec, proj_mulVec, h, sub_mul]

theorem normSq_op : normSq (m.op ζ *ᵥ ψ) = normSq ψ - (1 - ζ ^ 2) * normSq (m.projector *ᵥ ψ) := by
  classical
  cases m with
  | apply U h => simp [op, projector, IsIsometry.normSq_mulVec h]
  | look E =>
    simp only [op, projector, normSq, Finset.mul_sum, ← Finset.sum_sub_distrib, damp_mulVec, proj_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : E i <;> simp [h, mul_pow]
    ring

theorem braket_projector : braket χ (m.projector *ᵥ ψ) = braket (m.projector *ᵥ χ) (m.projector *ᵥ ψ) := by
  cases m with
  | apply => simp [projector]
  | look E => rw [projector, braket_mulVec_left, conjTranspose_proj, mulVec_mulVec, (isProjection_proj E).mul_self]

end Move

abbrev Run (ι : Type) [Fintype ι] [DecidableEq ι] : Type := List (Move ι)

namespace Run

/-- What the run has done to the state if no measurement has reported. -/
def op : Run ι → Op ι
  | [] => 1
  | m :: T => op T * m.op ζ

/-- The paper's A(ζ). -/
def mass : Run ι → Ket ι → ℝ
  | [], _ => 0
  | m :: T, ψ => normSq (m.projector *ᵥ ψ) + mass T (m.op ζ *ᵥ ψ)

/-- The number of measurements. -/
def looks : Run ι → ℕ
  | [] => 0
  | m :: T => m.looks + looks T

/-- The run backwards. -/
def inv : Run ι → Run ι
  | [] => []
  | m :: T => inv T ++ [m.inv]

variable (T T' : Run ι) (ψ χ : Ket ι)

theorem op_append : op ζ (T ++ T') = T'.op ζ * T.op ζ := by
  induction T with
  | nil => simp [op]
  | cons m T ih => simp only [List.cons_append, op, ih, Matrix.mul_assoc]

theorem mass_append : mass ζ (T ++ T') ψ = T.mass ζ ψ + T'.mass ζ (T.op ζ *ᵥ ψ) := by
  induction T generalizing ψ with
  | nil => simp [mass, op]
  | cons m T ih => simp only [List.cons_append, mass, ih, op, ← mulVec_mulVec, add_assoc]

theorem looks_append : looks (T ++ T') = T.looks + T'.looks := by
  induction T <;> simp_all [looks, add_assoc]

theorem inv_append : inv (T ++ T') = T'.inv ++ T.inv := by induction T <;> simp_all [inv]

theorem inv_inv : T.inv.inv = T := by induction T <;> simp_all [inv, inv_append, Move.inv_inv]

theorem op_inv : T.inv.op ζ = (T.op ζ)ᴴ := by induction T <;> simp_all [inv, op, op_append, Move.op_inv]

theorem looks_inv : T.inv.looks = T.looks := by
  induction T with
  | nil => rfl
  | cons m T ih => cases m <;> simp [inv, looks, looks_append, ih, Move.inv, Move.looks, add_comm]

theorem mass_nonneg : 0 ≤ T.mass ζ ψ := by
  induction T generalizing ψ with
  | nil => rfl
  | cons m T ih => exact add_nonneg (normSq_nonneg _) (ih _)

/-- Some measurement reports with probability (1 - ζ²) A(ζ). -/
theorem normSq_op : normSq (T.op ζ *ᵥ ψ) = normSq ψ - (1 - ζ ^ 2) * T.mass ζ ψ := by
  induction T generalizing ψ with
  | nil => simp [op, mass]
  | cons m T ih =>
    rw [op, ← mulVec_mulVec, ih, mass, m.normSq_op]; ring

/-! ## Two values of ζ -/

/-- Changing ζ one measurement at a time pairs a crucial part on the way out with one on the way back. -/
theorem pairing : ‖braket χ (T.op ζ *ᵥ ψ - T.op ζ' *ᵥ ψ)‖ ≤ |ζ - ζ'| * √(T.mass ζ ψ * T.inv.mass ζ' χ) := by
  induction T generalizing ψ with
  | nil => simp [op, mass]
  | cons m T ih =>
    have first : ‖braket χ (op ζ' T *ᵥ m.op ζ *ᵥ ψ - op ζ' T *ᵥ m.op ζ' *ᵥ ψ)‖ ≤
        |ζ - ζ'| * √(normSq (m.projector *ᵥ ψ) * normSq (m.projector *ᵥ (inv T).op ζ' *ᵥ χ)) := by
      rw [← mulVec_sub, braket_mulVec_right, ← op_inv, m.op_sub, braket_smul_right, m.braket_projector, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_braket_comm, Real.sqrt_mul (normSq_nonneg _), ← norm₂_eq_sqrt, ← norm₂_eq_sqrt]
      exact mul_le_mul_of_nonneg_left (norm_braket_le ..) (abs_nonneg _)
    simp only [op, mass, inv, mass_append, m.projector_inv, ← mulVec_mulVec, add_zero]
    rw [← sub_add_sub_cancel _ (op ζ' T *ᵥ m.op ζ *ᵥ ψ), braket_add_right]
    refine (norm_add_le ..).trans ((add_le_add (ih _) first).trans ?_)
    rw [← mul_add, add_comm, add_comm (mass ζ' _ _)]
    exact mul_le_mul_of_nonneg_left
      (sqrt_mul_add_sqrt_mul_le (normSq_nonneg _) (mass_nonneg ..) (normSq_nonneg _) (mass_nonneg ..)) (abs_nonneg _)

/-- The hybrid argument: very weak measurements hardly move the state. -/
theorem hybrid {ζ : ℝ} (h : ζ ≤ 1) : ‖T.op 1 *ᵥ ψ - T.op ζ *ᵥ ψ‖₂ ≤ (1 - ζ) * √(T.looks * T.mass ζ ψ) := by
  induction T generalizing ψ with
  | nil => simp [op, mass]
  | cons m T ih =>
    have first : ‖op 1 T *ᵥ m.op 1 *ᵥ ψ - op 1 T *ᵥ m.op ζ *ᵥ ψ‖₂ = (1 - ζ) * √(m.looks * normSq (m.projector *ᵥ ψ)) := by
      rw [← mulVec_sub, norm₂_eq_sqrt, normSq_op, one_pow, sub_self, zero_mul, sub_zero, ← norm₂_eq_sqrt, m.op_sub, norm₂_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h), norm₂_eq_sqrt]
      cases m <;> simp [Move.looks, Move.projector]
    simp only [op, mass, looks, ← mulVec_mulVec, Nat.cast_add]
    refine (norm₂_triangle _ (op 1 T *ᵥ m.op ζ *ᵥ ψ) _).trans ((add_le_add first.le (ih _)).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (sqrt_mul_add_sqrt_mul_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (normSq_nonneg _) (mass_nonneg ..)) (sub_nonneg.2 h)

/-- Triangle inequalities in two orthogonal directions combine. The six numbers are squared lengths. -/
theorem sqrt_add_le_of_le {x y z x' y' z' : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hy' : 0 ≤ y') (hz' : 0 ≤ z') (h : √x ≤ √y + √z)
    (h' : √x' ≤ √y' + √z') : √(x + x') ≤ √(y + y') + √(z + z') := by
  refine (Real.sqrt_le_sqrt (add_le_add (Real.sqrt_le_iff.1 h).2 (Real.sqrt_le_iff.1 h').2)).trans ?_
  simpa [Complex.norm_eq_sqrt_sq_add_sq, hy, hz, hy', hz'] using norm_add_le (⟨√y, √y'⟩ : ℂ) ⟨√z, √z'⟩

/-- Very weak measurements hardly change the crucial mass either. -/
theorem sqrt_mass_one_le {ζ : ℝ} (h : ζ ≤ 1) :
    √(T.mass 1 ψ) ≤ √(T.mass ζ ψ) + √((1 - ζ) ^ 2 * ((T.looks - 1 / 2) ^ 2 * T.mass ζ ψ)) := by
  induction T using List.reverseRecOn with
  | nil => simp [mass]
  | append_singleton T m ih =>
    cases m with
    | apply => simpa [mass_append, looks_append, mass, looks, Move.projector, Move.looks] using ih
    | look E =>
      have hA := mass_nonneg ζ T ψ
      have ha := normSq_nonneg (proj E *ᵥ op ζ T *ᵥ ψ)
      have last : √(normSq (proj E *ᵥ op 1 T *ᵥ ψ)) ≤
          √(normSq (proj E *ᵥ op ζ T *ᵥ ψ)) + √((1 - ζ) ^ 2 * (looks T * mass ζ T ψ)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.2 h), ← outcomeProb_eq_normSq, ← outcomeProb_eq_normSq]
        linarith [(le_abs_self _).trans (abs_sqrt_outcomeProb_sub_le (op 1 T *ᵥ ψ) (op ζ T *ᵥ ψ) E), hybrid T ψ h]
      simp only [mass_append, looks_append, mass, looks, Move.projector, Move.looks, add_zero, Nat.cast_add, Nat.cast_one]
      refine (sqrt_add_le_of_le hA (by positivity) ha (by positivity) ih last).trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      linarith [mul_nonneg (Nat.cast_nonneg (looks T)) hA, mul_nonneg (sq_nonneg (looks T + 1 - 1 / 2 : ℝ)) ha]

end Run
end OneWayToHiding.Weak
