import Shared.Quantum.Operators
import Shared.LinearAlgebra.OperatorNorm
import Shared.LinearAlgebra.Frobenius
import Shared.Probability.Basic

/-!
# Operators that discard a register

An interval of Eve's computation is a linear map `W → W ⊗ E`, where `W` is her memory and `E` holds what she discards. We write
it as a function `A` from the basis `Ω` of `E` to the operators on `W`, scaled so that `‖A ψ‖²` is the mean of `‖A e ψ‖²`.
Such functions form a ring, in which the paths can be multiplied out.
-/

noncomputable section
namespace SmallMemory
open Matrix Finset Shared.Quantum
variable {Ω W : Type} [Fintype Ω] [Nonempty Ω] [Fintype W]

/-- `‖A ψ‖²`. -/
def weight (A : Ω → Op W) (ψ : Ket W) : ℝ := (unif Ω).ex fun e => normSq (A e *ᵥ ψ)

/-- `A` as one matrix, from `W` to `E ⊗ W`. -/
def stack : (Ω → Op W) →ₗ[ℝ] Matrix (Ω × W) W ℂ where
  toFun A := of fun p w => uniformKet Ω p.1 * A p.1 p.2 w
  map_add' A B := by ext; simp [mul_add]
  map_smul' c A := by ext; simp [mul_left_comm]

/-- `‖A‖`, the operator norm. -/
def gain : Seminorm ℝ (Ω → Op W) := (Seminorm.of opNorm opNorm_add_le opNorm_real_smul).comp stack

theorem weight_nonneg (A : Ω → Op W) (ψ : Ket W) : 0 ≤ weight A ψ := Law.ex_nonneg _ _ fun _ => normSq_nonneg _

omit [Nonempty Ω] in
theorem stack_mulVec (A : Ω → Op W) (ψ : Ket W) (p : Ω × W) : (stack A *ᵥ ψ) p = uniformKet Ω p.1 * (A p.1 *ᵥ ψ) p.2 := by
  simp [stack, mulVec, dotProduct, mul_sum, mul_assoc]

theorem weight_eq (A : Ω → Op W) (ψ : Ket W) : weight A ψ = ‖stack A *ᵥ ψ‖₂ ^ 2 := by
  rw [norm₂_sq, weight, ex_unif, div_eq_inv_mul]
  simp only [normSq, stack_mulVec, norm_mul, mul_pow, norm_uniformKet_sq, Fintype.sum_prod_type, mul_sum]

omit [Nonempty Ω] in
theorem gain_eq (A : Ω → Op W) : gain A = (stack A).opNorm := rfl

theorem gain_le_iff {A : Ω → Op W} {c : ℝ} (hc : 0 ≤ c) : gain A ≤ c ↔ ∀ ψ, weight A ψ ≤ c ^ 2 * normSq ψ := by
  simp only [gain_eq, opNorm_le_iff_sq hc, weight_eq, norm₂_sq]

theorem weight_le (A : Ω → Op W) (ψ : Ket W) : weight A ψ ≤ gain A ^ 2 * normSq ψ :=
  (gain_le_iff (apply_nonneg gain A)).1 le_rfl ψ

theorem weight_le_sq {A : Ω → Op W} {c : ℝ} (h : gain A ≤ c) {ψ : Ket W} (hψ : IsState ψ) : weight A ψ ≤ c ^ 2 := by
  simpa [hψ.normSq_eq] using (gain_le_iff ((apply_nonneg gain A).trans h)).1 h ψ

theorem weight_smul (c : ℝ) (A : Ω → Op W) (ψ : Ket W) : weight (c • A) ψ = c ^ 2 * weight A ψ := by
  have : c • stack A = (c : ℂ) • stack A := by ext; simp
  simp only [weight_eq, map_smul, this, smul_mulVec, norm₂_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Close operators give close probabilities. -/
theorem abs_weight_sub_le (A B : Ω → Op W) {ψ : Ket W} (hψ : IsState ψ) :
    |weight A ψ - weight B ψ| ≤ (gain A + gain B) * gain (A - B) := by
  have le (C : Ω → Op W) : ‖stack C *ᵥ ψ‖₂ ≤ gain C := by simpa [hψ.norm₂_eq, gain_eq] using l2Norm_mulVec_le (stack C) ψ
  rw [weight_eq, weight_eq, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm₂_nonneg _) (norm₂_nonneg _))]
  refine mul_le_mul (add_le_add (le A) (le B)) ((abs_norm₂_sub_le _ _).trans ?_) (abs_nonneg _)
    (add_nonneg (apply_nonneg gain _) (apply_nonneg gain _))
  simpa only [map_sub, sub_mulVec] using le (A - B)

/-- **From one vector to the operator norm.** The sum has one term for each basis state of Eve's memory, however much she has
discarded. No other part of the proof uses the bound on her memory. -/
theorem gain_sq_le_sum_weight [DecidableEq W] (A : Ω → Op W) : gain A ^ 2 ≤ ∑ w, weight A (ket w) := by
  refine (pow_le_pow_left₀ (apply_nonneg gain A) (opNorm_le_frobeniusNorm _) 2).trans_eq ?_
  rw [frobeniusNorm_sq, sum_comm]
  simp only [weight_eq, norm₂_sq, mulVec_ket, normSq]

/-! ## One discarded register for each step -/

variable {T : ℕ} {Junk : Type}

/-- `A` involves only the registers discarded in the steps `a, …, b - 1`. -/
def During (a b : ℕ) (A : (Fin T → Junk) → Op W) : Prop := DependsOn A {i : Fin T | a ≤ i ∧ i < b}

namespace During
variable {a b c : ℕ} {A B : (Fin T → Junk) → Op W}

theorem mul (hB : During b c B) (hA : During a b A) (ab : a ≤ b) (bc : b ≤ c) : During a c (B * A) := fun e e' h => by
  rw [Pi.mul_apply, Pi.mul_apply, hA fun i hi => h i ⟨hi.1, hi.2.trans_le bc⟩, hB fun i hi => h i ⟨ab.trans hi.1, hi.2⟩]

/-- The norm is submultiplicative for consecutive intervals. -/
theorem gain_mul_le [Fintype Junk] [Nonempty Junk] (hB : During b c B) (hA : During a b A) : gain (B * A) ≤ gain B * gain A := by
  refine (gain_le_iff (mul_nonneg (apply_nonneg gain _) (apply_nonneg gain _))).2 fun ψ => ?_
  calc weight (B * A) ψ = (unif _).ex fun e => weight B (A e *ᵥ ψ) := by
        simp only [weight, unif_fun]
        conv_lhs => rw [Law.iid, ← Law.pi_resample (fun _ => unif Junk) fun i : Fin T => b ≤ i]
        simp only [Law.ex_bind, Law.ex_map, Pi.mul_apply, mulVec_mulVec]
        refine Law.ex_congr _ fun e => Law.ex_congr _ fun e' => ?_
        rw [@hB _ e' fun i hi => ite_eq_left hi.1, @hA _ e fun i hi => ite_eq_right hi.2.not_ge]
    _ ≤ (unif _).ex fun e => gain B ^ 2 * normSq (A e *ᵥ ψ) := Law.ex_mono _ fun e => weight_le B _
    _ = gain B ^ 2 * weight A ψ := Law.ex_const_mul _ _ _
    _ ≤ gain B ^ 2 * (gain A ^ 2 * normSq ψ) := mul_le_mul_of_nonneg_left (weight_le A ψ) (sq_nonneg _)
    _ = _ := by ring

end During
end SmallMemory
