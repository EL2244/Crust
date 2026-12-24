import Shared.Probability.Fourier.Binary

/-!
# What the messages reveal about the key

Take any protocol on a table `b`, with coins `ω`, messages `τ b ω` and key `κ b ω`. Its bias is a family of functions of the
table, one for each value of the messages. A guess of the key is as good as its inner product with this family.
-/

noncomputable section
namespace UnconditionalEncryption
open Finset Cube

variable {T C Ω : Type}

/-- A real function of the table, for each value of the messages. -/
abbrev Family (T C : Type) : Type := T → (C → ZMod 2) → ℝ

section Norm
variable [Fintype T] [Fintype C]

/-- The paper's `‖D‖`. -/
def familyNorm (D : Family T C) : ℝ := ∑ t, (unif (C → ZMod 2)).ex fun b => |D t b|

/-- Up to an error of norm `ε`, the family `D` has no Fourier coefficient of degree below `d`. -/
def NeedsDegree (D : Family T C) (ε d : ℝ) : Prop :=
  ∃ ψ : Family T C, familyNorm (D - ψ) ≤ ε ∧ ∀ t ξ, hammingNorm ξ < d → coeffAt (ψ t) ξ = 0

theorem familyNorm_nonneg (D : Family T C) : 0 ≤ familyNorm D := sum_nonneg fun _ _ => Law.ex_nonneg _ _ fun _ => abs_nonneg _

@[simp] theorem familyNorm_zero : familyNorm (0 : Family T C) = 0 := by simp [familyNorm]

theorem familyNorm_sub_comm (D ψ : Family T C) : familyNorm (D - ψ) = familyNorm (ψ - D) :=
  sum_congr rfl fun _ _ => Law.ex_congr _ fun _ => abs_sub_comm _ _

theorem familyNorm_add_le (D ψ : Family T C) : familyNorm (D + ψ) ≤ familyNorm D + familyNorm ψ := by
  simp only [familyNorm, ← sum_add_distrib, ← Law.ex_add]
  exact sum_le_sum fun _ _ => Law.ex_mono _ fun _ => abs_add_le _ _

theorem familyNorm_sub_le (D D' ψ : Family T C) : familyNorm (D - ψ) ≤ familyNorm (D - D') + familyNorm (D' - ψ) := by
  rw [← sub_add_sub_cancel D D' ψ]
  exact familyNorm_add_le _ _

theorem familyNorm_le_add (D ψ : Family T C) : familyNorm ψ ≤ familyNorm (D - ψ) + familyNorm D := by
  simpa only [sub_zero, familyNorm_sub_comm ψ D] using familyNorm_sub_le ψ D 0

theorem familyNorm_sum_le {ι : Type} (s : Finset ι) (D : ι → Family T C) :
    familyNorm (∑ i ∈ s, D i) ≤ ∑ i ∈ s, familyNorm (D i) :=
  le_sum_of_subadditive familyNorm familyNorm_zero.le familyNorm_add_le s D

end Norm

variable [Finite Ω] [Nonempty Ω] (τ τ' : (C → ZMod 2) → Ω → T) (κ κ' : (C → ZMod 2) → Ω → ZMod 2)

open Classical in
/-- The paper's `D`. Given the table `b`, it is `Pr[τ = t, κ = 0] - Pr[τ = t, κ = 1]`. -/
def keyBias : Family T C := fun t b => (unif Ω).ex fun ω => if τ b ω = t then bitSign (κ b ω) else 0

theorem keyBias_eq_sub (t : T) (b : C → ZMod 2) : keyBias τ κ t b =
    ((unif Ω).pr fun ω => τ b ω = t ∧ κ b ω = 0) - (unif Ω).pr fun ω => τ b ω = t ∧ κ b ω = 1 := by
  classical
  rw [Law.pr_eq, Law.pr_eq, ← Law.ex_sub]
  refine Law.ex_congr _ fun ω => ?_
  by_cases same : τ b ω = t <;> rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (κ b ω) with key | key <;> simp [same, key]

variable [Fintype T]

/-- A guess `A`, made from the messages, has this correlation with the key. -/
theorem sum_mul_keyBias (A : T → ℝ) (b : C → ZMod 2) :
    ∑ t, A t * keyBias τ κ t b = (unif Ω).ex fun ω => A (τ b ω) * bitSign (κ b ω) := by
  classical
  simp only [keyBias, ← Law.ex_const_mul, ← Law.ex_sum]
  exact Law.ex_congr _ fun ω => by simp

/-- A sum of absolute values is attained by a bounded guess. -/
theorem sum_abs_le_of_guesses {f : T → ℝ} {c : ℝ} (h : ∀ A : T → ℝ, (∀ t, |A t| ≤ 1) → ∑ t, A t * f t ≤ c) :
    ∑ t, |f t| ≤ c := by
  simpa using h (fun t => SignType.sign (f t)) fun t => by cases SignType.sign (f t) <;> simp

theorem abs_mul_bitSign (x : ℝ) (b : ZMod 2) : |x * bitSign b| = |x| := by rw [abs_mul, abs_bitSign, mul_one]

variable [Fintype C]

theorem familyNorm_keyBias_le : familyNorm (keyBias τ κ) ≤ 1 := by
  rw [familyNorm, ← Law.ex_sum]
  refine Law.ex_le_const _ fun b => sum_abs_le_of_guesses fun A bounded => ?_
  rw [sum_mul_keyBias]
  exact Law.ex_le_const _ fun ω => (le_abs_self _).trans ((abs_mul_bitSign _ _).trans_le (bounded _))

/-- Two protocols that agree except with probability `ε` have biases within `2 ε`. -/
theorem familyNorm_keyBias_sub_le {ε : ℝ}
    (rare : ∀ ω, ((unif (C → ZMod 2)).pr fun b => ¬(τ b ω = τ' b ω ∧ κ b ω = κ' b ω)) ≤ ε) :
    familyNorm (keyBias τ κ - keyBias τ' κ') ≤ 2 * ε := by
  classical
  have given (b : C → ZMod 2) : ∑ t, |keyBias τ κ t b - keyBias τ' κ' t b| ≤
      (unif Ω).ex fun ω => 2 * if ¬(τ b ω = τ' b ω ∧ κ b ω = κ' b ω) then 1 else 0 := by
    refine sum_abs_le_of_guesses fun A bounded => ?_
    simp only [mul_sub, sum_sub_distrib, sum_mul_keyBias, ← Law.ex_sub]
    refine Law.ex_mono _ fun ω => ?_
    by_cases agree : τ b ω = τ' b ω ∧ κ b ω = κ' b ω
    · rw [ite_eq_right (not_not.2 agree), agree.1, agree.2, sub_self, mul_zero]
    · have := abs_le.1 ((abs_mul_bitSign _ (κ b ω)).trans_le (bounded (τ b ω)))
      have := abs_le.1 ((abs_mul_bitSign _ (κ' b ω)).trans_le (bounded (τ' b ω)))
      rw [ite_eq_left agree]
      linarith
  rw [familyNorm, ← Law.ex_sum]
  refine (Law.ex_mono _ given).trans ?_
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun ω => ?_
  rw [Law.ex_const_mul, ← Law.pr_eq]
  linarith [rare ω]

end UnconditionalEncryption
