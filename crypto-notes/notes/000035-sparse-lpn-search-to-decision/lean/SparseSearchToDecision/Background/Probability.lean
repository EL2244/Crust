import Shared.Probability.Basic

/-! # Indicators and independent samples -/

noncomputable section
namespace SparseSearchToDecision
open Finset Function

variable {α ι κ Y Z : Type} {p q : Prop}

/-! ## Indicators -/

open Classical in
/-- The indicator of a proposition. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_pos (h : p) : ind p = 1 := ite_eq_left h

theorem ind_neg (h : ¬p) : ind p = 0 := ite_eq_right h

@[simp] theorem ind_true : ind True = 1 := ind_pos trivial

@[simp] theorem ind_false : ind False = 0 := ind_neg id

theorem ind_eq_ite (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by by_cases h : p <;> simp [h]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by by_cases h : p <;> simp [h]

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by by_cases h : p <;> simp [h]

theorem ind_mono (h : p → q) : ind p ≤ ind q := by by_cases hp : p <;> simp [hp, h, ind_nonneg]

theorem ind_not (p : Prop) : ind (¬p) = 1 - ind p := by by_cases h : p <;> simp [h]

@[simp] theorem ind_sq (p : Prop) : ind p ^ 2 = ind p := by by_cases h : p <;> simp [h]

@[simp] theorem abs_ind (p : Prop) : |ind p| = ind p := abs_of_nonneg (ind_nonneg p)

theorem ex_ind (μ : Law α) (E : α → Prop) : (μ.ex fun a => ind (E a)) = μ.pr E := rfl

/-! ## Independent samples -/

/-- Drawing the samples in `I` afresh does not change a mean. -/
theorem ex_resample [Finite ι] [DecidableEq ι] (μ : Law Z) (I : Finset ι) (g : (ι → Z) → ℝ) :
    (μ.iid ι).ex g = (μ.iid ι).ex fun z => (μ.iid ι).ex fun fresh => g (I.piecewise fresh z) :=
  congrArg (·.ex g) (Law.pi_resample (fun _ => μ) (· ∈ I)).symm

/-- Distinct members of a sequence of independent samples form an array of independent samples. -/
theorem iid_map_array [Finite α] [Finite ι] [Finite κ] (μ : Law Z) {e : ι × κ → α} (distinct : Injective e) :
    ((μ.iid α).map fun z i j => z (e (i, j))) = (μ.iid κ).iid ι := by
  have flat := (Law.pi_map_comp (fun _ : α => μ) distinct).trans (Law.pi_uncurry fun _ : ι × κ => μ)
  exact congrArg (·.map curry) flat

/-! ## Union bounds -/

/-- This lets a probability of `exp (-j)` pay for a union bound over `2 ^ j` events. -/
theorem two_pow_le_exp (j : ℕ) : (2 : ℝ) ^ j ≤ Real.exp j :=
  (pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le j).trans_eq (Real.exp_one_pow j)

end SparseSearchToDecision
