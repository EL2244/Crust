import Shared.LinearAlgebra.Positivity
import Shared.Probability.Basic

/-! # Counting with indicators

Numbers of pairs and quadruples of queries are written as real sums of indicators, so that a mean can be taken term by term. -/

noncomputable section
namespace LubyRackoffSix
open Finset

open Classical in
/-- `𝟙[P]` is 1 if `P` holds and 0 otherwise. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

@[inherit_doc] scoped notation "𝟙[" P "]" => ind P

variable {P Q : Prop} {α : Type}

theorem ind_eq_ite (P : Prop) [Decidable P] : 𝟙[P] = if P then 1 else 0 := by unfold ind; congr

theorem ind_pos (h : P) : 𝟙[P] = 1 := ite_eq_left h
theorem ind_neg (h : ¬P) : 𝟙[P] = 0 := ite_eq_right h
@[simp] theorem ind_true : 𝟙[True] = 1 := ind_pos trivial
@[simp] theorem ind_false : 𝟙[False] = 0 := ind_neg id

theorem ind_nonneg (P : Prop) : 0 ≤ 𝟙[P] := by by_cases h : P <;> simp [h]
theorem ind_le_one (P : Prop) : 𝟙[P] ≤ 1 := by by_cases h : P <;> simp [h]
theorem ind_congr (h : P ↔ Q) : 𝟙[P] = 𝟙[Q] := by rw [h]
theorem ind_and (P Q : Prop) : 𝟙[P ∧ Q] = 𝟙[P] * 𝟙[Q] := by by_cases h : P <;> simp [h]

positivity_lemma ind_nonneg

theorem ind_le {c : ℝ} (nonneg : 0 ≤ c) (h : P → 1 ≤ c) : 𝟙[P] ≤ c := by
  by_cases hP : P
  exacts [(ind_pos hP).trans_le (h hP), (ind_neg hP).trans_le nonneg]

theorem ind_mono (h : P → Q) : 𝟙[P] ≤ 𝟙[Q] := ind_le (ind_nonneg Q) fun hP => (ind_pos (h hP)).ge

theorem ind_or_le (P Q : Prop) : 𝟙[P ∨ Q] ≤ 𝟙[P] + 𝟙[Q] := by
  by_cases h : P <;> simp [h, ind_nonneg]

/-- Under an indicator, its condition may be assumed. -/
theorem ind_mul_le_ind_mul {x y : ℝ} (h : P → x ≤ y) : 𝟙[P] * x ≤ 𝟙[P] * y := by
  by_cases hP : P <;> simp [hP, h]

theorem ex_ind (μ : Law α) (E : α → Prop) : (μ.ex fun a => 𝟙[E a]) = μ.pr E := rfl

theorem pr_const_and (μ : Law α) (P : Prop) (E : α → Prop) : (μ.pr fun a => P ∧ E a) = 𝟙[P] * μ.pr E := by
  by_cases h : P <;> simp [h]

variable [Fintype α]

theorem sum_ind_nonneg (E : α → Prop) : 0 ≤ ∑ a, 𝟙[E a] := sum_nonneg fun _ _ => ind_nonneg _

theorem sum_ind_eq_card (E : α → Prop) [DecidablePred E] : ∑ a, 𝟙[E a] = (univ.filter E).card := by
  simp [ind_eq_ite]

@[simp] theorem sum_ind_eq_mul (b : α) (φ : α → ℝ) : ∑ a, 𝟙[a = b] * φ a = φ b := by
  classical
  simp [ind_eq_ite]

@[simp] theorem sum_ind_eq_mul' (b : α) (φ : α → ℝ) : ∑ a, 𝟙[b = a] * φ a = φ b := by
  classical
  simp [ind_eq_ite]

@[simp] theorem sum_ind_eq (b : α) : ∑ a, 𝟙[a = b] = 1 := by simpa using sum_ind_eq_mul b fun _ => 1
@[simp] theorem sum_ind_eq' (b : α) : ∑ a, 𝟙[b = a] = 1 := by simpa using sum_ind_eq_mul' b fun _ => 1

/-- A condition with at most one solution. -/
theorem sum_ind_le_one {E : α → Prop} (unique : ∀ a b, E a → E b → a = b) : ∑ a, 𝟙[E a] ≤ 1 := by
  by_cases h : ∃ b, E b
  · obtain ⟨b, hb⟩ := h
    exact (sum_le_sum fun a _ => ind_mono fun ha => unique a b ha hb).trans (sum_ind_eq b).le
  · simp [not_exists.1 h]

end LubyRackoffSix
