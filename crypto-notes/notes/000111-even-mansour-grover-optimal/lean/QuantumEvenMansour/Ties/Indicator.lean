import QuantumEvenMansour.Basic.Points

/-! # Indicators -/

noncomputable section
namespace QuantumEvenMansour.Ties
open Finset
open scoped BigOperators
variable {α : Type} {p q : Prop}

open Classical in
/-- One if `p` holds, and otherwise zero. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_pos (h : p) : ind p = 1 := ite_eq_left h

theorem ind_neg (h : ¬p) : ind p = 0 := ite_eq_right h

@[simp] theorem ind_true : ind True = 1 := ind_pos trivial

@[simp] theorem ind_false : ind False = 0 := ind_neg id

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by by_cases h : p <;> simp [h]

positivity_lemma ind_nonneg

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by by_cases h : p <;> simp [h]

theorem ind_mono (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact ind_nonneg q

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by by_cases h : p <;> simp [h]

theorem ind_mul [Decidable p] (x : ℝ) : ind p * x = if p then x else 0 := by by_cases h : p <;> simp [h]

theorem ind_mul_sq (p : Prop) (x : ℝ) : (ind p * x) ^ 2 = ind p * x ^ 2 := by by_cases h : p <;> simp [h]

theorem ind_mul_le (p : Prop) {x : ℝ} (h : 0 ≤ x) : ind p * x ≤ x := mul_le_of_le_one_left h (ind_le_one p)

theorem ind_mul_le_ind_mul {x y : ℝ} (h : p → x ≤ y) : ind p * x ≤ ind p * y := by
  by_cases hp : p <;> simp [hp, h]

theorem ind_mul_congr {x y : ℝ} (h : p → x = y) : ind p * x = ind p * y := by by_cases hp : p <;> simp [hp, h]

theorem expect_ind [Fintype α] [Nonempty α] (E : α → Prop) : 𝔼 a, ind (E a) = (unif α).pr E := (ex_eq_expect _).symm

theorem sum_ind_mul [Fintype α] (a : α) (f : α → ℝ) : ∑ b, ind (a = b) * f b = f a := by
  classical simp [ind_mul]

/-- The union bound. -/
theorem ind_le_sum {S : Finset α} {E : α → Prop} (h : q → ∃ a ∈ S, E a) : ind q ≤ ∑ a ∈ S, ind (E a) := by
  by_cases hq : q
  · obtain ⟨a, ha, hE⟩ := h hq
    exact (ind_mono fun _ => hE).trans (single_le_sum (f := fun a => ind (E a)) (fun _ _ => ind_nonneg _) ha)
  · rw [ind_neg hq]; positivity

/-- If `a` is the only element that satisfies `E`, a sum over `E` has one term. -/
theorem sum_ind_mul_single {S : Finset α} {E : α → Prop} {a : α} (ha : a ∈ S) (hE : E a)
    (unique : ∀ b ∈ S, E b → b = a) (f : α → ℝ) : ∑ b ∈ S, ind (E b) * f b = f a := by
  rw [sum_eq_single_of_mem a ha fun b hb ne => by rw [ind_neg fun h => ne (unique b hb h), zero_mul], ind_pos hE, one_mul]

theorem sum_ind_mul_none {S : Finset α} {E : α → Prop} (none : ¬∃ a ∈ S, E a) (f : α → ℝ) :
    ∑ b ∈ S, ind (E b) * f b = 0 :=
  sum_eq_zero fun b hb => by rw [ind_neg fun h => none ⟨b, hb, h⟩, zero_mul]

/-- Disjoint events. -/
theorem sum_ind_eq {S : Finset α} {E : α → Prop} (unique : ∀ a ∈ S, ∀ b ∈ S, E a → E b → a = b) :
    ∑ a ∈ S, ind (E a) = ind (∃ a ∈ S, E a) := by
  by_cases h : ∃ a ∈ S, E a
  · have ⟨a, ha, hE⟩ := h
    simpa only [mul_one, ind_pos h] using sum_ind_mul_single ha hE (fun b hb hb' => unique b hb a ha hb' hE) fun _ => 1
  · simpa only [mul_one, ind_neg h] using sum_ind_mul_none h fun _ => 1

/-- Terms with disjoint supports are orthogonal. -/
theorem sum_ind_mul_sq {S : Finset α} {E : α → Prop} (unique : ∀ a ∈ S, ∀ b ∈ S, E a → E b → a = b) (f : α → ℝ) :
    (∑ a ∈ S, ind (E a) * f a) ^ 2 = ∑ a ∈ S, ind (E a) * f a ^ 2 := by
  by_cases h : ∃ a ∈ S, E a
  · have ⟨a, ha, hE⟩ := h
    simp only [sum_ind_mul_single ha hE fun b hb hb' => unique b hb a ha hb' hE]
  · simp [sum_ind_mul_none h]

end QuantumEvenMansour.Ties
