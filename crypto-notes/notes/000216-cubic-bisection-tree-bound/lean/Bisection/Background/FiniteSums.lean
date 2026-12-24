import Shared.Complexity.Math.ListSum

/-! # Indicators and finite sums -/

open Finset MeasureTheory

namespace Bisection

variable {α β : Type}

/-- 1 if `A` holds, and 0 if not. -/
def ind (A : Prop) [Decidable A] : ℝ := if A then 1 else 0

theorem ind_nonneg (A : Prop) [Decidable A] : 0 ≤ ind A := by
  unfold ind
  split <;> norm_num

theorem ind_le_one (A : Prop) [Decidable A] : ind A ≤ 1 := by
  unfold ind
  split <;> norm_num

theorem ind_mono {A B : Prop} [Decidable A] [Decidable B] (h : A → B) : ind A ≤ ind B := by
  by_cases holds : A
  · simp [ind, holds, h holds]
  · exact (ite_eq_right holds).trans_le (ind_nonneg B)

theorem sum_mul_ind (s : Finset α) (f : α → ℝ) (E : α → Prop) [DecidablePred E] :
    ∑ a ∈ s, f a * ind (E a) = ∑ a ∈ s with E a, f a := by
  simp [ind, sum_filter]

/-- The measure of an event, from the distribution of a variable with finitely many values that decides it. -/
theorem sum_measureReal_mul_ind {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → α}
    {s : Finset α} (measurable : ∀ a, MeasurableSet {ω | f ω = a}) (values : ∀ ω, f ω ∈ s) (E : α → Prop)
    [DecidablePred E] : ∑ a ∈ s, μ.real {ω | f ω = a} * ind (E a) = μ.real {ω | E (f ω)} := by
  rw [sum_mul_ind]
  exact (sum_measureReal_preimage_singleton _ fun a _ => measurable a).trans (by simp [values])

/-- Two double sums change places. -/
theorem sum_comm₂ (s : Finset α) (t : Finset β) (f : α → α → β → β → ℝ) :
    ∑ a ∈ s, ∑ a' ∈ s, ∑ b ∈ t, ∑ b' ∈ t, f a a' b b' = ∑ b ∈ t, ∑ b' ∈ t, ∑ a ∈ s, ∑ a' ∈ s, f a a' b b' := by
  simpa only [sum_product] using sum_comm (s := s ×ˢ s) (t := t ×ˢ t) (f := fun a b => f a.1 a.2 b.1 b.2)

theorem sum_Icc_first (f : ℤ → ℝ) {m n : ℤ} (h : m ≤ n) : ∑ a ∈ Icc m n, f a = f m + ∑ a ∈ Icc (m + 1) n, f a := by
  rw [Icc_add_one_left_eq_Ioc, add_sum_Ioc_eq_sum_Icc h]

theorem sum_map_filter_eq_mul_ind (l : List α) (E : α → Prop) [DecidablePred E] (g : α → ℝ) :
    ((l.filter (E ·)).map g).sum = (l.map fun a => g a * ind (E a)).sum := by
  simp [Complexity.sum_map_filter, ind]

end Bisection
