import Shared.Probability.Basic
/-! # Splitting a probability according to the value of a random variable -/
noncomputable section
namespace OTCombiners
open Finset

variable {Ω α : Type} (μ : Law Ω) (X : Ω → α)

theorem pr_eq_sum_fibers_of_mem {E : Ω → Prop} (s : Finset α) (h : ∀ w ∈ μ.support, E w → X w ∈ s) :
    μ.pr E = ∑ a ∈ s, μ.pr fun w => X w = a ∧ E w := by
  classical
  simp only [Law.pr_eq, ← Law.ex_sum]
  refine μ.ex_congr_support fun w hw => ?_
  by_cases e : E w
  · simp [e, h w hw e]
  · simp [e]

open Classical in
theorem pr_eq_sum_fibers (E : Ω → Prop) : μ.pr E = ∑ a ∈ μ.support.image X, μ.pr fun w => X w = a ∧ E w :=
  pr_eq_sum_fibers_of_mem μ X _ fun _ hw _ => mem_image_of_mem X hw

/-- An inequality that holds given each value of `X` holds overall. -/
theorem pr_le_mul_of_fibers {E F : Ω → Prop} {c : ℝ} (nonneg : 0 ≤ c)
    (h : ∀ w₀, E w₀ → (μ.pr fun w => X w = X w₀ ∧ E w) ≤ c * μ.pr fun w => X w = X w₀ ∧ F w) :
    μ.pr E ≤ c * μ.pr F := by
  rw [pr_eq_sum_fibers μ X E, pr_eq_sum_fibers μ X F, mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases occurs : ∃ w, X w = a ∧ E w
  · obtain ⟨w₀, rfl, e⟩ := occurs
    exact h w₀ e
  · rw [μ.pr_eq_zero (not_exists.1 occurs)]
    exact mul_nonneg nonneg (μ.pr_nonneg _)

/-- If each of the events raises a counter that never exceeds `N`, then their probabilities add up to at most `N`. -/
theorem sum_pr_le_of_counter {E : ℕ → Ω → Prop} (count : ℕ → Ω → ℕ) {n N : ℕ}
    (mono : ∀ i w, count i w ≤ count (i + 1) w) (raises : ∀ i w, E i w → count i w < count (i + 1) w)
    (bound : ∀ w, count n w ≤ N) : ∑ i ∈ range n, μ.pr (E i) ≤ N := by
  refine le_trans ?_ (μ.ex_le_const (φ := fun w => count n w) fun w => Nat.cast_le.2 (bound w))
  clear bound
  induction n with
  | zero => simpa using μ.ex_nonneg _ fun _ => Nat.cast_nonneg _
  | succ n ih =>
    have step : μ.pr (E n) ≤ μ.ex fun w => (count (n + 1) w : ℝ) - count n w :=
      μ.pr_le_ex (fun w => sub_nonneg.2 (Nat.cast_le.2 (mono n w)))
        fun w e => le_sub_iff_add_le'.2 (by exact_mod_cast raises n w e)
    rw [Law.ex_sub] at step
    rw [sum_range_succ]
    linarith

end OTCombiners
