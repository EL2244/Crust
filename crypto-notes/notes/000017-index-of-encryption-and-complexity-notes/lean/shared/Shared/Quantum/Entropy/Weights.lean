import Mathlib

/-! # The relative entropy of two lists of weights

These are the two facts on real numbers behind Klein's inequality and the monotonicity of quantum relative entropy. -/

noncomputable section
namespace Shared.Quantum
open Finset Real
variable {α β : Type} {p q : α → ℝ}

/-- `p` and `q` are nonnegative, and `p` vanishes wherever `q` does. -/
structure Dominated (p q : α → ℝ) : Prop where
  left_nonneg : ∀ a, 0 ≤ p a
  right_nonneg : ∀ a, 0 ≤ q a
  eq_zero : ∀ a, q a = 0 → p a = 0

namespace Dominated

theorem zero_or_pos (h : Dominated p q) (a : α) : p a = 0 ∨ 0 < p a ∧ 0 < q a :=
  (h.left_nonneg a).eq_or_lt.imp Eq.symm fun hp => ⟨hp, (h.right_nonneg a).lt_of_ne fun e => hp.ne' (h.eq_zero a e.symm)⟩

variable [Fintype α] [Fintype β]

/-- Gibbs' inequality. -/
theorem gibbs (h : Dominated p q) : ∑ a, p a - ∑ a, q a ≤ ∑ a, p a * (log (p a) - log (q a)) := by
  rw [← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  rcases h.zero_or_pos a with e | ⟨hp, hq⟩
  · simp [e, h.right_nonneg a]
  · have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hp)) hp.le
    rw [log_div hq.ne' hp.ne', mul_sub (p a) (q a / p a), mul_div_cancel₀ _ hp.ne'] at this
    linarith

/-- At `t = 0` this is minus the relative entropy, and for large `t` it is close to `(∑ p) log t`. -/
def potential (p q : α → ℝ) (t : ℝ) : ℝ := ∑ a, p a * (log (t * p a + q a) - log (p a))

theorem hasDerivAt_potential (h : Dominated p q) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (potential p q) (∑ a, p a ^ 2 / (t * p a + q a)) t := by
  refine HasDerivAt.fun_sum (A := fun a t => p a * (log (t * p a + q a) - log (p a))) fun a _ => ?_
  rcases h.zero_or_pos a with e | ⟨hp, hq⟩
  · simpa [e] using hasDerivAt_const t 0
  · exact ((((((hasDerivAt_id' t).mul_const (p a)).add_const (q a)).log (by positivity)).sub_const _).const_mul
      (p a)).congr_deriv (by ring)

theorem le_potential (h : Dominated p q) {t : ℝ} (ht : 0 < t) : (∑ a, p a) * log t ≤ potential p q t := by
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rcases h.zero_or_pos a with e | ⟨hp, hq⟩
  · simp [e]
  · have := log_le_log (mul_pos ht hp) (le_add_of_nonneg_right hq.le)
    rw [log_mul ht.ne' hp.ne'] at this
    exact mul_le_mul_of_nonneg_left (by linarith) hp.le

theorem potential_le (h : Dominated p q) {t : ℝ} (ht : 0 < t) : potential p q t ≤ (∑ a, p a) * log t + (∑ a, q a) / t := by
  rw [sum_mul, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rcases h.zero_or_pos a with e | ⟨hp, hq⟩
  · simpa [e] using div_nonneg (h.right_nonneg a) ht.le
  · have pos : 0 < t * p a + q a := by positivity
    have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos pos (mul_pos ht hp))) hp.le
    rw [log_div pos.ne' (mul_pos ht hp).ne', log_mul ht.ne' hp.ne',
      show p a * ((t * p a + q a) / (t * p a) - 1) = q a / t by field_simp; ring] at this
    linarith

/-- The relative entropy is an integral over `t` of the sums `∑ p² / (t p + q)`, up to a term that depends only on the total
weight of `p`. So it is enough to compare these sums. -/
theorem sum_mul_log_le {p' q' : β → ℝ} (h : Dominated p q) (h' : Dominated p' q') (total : ∑ b, p' b = ∑ a, p a)
    (le : ∀ t, 0 < t → ∑ b, p' b ^ 2 / (t * p' b + q' b) ≤ ∑ a, p a ^ 2 / (t * p a + q a)) :
    ∑ b, p' b * (log (p' b) - log (q' b)) ≤ ∑ a, p a * (log (p a) - log (q a)) := by
  have slope {t : ℝ} (ht : 0 ≤ t) := (h.hasDerivAt_potential ht).fun_sub (h'.hasDerivAt_potential ht)
  have mono : MonotoneOn (fun t => potential p q t - potential p' q' t) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun t ht => (slope ht).continuousAt.continuousWithinAt)
      (fun t ht => (slope (interior_subset ht)).hasDerivWithinAt) fun t ht => sub_nonneg.2 (le t (by simpa using ht))
  have near (t : ℝ) (ht : 0 < t) : potential p q 0 - potential p' q' 0 ≤ (∑ a, q a) / t := by
    linarith [mono Set.self_mem_Ici ht.le ht.le, h.potential_le ht, total ▸ h'.le_potential ht]
  have : potential p q 0 - potential p' q' 0 ≤ 0 :=
    ge_of_tendsto (Filter.tendsto_id.const_div_atTop _) ((Filter.eventually_gt_atTop 0).mono near)
  simp only [potential, zero_mul, zero_add, mul_sub, sum_sub_distrib] at this ⊢
  linarith

end Dominated
end Shared.Quantum
