import Shared.Probability.Concentration.Chernoff

/-!
# Estimating the square root of a probability

Okamoto's inequalities: after `N` trials, the square root of the observed rate is within about `1 / √N` of the square root
of the true rate, whatever that rate is. So a change in the probability of a rare event is cheap to measure.
-/

noncomputable section
namespace EarlyWarning.Search
open Finset Real

/-- Make `N` trials, and say whether the square root of the rate of acceptance reaches `c`. -/
def reaches (N : ℕ) (c : ℝ) (trial : Law Bool) : Law Bool :=
  (trial.iid (Fin N)).map fun b => decide (⌈N * c ^ 2⌉₊ ≤ #{i | b i = true})

variable {N : ℕ} {a b c : ℝ} {trial : Law Bool}

theorem subPoisson_trials :
    (trial.iid (Fin N)).SubPoisson (fun b => #{i | b i = true}) (N * trial.pr (· = true)) := by
  simpa using Law.subPoisson_count_iid trial (univ : Finset (Fin N)) (· = true)

theorem pr_reaches_le (ha : 0 < a) (low : √(trial.pr (· = true)) ≤ a) (hc : a ≤ c) :
    (reaches N c trial).pr (· = true) ≤ exp (-(2 * N * (c - a) ^ 2)) := by
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ, 0 ≤ δ ∧ c = a * (1 + δ) := ⟨c / a - 1, sub_nonneg.2 ((one_le_div ha).2 hc), by field_simp; ring⟩
  have mean : N * trial.pr (· = true) ≤ N * a ^ 2 := mul_le_mul_of_nonneg_left ((sqrt_le_left ha.le).1 low) N.cast_nonneg
  simp only [reaches, Law.pr_map, decide_eq_true_eq, Nat.ceil_le]
  refine (subPoisson_trials.upper_of_one_le mean (one_le_pow₀ (n := 2) (le_add_of_nonneg_right hδ)) _).trans (exp_le_exp.2 ?_)
  have key : δ * (2 + 3 * δ) ≤ 2 * (1 + δ) ^ 2 * log (1 + δ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_log_one_add_of_nonneg hδ) (by positivity))
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    linarith [pow_nonneg hδ 3]
  rw [log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left key (mul_nonneg N.cast_nonneg (sq_nonneg a))]

theorem pr_not_reaches_le (hc : 0 < c) (hb : c ≤ b) (high : b ≤ √(trial.pr (· = true))) :
    (reaches N c trial).pr (¬· = true) ≤ exp (-(N * (b - c) ^ 2)) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z, 1 ≤ z ∧ b = c * z := ⟨b / c, (one_le_div hc).2 hb, (mul_div_cancel₀ b hc.ne').symm⟩
  have pos : 0 < z := one_pos.trans_le hz
  have mean : N * (c * z) ^ 2 ≤ N * trial.pr (· = true) :=
    mul_le_mul_of_nonneg_left ((le_sqrt (mul_pos hc pos).le (trial.pr_nonneg _)).1 high) N.cast_nonneg
  simp only [reaches, Law.pr_map, decide_eq_true_eq, Nat.ceil_le]
  refine (Law.pr_mono _ fun _ h => (not_le.1 h).le).trans
    ((Law.pr_le_le_of_ex_exp_le (neg_nonpos.2 (log_nonneg hz)) (subPoisson_trials _) _).trans (exp_le_exp.2 ?_))
  rw [exp_neg, exp_log pos]
  have cancel : N * (c * z) ^ 2 * z⁻¹ = N * c ^ 2 * z := by field_simp
  linarith [mul_le_mul_of_nonneg_right mean (sub_nonneg.2 (inv_le_one_of_one_le₀ hz)),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos pos) (mul_nonneg N.cast_nonneg (sq_nonneg c))]

end EarlyWarning.Search
