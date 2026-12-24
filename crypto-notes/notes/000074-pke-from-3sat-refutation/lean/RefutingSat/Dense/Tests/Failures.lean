import RefutingSat.Dense.Tests.Steps
import RefutingSat.Dense.Tests.TreeMoments

/-!
# In a random system, steps rarely fail (end of Lemma 10.5)

A step fails because `M` is a little too large, or because a tree begins or ends at a state with too many trees. By
symmetry, as many trees end at such states as begin there, and these are few since the number of trees is concentrated.
-/

noncomputable section
namespace RefutingSat.Dense.Trees
open Complexity Finset

variable {V J P I T : Type} [Fintype V] [Nonempty V] [Fintype I] [Fintype T] {W : Trees V J P I T} {M : ℕ} {μ ξ : ℝ}

/-- As many trees end at a state as begin there. -/
theorem Reversible.ex_next (h : W.Reversible) (H : P → Layer V J) (a : V) (F : (I → V) → ℝ) :
    ((unif _).ex fun S => ∑ t, indicator (W.Fits H a S t) * F (W.next H a S t)) =
      (unif _).ex fun S => W.count H a S * F S := by
  classical
  have by_end (S) (G : (I → V) → ℝ) :
      ∑ t, indicator (W.Fits H a S t) * G (W.next H a S t) = ∑ S', W.paths H a S S' * G S' := by
    simp only [paths, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by by_cases fits : W.Fits H a S t <;> simp [fits, indicator_eq]
  simp only [ex_unif, by_end]
  rw [sum_comm]
  refine congrArg (· / _) (sum_congr rfl fun S _ => ?_)
  rw [count, sum_mul, by_end S fun _ => F S]
  exact sum_congr rfl fun S' _ => by rw [h]

variable [NeZero M]

/-- Of the `μ` trees, we lose those that begin at a crowded state, and as many that end at one. -/
theorem failure_le (reversible : W.Reversible) (mean : W.HasMean μ) (H : P → Layer V J) (a : V) :
    ((unif _).ex fun S => (W.choice M H a S).pr (· = none)) ≤
      1 - (μ - 2 * (unif _).ex fun S => W.count H a S * indicator (¬W.count H a S ≤ M)) / M := by
  have each (S) : (W.choice M H a S).pr (· = none) ≤
      1 - (W.count H a S - W.count H a S * indicator (¬W.count H a S ≤ M) -
      ∑ t, indicator (W.Fits H a S t) * indicator (¬W.count H a (W.next H a S t) ≤ M)) / M := by
    rw [le_sub_comm, ← Law.pr_not, pr_choice _ _ _ (by simp)]
    refine div_le_div_of_nonneg_right ?_ M.cast_nonneg
    unfold Admissible
    generalize (W.count H a S ≤ M) = few
    rw [count, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun t _ => ?_
    generalize (W.count H a (W.next H a S t) ≤ M) = few'
    by_cases fits : W.Fits H a S t <;> by_cases h : few <;> by_cases h' : few' <;> simp [fits, h, h']
  refine (Law.ex_mono _ each).trans_eq ?_
  simp only [Law.ex_sub, Law.ex_div_const, Law.ex_const, mean H a]
  rw [reversible.ex_next H a fun S => indicator (¬W.count H a S ≤ M)]
  ring

/-- A number well above its mean is bounded by its squared deviation. -/
theorem excess_le {x m : ℝ} (μ_pos : 0 < μ) (ξ_pos : 0 < ξ) (ξ_le : ξ ≤ 1) (above : (1 + ξ) * μ ≤ m) :
    x * indicator (¬x ≤ m) ≤ 2 * (x - μ) ^ 2 / (ξ ^ 2 * μ) := by
  by_cases h : x ≤ m
  · simp only [h, not_true, indicator_false, mul_zero]
    positivity
  · simp only [h, not_false_iff, indicator_true, mul_one]
    have far : ξ * μ ≤ x - μ := by linarith
    have pos := mul_pos ξ_pos μ_pos
    have large : ξ * x ≤ 2 * (x - μ) := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul large far pos.le (by linarith)]

/-- If the number of trees has relative variance `ξ ^ 3`, then a step fails with probability at most `6 ξ`. -/
theorem ex_failure_le [Fintype J] [Finite P] (reversible : W.Reversible) (mean : W.HasMean μ)
    (concentrated : W.meanOfSquare ≤ μ ^ 2 * (1 + ξ ^ 3)) (μ_pos : 0 < μ) (ξ_pos : 0 < ξ) (ξ_le : ξ ≤ 1)
    (above : (1 + ξ) * μ ≤ M) (below : M ≤ (1 + 2 * ξ) * μ) : (unif _).ex (W.failure M) ≤ 6 * ξ := by
  have M_pos : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have each (H a) : ((unif _).ex fun S => (W.choice M H a S).pr (· = none)) ≤
      1 - (μ - 2 * (2 * (((unif _).ex fun S => W.count H a S ^ 2) - μ ^ 2) / (ξ ^ 2 * μ))) / M := by
    refine (failure_le reversible mean H a).trans (sub_le_sub_left (div_le_div_of_nonneg_right ?_ M_pos.le) _)
    have excess := (unif _).ex_mono fun S => excess_le (x := W.count H a S) μ_pos ξ_pos ξ_le above
    have variance := (unif _).variance_eq fun S => W.count H a S
    rw [Law.variance, mean H a] at variance
    rw [Law.ex_div_const, Law.ex_const_mul, variance] at excess
    linarith
  have square : ((unif (P → Layer V J)).ex fun H => (unif V).ex fun a => (unif (I → V)).ex fun S => W.count H a S ^ 2) =
      W.meanOfSquare := by
    rw [meanOfSquare, ex_unif_pair]
    exact Law.ex_congr _ fun H => Law.ex_comm ..
  have lost : 2 * (W.meanOfSquare - μ ^ 2) / (ξ ^ 2 * μ) ≤ 2 * ξ * μ := (div_le_iff₀ (by positivity)).2 (by linarith)
  refine (Law.ex_mono _ fun H => Law.ex_mono _ (each H)).trans ?_
  simp only [Law.ex_sub, Law.ex_div_const, Law.ex_const_mul, Law.ex_const, square]
  rw [sub_le_comm, le_div_iff₀ M_pos]
  nlinarith [mul_le_mul_of_nonneg_left above ξ_pos.le, mul_pos ξ_pos (mul_pos ξ_pos μ_pos)]

end RefutingSat.Dense.Trees
