import MirrorTheory.Greedy.Balance
/-!
# The surplus that is still to come

At each moment of the process, the surplus says how much better than loose points the remaining sets are expected to fit, on a
logarithmic scale. Up to a constant it is the function `V` in the proof of Theorem 6.3, and (4.2) bounds its first value.
-/
noncomputable section
open Finset Real

namespace MirrorTheory.Greedy
variable {Ω : Type} [DecidableEq Ω] (P : Greedy Ω) {i j : ℕ} {U B : Finset Ω}

/-- The mean of `∑ ln (a_i / b_i)` over the steps from `j` on, if `U` is covered before step `j`. -/
def surplus (j : ℕ) (U : Finset Ω) : ℝ := ∑ i ∈ Icc j P.k, ((P.run j U i).ex (fun U' => log (P.free i U')) - log (P.b i))

theorem surplus_end (hj : P.k < j) (U : Finset Ω) : P.surplus j U = 0 := by rw [surplus, Icc_eq_empty hj.not_ge, sum_empty]

theorem surplus_step (hj : j ≤ P.k) (hU : #U ≤ P.σ j) :
    P.b j * exp (P.surplus j U) = P.free j U * exp ((P.draw j U).ex fun B => P.surplus (j + 1) (U ∪ B)) := by
  have : P.surplus j U = log (P.free j U) - log (P.b j) + (P.draw j U).ex fun B => P.surplus (j + 1) (U ∪ B) := by
    rw [surplus, ← insert_Icc_add_one_left_eq_Icc hj, sum_insert (by simp)]
    simp only [surplus, Law.ex_sum, Law.ex_sub, Law.ex_const, run_self, Law.ex_pure]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [P.run_eq_bind (mem_Icc.1 hi).1, Law.ex_bind])
  rw [this, exp_add, exp_sub, exp_log (P.free_pos hj hU), exp_log (P.b_pos hj), ← mul_assoc, mul_div_cancel₀ _ (P.b_pos hj).ne']

theorem lipschitz_log_free (hi : i ≤ P.k) : Lipschitz (P.σ i) (fun _ => θ * (P.n i / P.N)) fun U => log (P.free i U) := by
  have free := P.lipschitz_free (σ := P.σ i) hi
  refine ⟨fun x => mul_nonneg (by norm_num) (free.nonneg x), fun U x hU => ?_⟩
  have slope {a b : ℝ} (ha : 15 / 16 ≤ a) (hb : 15 / 16 ≤ b) (h : a - b ≤ P.n i / P.N) : log a - log b ≤ θ * (P.n i / P.N) := by
    refine (log_sub_log_le (by linarith) (by linarith)).trans ((div_le_iff₀ (by linarith)).2 ?_)
    linarith [mul_le_mul_of_nonneg_left hb (free.nonneg x)]
  have old := P.free_ge hi hU.le
  have new := P.free_ge hi ((card_insert_le x U).trans hU)
  exact abs_sub_le_iff.2 ((abs_sub_le_iff.1 (free.add_point U x hU)).imp (slope new old) (slope old new))

variable [Fintype Ω]

theorem surplus_start : P.γ / 3 - 4 * P.s * P.m ≤ P.surplus 0 ∅ := by
  have first : (P.run 0 ∅ 0).ex (fun U => log (P.free 0 U)) - log (P.b 0) = 0 := by simp [free, b, Law.pr_pure]
  rw [surplus, ← insert_Icc_add_one_left_eq_Icc P.k.zero_le, sum_insert (by simp), first, zero_add, sum_sub_distrib]
  exact le_sub_iff_add_le'.2 P.balance

/-- The position of one set has a bounded effect on the surplus. -/
theorem surplus_near (hU : #U ≤ P.σ j) (hB : #B = P.n j) :
    |P.surplus (j + 1) (U ∪ B) - P.surplus (j + 1) U| ≤ 1.16 * θ * (P.n j * (∑ i ∈ Icc 1 P.k, (P.n i : ℝ)) / P.N) := by
  have := P.N_pos
  simp only [surplus, ← sum_sub_distrib, sub_sub_sub_cancel_right, mul_sum, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun i hi => ?_)
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left j.succ_pos) fun i _ _ => by positivity))
  obtain ⟨hj, hi⟩ := mem_Icc.1 hi
  refine ((P.lipschitz_run_const (P.lipschitz_log_free hi) hi hj).add_set (by rw [σ_succ]; omega)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, hB]
  ring

end MirrorTheory.Greedy
