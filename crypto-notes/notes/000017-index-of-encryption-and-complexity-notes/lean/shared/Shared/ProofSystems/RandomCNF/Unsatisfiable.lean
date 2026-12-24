import Shared.ProofSystems.RandomCNF.OneClause
/-!
# Random CNFs with enough clauses are unsatisfiable

The first moment method: each of the `2^n` assignments satisfies all `m` clauses with probability `(1 - 2^-k)^m`.
-/
namespace ProofSystems.RandomCNF
open Finset Filter Topology
variable {n k m : ℕ}

theorem prob_holds (hk : k ≤ n) (x : Fin n → Bool) : prob n k m (fun Φ => Φ.Holds x) = (1 - (1 / 2) ^ k) ^ m := by
  rw [← clauseProb_holds hk x]; exact prob_forall_mem _

/-- **The first moment bound.** -/
theorem prob_satisfiable_le (hk : k ≤ n) : prob n k m CNF.Satisfiable ≤ 2 ^ n * (1 - (1 / 2) ^ k) ^ m := by
  refine (prob_le_sum univ (fun x Φ => Φ.Holds x) fun _ ⟨x, h⟩ => ⟨x, mem_univ x, h⟩).trans ?_
  simp [prob_holds hk]

private theorem survive_nonneg (k : ℕ) : (0 : ℝ) ≤ 1 - (1 / 2) ^ k :=
  sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))

/-- With `2^k n` clauses, the formula is satisfiable with probability at most `(2/e)^n`. -/
theorem prob_satisfiable_le_of_two_pow_mul_le (hk : k ≤ n) (hm : 2 ^ k * n ≤ m) :
    prob n k m CNF.Satisfiable ≤ (2 / Real.exp 1) ^ n := by
  refine (prob_satisfiable_le hk).trans ?_
  have many : (n : ℝ) ≤ m * (1 / 2) ^ k := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]; exact_mod_cast hm
  rw [div_pow 2, Real.exp_one_pow, div_eq_mul_inv (2 ^ n), ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (1 - (1 / 2) ^ k : ℝ) ^ m ≤ Real.exp (-(1 / 2) ^ k) ^ m :=
        pow_le_pow_left₀ (survive_nonneg k) (Real.one_sub_le_exp_neg _) m
    _ ≤ Real.exp (-n) := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; linarith

/-- For any width `k n ≤ n`, a random CNF with at least `2^k n` clauses is unsatisfiable with probability `1 - o(1)`. -/
theorem tendsto_unsatisfiable {k m : ℕ → ℕ} (h : ∀ᶠ n in atTop, k n ≤ n ∧ 2 ^ k n * n ≤ m n) :
    Tendsto (fun n => prob n (k n) (m n) fun Φ => ¬Φ.Satisfiable) atTop (𝓝 1) := by
  have small : 2 / Real.exp 1 < 1 := by
    rw [div_lt_one (Real.exp_pos 1)]; linarith [Real.add_one_lt_exp (one_ne_zero)]
  refine tendsto_one_of_prob_not_le (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) small)
    (h.mono fun n hn => ⟨hn.1, ?_⟩)
  simpa only [not_not] using prob_satisfiable_le_of_two_pow_mul_le hn.1 hn.2

/-- For a fixed width, any density `Δ` with `2 (1 - 2^-k)^Δ < 1` is enough. -/
theorem tendsto_unsatisfiable_of_density {Δ : ℝ} (hΔ : 0 ≤ Δ) (dense : 2 * (1 - (1 / 2 : ℝ) ^ k) ^ Δ < 1) {m : ℕ → ℕ}
    (hm : ∀ᶠ n : ℕ in atTop, Δ * n ≤ m n) :
    Tendsto (fun n => prob n k (m n) fun Φ => ¬Φ.Satisfiable) atTop (𝓝 1) := by
  have nonneg := survive_nonneg k
  refine tendsto_one_of_prob_not_le (k := fun _ => k) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) dense)
    ((hm.and (eventually_ge_atTop k)).mono fun n hn => ⟨hn.2, ?_⟩)
  simp only [not_not]
  refine (prob_satisfiable_le hn.2).trans ?_
  rw [mul_pow, ← Real.rpow_natCast (_ ^ Δ), ← Real.rpow_mul nonneg, ← Real.rpow_natCast _ (m n)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' nonneg (sub_le_self _ (by positivity)) (by positivity) hn.1) (by positivity)

/-- A random 3-CNF with at least `5.2 n` clauses is unsatisfiable with probability `1 - o(1)`. -/
theorem tendsto_unsatisfiable_three {m : ℕ → ℕ} (hm : ∀ᶠ n : ℕ in atTop, (26 / 5 : ℝ) * n ≤ m n) :
    Tendsto (fun n => prob n 3 (m n) fun Φ => ¬Φ.Satisfiable) atTop (𝓝 1) := by
  refine tendsto_unsatisfiable_of_density (by norm_num) (lt_of_pow_lt_pow_left₀ 5 zero_le_one ?_) hm
  rw [mul_pow, ← Real.rpow_natCast (_ ^ (26 / 5 : ℝ)), ← Real.rpow_mul (survive_nonneg 3),
    show (26 / 5 : ℝ) * (5 : ℕ) = (26 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

end ProofSystems.RandomCNF
