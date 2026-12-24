import BranchingTimeSpace.Correlation
import BranchingTimeSpace.Parameters

/-!
# The lower bound (Theorem 1.2) and its asymptotic forms

Proposition 3.3 bounds the correlation of a program with any function in terms of `Δ`, and Lemma 3.1 bounds `Δ` for the
product. The parameters are the paper's.
-/

namespace BranchingTimeSpace

open Real

/-- Theorem 1.2 for a deterministic program. -/
theorem deterministic_bound {N : ℕ} [NeZero N] (β : FieldBasis N) {S : ℝ} (hS : 1 ≤ S) (large : 2 ^ 1000 ≤ 5 * N / S)
    {P : Program (Position N)} (runs : P.RunsIn (5 * N * logb 2 (5 * N / S) / 1000) S) :
    ((unif (Input N)).pr fun x => P.eval x = prodBit β x) ≤ 1 / 2 + exp (-(5 * N / S) ^ (1 / 3 : ℝ)) := by
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have S_pos : 0 < S := one_pos.trans_le hS
  obtain ⟨t, ht, ratio⟩ : ∃ t : ℝ, 32 ≤ t ∧ 5 * N / S = t ^ 200 := exists_root large
  clear large
  rw [ratio] at runs ⊢
  obtain ⟨r, m, one_le_r, one_le_m, many_segments, few_segments, many_flips, outweigh, sparse⟩ :=
    exists_segments_flips ht hS N_pos ratio
  obtain ⟨k, hk, k_pos, k_le, hp⟩ := exists_reads ht
  have proposition := correlationBound N P _ S k r m (prodBit β) runs one_le_r one_le_m
    (by rw [hk, div_le_iff₀ (by positivity)]; linarith)
  rw [hp] at proposition
  have set_aside := first_term_le ht many_segments k_pos k_le
  have traces := second_term_le ht many_flips outweigh (Δ_nonneg m (prodBit β)) ((productBias N β m).trans (by gcongr))
  have correlation : ((unif (Input N)).ex fun x => bitSign (prodBit β x + P.eval x)) =
      2 * ((unif (Input N)).pr fun x => P.eval x = prodBit β x) - 1 := by
    simp only [add_comm (prodBit β _), bitSign_add]
    linarith [(unif (Input N)).ex_bitSign_mul P.eval (prodBit β)]
  linarith [le_of_abs_le proposition, three_mul_exp_le ht]

/-- A randomized program is no better than the best of the programs that it draws. -/
theorem Randomized.success_le {ι : Type} [Finite ι] {R : Randomized ι} {f : (ι → Bit) → Bit} {c : ℝ}
    (h : ∀ P ∈ R.support, ((unif (ι → Bit)).pr fun x => P.eval x = f x) ≤ c) : R.success f ≤ c :=
  (Law.ex_comm ..).trans_le (Law.ex_le_const_support R h)

theorem mainTheorem : MainTheorem := fun _ _ β _ _ hS large runs =>
  Randomized.success_le fun P drawn => deterministic_bound β hS large (runs P drawn)

theorem tradeoff : Tradeoff := by
  intro ε hε
  obtain ⟨M, huge, cube⟩ : ∃ M : ℝ, 2 ^ 1000 ≤ M ∧ ε⁻¹ ^ (3 : ℝ) ≤ M := ⟨_, le_max_left .., le_max_right ..⟩
  have M_pos : 0 < M := lt_of_lt_of_le (by positivity) cube
  refine ⟨M⁻¹, inv_pos.2 M_pos, fun N _ β T S R hS small runs succeeds => not_lt.1 fun fast => ?_⟩
  have large : M ≤ 5 * N / S := (le_div_iff₀ (one_pos.trans_le hS)).2 ((le_inv_mul_iff₀ M_pos).1 small)
  have fails := mainTheorem N β S R hS (huge.trans large) fun P drawn => ⟨(runs P drawn).time.trans fast.le, (runs P drawn).space⟩
  clear huge
  have root : ε⁻¹ ≤ (5 * N / S) ^ (1 / 3 : ℝ) :=
    calc ε⁻¹ = (ε⁻¹ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by rw [← rpow_mul (by positivity)]; norm_num
      _ ≤ _ := rpow_le_rpow (by positivity) (cube.trans large) (by norm_num)
  generalize (5 * N / S) ^ (1 / 3 : ℝ) = y at root fails
  have : exp (-y) < ε := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos y) hε]
    linarith [add_one_le_exp y]
  linarith

theorem Randomized.Computes.le_success {ι : Type} [Finite ι] {R : Randomized ι} {f : (ι → Bit) → Bit} (h : R.Computes f) :
    1 / 2 + 1 / 6 ≤ R.success f :=
  le_trans (by norm_num) (Law.const_le_ex _ h)

theorem nLogN : NLogN := by
  obtain ⟨c, c_pos, bound⟩ := tradeoff (1 / 6) (by norm_num)
  refine ⟨1 / 100000, by norm_num, ⌈c⁻¹ ^ (100 : ℝ)⌉₊, ?_⟩
  intro N _ β T R n large runs computes
  have one_le_N : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (NeZero.pos N)
  have N_le : N ≤ n := by unfold n; linarith
  have n_pos : 0 < n := by linarith
  have ratio : n / n ^ (99 / 100 : ℝ) = n ^ (1 / 100 : ℝ) := by
    rw [div_eq_iff (by positivity), ← rpow_add n_pos]
    norm_num
  have small : c⁻¹ ≤ n / n ^ (99 / 100 : ℝ) :=
    calc c⁻¹ = (c⁻¹ ^ (100 : ℝ)) ^ (1 / 100 : ℝ) := by rw [← rpow_mul (by positivity)]; norm_num
      _ ≤ _ := ratio ▸ rpow_le_rpow (by positivity) ((Nat.ceil_le.1 large).trans N_le) (by norm_num)
  rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ c_pos] at small
  have slow : n * logb 2 (n / n ^ (99 / 100 : ℝ)) / 1000 ≤ T :=
    bound N β T _ R (one_le_rpow (by linarith) (by norm_num)) small runs computes.le_success
  rw [ratio, logb_rpow_eq_mul_logb_of_pos n_pos] at slow
  linarith

end BranchingTimeSpace
