import Mathlib
import Shared.LinearAlgebra.Sums

/-!
# Counting monomials (Lemma 5.2)

This is the standard proof of the upper bound on the number of partitions of an integer.
-/

noncomputable section

namespace Nechiporuk

open Finset Real

/-- The logarithm of the generating function of partitions, at exp(-a), is at most π² / 6a. -/
theorem sum_neg_log_one_sub_le {a : ℝ} (a0 : 0 < a) (s : Finset ℕ) (hs : ∀ d ∈ s, 1 ≤ d) :
    ∑ d ∈ s, -log (1 - exp (-a) ^ d) ≤ π ^ 2 / 6 / a := by
  set q := exp (-a) with hq
  have q0 : 0 < q := exp_pos _
  have small {d : ℕ} (hd : 1 ≤ d) : q ^ d < 1 := pow_lt_one₀ q0.le (exp_lt_one_iff.2 (by linarith)) (by omega)
  -- Expand the logarithm, and sum over `d` first.
  have inner (j : ℕ) : ∑ d ∈ s, (q ^ d) ^ (j + 1) / (j + 1) ≤ 1 / (j + 1 : ℝ) ^ 2 / a := by
    have less := small (d := j + 1) (by omega)
    have tangent : q ^ (j + 1) * ((j + 1) * a + 1) ≤ 1 :=
      calc _ ≤ q ^ (j + 1) * exp ((j + 1) * a) := by gcongr; exact add_one_le_exp _
        _ = 1 := by rw [hq, ← exp_nat_mul, ← exp_add]; simp
    calc _ = (∑ d ∈ s, (q ^ (j + 1)) ^ d) / (j + 1) := by simp only [sum_div, pow_right_comm q]
      _ ≤ 1 / ((j + 1) * a) / (j + 1) := by
        gcongr
        refine (sum_pow_le_pow_div_one_sub (by positivity) less hs).trans ?_
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        linarith
      _ = _ := by field_simp
  have basel : HasSum (fun j : ℕ => 1 / (j + 1 : ℝ) ^ 2) (π ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  refine hasSum_le inner (hasSum_sum fun d hd => hasSum_pow_div_log_of_abs_lt_one ?_) (basel.div_const a)
  exact (abs_of_pos (pow_pos q0 d)).trans_lt (small (hs d hd))

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The monomials of degree `n`, as vectors of exponents, when the indeterminate `s` has the degree `degree s ≥ 1`. -/
def exponents (degree : σ → ℕ) (n : ℕ) : Finset (σ → ℕ) :=
  {ξ ∈ Fintype.piFinset fun _ => range (n + 1) | ∑ s, ξ s * degree s = n}

theorem mem_exponents {degree : σ → ℕ} (pos : ∀ s, 1 ≤ degree s) {n : ℕ} {ξ : σ → ℕ} :
    ξ ∈ exponents degree n ↔ ∑ s, ξ s * degree s = n := by
  rw [exponents, mem_filter, and_iff_right_iff_imp, Fintype.mem_piFinset]
  rintro rfl s
  exact mem_range.2 <| Nat.lt_succ_of_le <| (Nat.le_mul_of_pos_right _ (pos s)).trans <|
    single_le_sum (f := fun s => ξ s * degree s) (fun _ _ => Nat.zero_le _) (mem_univ s)

/-- **Lemma 5.2.** If at most `H` indeterminates have any one degree, then there are at most exp(π H √(2r/3)) monomials of
degree `n = r H`. -/
theorem card_exponents_le {degree : σ → ℕ} {H n : ℕ} (pos : ∀ s, 1 ≤ degree s) (few : ∀ d, #{s | degree s = d} ≤ H)
    {r : ℝ} (r0 : 0 < r) (hn : n = r * H) : #(exponents degree n) ≤ exp (π * H * √(2 * r / 3)) := by
  obtain ⟨z, z0, hz, r_eq⟩ : ∃ z : ℝ, 0 < z ∧ √(2 * r / 3) = z ∧ r = 3 * z ^ 2 / 2 :=
    ⟨_, sqrt_pos.2 (by positivity), rfl, by rw [sq_sqrt (by positivity)]; ring⟩
  have := pi_pos
  set a := π / (3 * z) with ha
  have a0 : 0 < a := by positivity
  set q := exp (-a) with hq
  have q0 : 0 < q := exp_pos _
  have small {d : ℕ} (hd : 1 ≤ d) : q ^ d < 1 := pow_lt_one₀ q0.le (exp_lt_one_iff.2 (by linarith)) (by omega)
  have positive : ∀ d ∈ univ.image degree, 1 ≤ d := by simpa using pos
  have generating : #(exponents degree n) * q ^ n ≤ exp (H * (π ^ 2 / 6 / a)) :=
    calc _ = ∑ ξ ∈ exponents degree n, ∏ s, (q ^ degree s) ^ ξ s := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine sum_congr rfl fun ξ hξ => ?_
          simp only [← (mem_exponents pos).1 hξ, ← prod_pow_eq_pow_sum, pow_mul']
      _ ≤ ∏ s, ∑ i ∈ range (n + 1), (q ^ degree s) ^ i := by
          rw [prod_univ_sum]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => prod_nonneg fun _ _ => by positivity
      _ ≤ exp (∑ s, -log (1 - q ^ degree s)) := by
          rw [exp_sum]
          refine Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) fun s _ => ?_
          rw [exp_neg, exp_log (sub_pos.2 (small (pos s)))]
          simpa using sum_pow_le_pow_div_one_sub (m := 0) (s := range (n + 1)) (by positivity) (small (pos s)) (by simp)
      _ ≤ exp (H * ∑ d ∈ univ.image degree, -log (1 - q ^ d)) := by
          rw [exp_le_exp, sum_comp (fun d => -log (1 - q ^ d)), mul_sum]
          refine sum_le_sum fun d hd => ?_
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast few d) <| neg_nonneg.2 <|
            log_nonpos (sub_pos.2 (small (positive d hd))).le (sub_le_self _ (by positivity))
      _ ≤ _ := by gcongr; exact sum_neg_log_one_sub_le a0 _ positive
  refine ((le_div_iff₀ (by positivity)).2 generating).trans_eq ?_
  rw [hq, ← exp_nat_mul, ← exp_sub, hz, hn, r_eq, ha]
  congr 1
  field_simp
  ring

end Nechiporuk
