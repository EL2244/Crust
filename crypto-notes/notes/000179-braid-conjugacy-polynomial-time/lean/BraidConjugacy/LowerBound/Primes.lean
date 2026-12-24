import Shared.Algebra.Primes.Bertrand

/-!
# Primes with a small sum and a large product

By Chebyshev's estimate there are about `m / log m` primes between `m` and `2 m`. For `m` near `√(n log n)` their sum is
at most `n / 2`, and their product is exponential in `m`.
-/

noncomputable section

namespace BraidConjugacy

open Finset

/-- **Odd primes whose sum is at most `n / 2` can have a product of `exp(Ω(√(n log n)))`.** -/
theorem exists_primes_of_large_product {n : ℕ} (large : 2 ^ 25 ≤ n) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2 < p) ∧ 3 ≤ #S ∧ 2 * ∑ p ∈ S, p ≤ n ∧
      Real.exp (1 / 80 * √(n * Real.log n)) ≤ (∏ p ∈ S, p : ℕ) := by
  -- Choose `j` so that `2 ^ j` is about `√(n log n)`.
  obtain ⟨j, hj, fits, next⟩ :
      ∃ j, 12 ≤ j ∧ 2 * (2 ^ j * 2 ^ j) ≤ j * n ∧ (j + 1) * n < 2 * (2 ^ (j + 1) * 2 ^ (j + 1)) := by
    by_contra! step
    have all (j : ℕ) (hj : 12 ≤ j) : 2 * (2 ^ j * 2 ^ j) ≤ j * n := by
      induction j, hj using Nat.le_induction with
      | base => omega
      | succ j hj ih => exact step j hj ih
    have := all n (by omega)
    have := Nat.mul_lt_mul'' (Nat.lt_two_pow_self (n := n)) (Nat.lt_two_pow_self (n := n))
    omega
  have big : 2 ^ 12 ≤ 2 ^ j := Nat.pow_le_pow_right Nat.two_pos hj
  have linear : 3 * (3 * (j + 1)) ≤ 2 ^ j := by
    clear fits next big
    induction j, hj using Nat.le_induction <;> omega
  -- Take `2 ^ j / (3 (j + 1))` primes between `2 ^ j` and `2 ^ (j + 1)`.
  have chebyshev := Nat.two_pow_le_pow_card_primes_Ioc (n := 2 ^ j) (by omega)
  rw [← pow_succ', ← pow_mul, Nat.pow_le_pow_iff_right Nat.one_lt_two] at chebyshev
  obtain ⟨S, subset, card⟩ := exists_subset_card_eq (s := {p ∈ Ioc (2 ^ j) (2 ^ (j + 1)) | p.Prime})
    (n := 2 ^ j / (3 * (j + 1))) (Nat.div_le_of_le_mul (chebyshev.trans_eq (by ring)))
  have mem (p : ℕ) (h : p ∈ S) : (2 ^ j < p ∧ p ≤ 2 ^ (j + 1)) ∧ p.Prime := by simpa using subset h
  have three : 3 ≤ #S := card ▸ (Nat.le_div_iff_mul_le (by omega)).2 linear
  have few : #S * (3 * (j + 1)) ≤ 2 ^ j := card ▸ Nat.div_mul_le_self ..
  have many : 2 ^ j < 3 * (j + 1) * (#S + 1) := card ▸ Nat.lt_mul_div_succ _ (by omega)
  refine ⟨S, fun p h => ⟨(mem p h).2, by have := (mem p h).1; omega⟩, three, ?_, ?_⟩
  · have sum := sum_le_sum fun p h => (mem p h).1.2
    rw [sum_const, smul_eq_mul, pow_succ] at sum
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 3 * (j + 1) by omega)
    nlinarith [Nat.mul_le_mul_left (j + 1) sum, Nat.mul_le_mul_left (2 ^ j) few]
  -- Their product is at least `2 ^ (j * #S)`, and this exponent is at least `√(n log n) / 40`.
  have log : Real.log n ≤ 3 * (j + 1) := by
    have le : n ≤ 2 ^ (3 * (j + 1)) := by
      rw [pow_mul', pow_three]
      exact ((Nat.le_mul_of_pos_left n j.succ_pos).trans next.le).trans (Nat.mul_le_mul_right _ (by omega))
    calc Real.log n ≤ Real.log (2 ^ (3 * (j + 1))) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast le)
      _ = 3 * (j + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos two_pos])
  have root : √(n * Real.log n) ≤ (40 * (j * #S) : ℕ) := by
    have le : 2 ^ j ≤ 8 * (j * #S) := by nlinarith
    have square : n * (3 * (j + 1)) ≤ (40 * (j * #S)) ^ 2 := by rw [pow_succ] at next; nlinarith [Nat.mul_le_mul le le]
    exact Real.sqrt_le_iff.2
      ⟨by positivity, (mul_le_mul_of_nonneg_left log (by positivity)).trans (by exact_mod_cast square)⟩
  have product : 2 ^ (j * #S) ≤ ∏ p ∈ S, p := by
    rw [pow_mul]
    exact pow_card_le_prod _ _ _ fun p h => (mem p h).1.1.le
  have half : Real.exp (1 / 2) ≤ 2 := (Real.le_log_iff_exp_le two_pos).1 (by linarith [Real.log_two_gt_d9])
  calc _ ≤ Real.exp ((j * #S : ℕ) * (1 / 2)) := Real.exp_le_exp.2 (by push_cast at root ⊢; linarith)
    _ ≤ 2 ^ (j * #S) := by rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le half _
    _ ≤ _ := by exact_mod_cast product

/-- A polynomial in `n` and `exp(c √(n log n))` changes only the constant `c`. -/
theorem exists_pow_lt_exp (e : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ℓ : ℕ, ℓ ≤ Real.exp (c * √(n * Real.log n)) →
    (((5 * n + ℓ + 2) ^ e : ℕ) : ℝ) < Real.exp (1 / 80 * √(n * Real.log n)) := by
  obtain ⟨c, pos, hc⟩ : ∃ c : ℝ, 0 < c ∧ (2 * e + 1) * (4 * c) = 1 / 80 :=
    ⟨1 / (320 * (2 * e + 1)), by positivity, by field_simp; norm_num⟩
  obtain ⟨n₀, large⟩ := exists_nat_gt (max (Real.exp 1) (7 / c ^ 4))
  refine ⟨4 * c, by positivity, n₀, fun n hn ℓ short => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_lt_iff.1 (large.trans_le (Nat.cast_le.2 hn))
  have two : (2 : ℝ) ≤ n := by linarith [Real.add_one_le_exp 1]
  have log : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith)).2 h₁.le
  have square : (n : ℝ) ≤ √(n * Real.log n) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; nlinarith
  have positive : 0 < √(n * Real.log n) := Real.sqrt_pos.2 (by nlinarith)
  generalize √(n * Real.log n) = X at *
  have dominates : 7 * n ≤ Real.exp (4 * c * X) :=
    calc (7 : ℝ) * n ≤ c ^ 4 * n ^ 2 := by rw [div_lt_iff₀ (by positivity)] at h₂; nlinarith
      _ ≤ c ^ 4 * (X ^ 2) ^ 2 := by gcongr
      _ = (c * X) ^ 4 := by ring
      _ ≤ Real.exp (c * X) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c * X)]) _
      _ = _ := by rw [← Real.exp_nat_mul, mul_assoc]; norm_num
  push_cast
  calc ((5 : ℝ) * n + ℓ + 2) ^ e ≤ (Real.exp (4 * c * X) ^ 2) ^ e := pow_le_pow_left₀ (by positivity) (by nlinarith) _
    _ < _ := by
      rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_lt_exp, ← hc]
      push_cast
      nlinarith [mul_pos pos positive]

end BraidConjugacy
