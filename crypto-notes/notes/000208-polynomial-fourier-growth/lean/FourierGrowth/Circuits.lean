import FourierGrowth.Circuits.ProbabilisticPolynomials
import Shared.LinearAlgebra.Logb
/-!
# Theorem 1.2

By the theorem of Razborov and Smolensky (Fact 6.1, from the shared library), an AC⁰[p] circuit has a probabilistic
polynomial of degree (4p log s)^h with error 1/(4s). Proposition 6.3 turns this into a bound at every level.
-/
namespace FourierGrowth
open Cube Complexity Real

variable {ι : Type} {p s h : ℕ} {f : (ι → Bool) → Bool}

/-- **Fact 6.1.** -/
theorem razborov_smolensky [Fact p.Prime] {ε : ℝ} (hs : 1 ≤ s) (pos : 0 < ε) (small : ε < 1 / 2)
    (hf : InSizeDepth (.andOrMod p) f s h) : HasBooleanProbPolynomial p f (((p - 1) * ⌈logb 2 (s / ε)⌉₊) ^ h) ε := by
  have one : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  obtain ⟨μ, degree, error⟩ := hf.razborov_smolensky (t := ⌈logb 2 (s / ε)⌉₊)
    (Nat.ceil_pos.2 (logb_pos one_lt_two ((one_lt_div pos).2 (by linarith))))
  refine ⟨μ, degree, fun x => (error x).trans ?_⟩
  have enough : s / ε ≤ (p : ℝ) ^ ⌈logb 2 (s / ε)⌉₊ :=
    ((logb_le_iff_le_rpow one_lt_two (by positivity)).1 (Nat.le_ceil _)).trans
      (by rw [rpow_natCast]; exact pow_le_pow_left₀ zero_le_two two _)
  rw [div_le_iff₀ (by positivity)]
  rwa [div_le_iff₀' pos] at enough

/-- The case of error 1/(4s). -/
theorem exists_probPolynomial [Fact p.Prime] (hh : 1 ≤ h) (hs : 4 ≤ s) (hf : InSizeDepth (.andOrMod p) f s h) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ (p * (4 * logb 2 s)) ^ h ∧ HasBooleanProbPolynomial p f d (1 / (4 * s)) := by
  have four : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have log_ge : (2 : ℕ) ≤ logb 2 s := (le_logb_iff_pow_le one_lt_two (by positivity)).2 (by linarith)
  have tests : logb 2 (s / (1 / (4 * s))) = 2 * (1 + logb 2 s) := by
    rw [show (s / (1 / (4 * s)) : ℝ) = (2 * s) ^ 2 by field_simp; ring, logb_pow, logb_mul two_ne_zero (by positivity),
      logb_self_eq_one one_lt_two, Nat.cast_ofNat]
  have polynomial := razborov_smolensky (ε := 1 / (4 * s)) (by omega) (by positivity)
    (one_div_lt_one_div_of_lt two_pos (by linarith)) hf
  rw [tests] at polynomial
  push_cast at log_ge
  have two_le : 2 ≤ ⌈2 * (1 + logb 2 s)⌉₊ := (Nat.cast_le (α := ℝ)).1 (le_trans (by push_cast; linarith) (Nat.le_ceil _))
  have few : ⌈2 * (1 + logb 2 s)⌉₊ ≤ 4 * logb 2 s := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  refine ⟨_, (two_le_pred_mul two_le).trans (Nat.le_self_pow (by omega) _), ?_, polynomial⟩
  rw [Nat.cast_pow, Nat.cast_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul (Nat.cast_le.2 (p.sub_le 1)) few (Nat.cast_nonneg _) p.cast_nonneg) h

variable [Fintype ι]

/-- Theorem 1.2 for any finite set of variables. -/
theorem levelL1_circuit_le (hp : p.Prime) (hh : 1 ≤ h) (hs : max (Fintype.card ι) 4 ≤ s)
    (hf : InSizeDepth (.andOrMod p) f s h) {k : ℕ} (hk : 1 ≤ k) :
    levelL1 (zeroOne f) k ≤ ((25 * (p : ℝ) ^ 2 * logb 2 s) ^ (2 * h)) ^ k := by
  have := Fact.mk hp
  have two : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  obtain ⟨d, hd, degree, polynomial⟩ := exists_probPolynomial hh (le_of_max_le_right hs) hf
  have growth := levelL1_le_of_probPolynomial hd (by omega) (le_of_max_le_left hs) polynomial hk
  have base : 25 / 4 * p * d ≤ (25 * (p : ℝ) ^ 2 * logb 2 s) ^ h := by
    rw [show 25 * (p : ℝ) ^ 2 * logb 2 s = 25 / 4 * p * (p * (4 * logb 2 s)) by ring, mul_pow]
    exact mul_le_mul (le_self_pow₀ (by linarith) (by omega)) degree d.cast_nonneg (by positivity)
  calc levelL1 (zeroOne f) k ≤ 3 / 2 * (26 * ((p : ℝ) * d) ^ 2) ^ k := by linarith [levelL1_plusMinus f hk]
    _ ≤ (3 / 2 * (26 * ((p : ℝ) * d) ^ 2)) ^ k := by
        rw [mul_pow (3 / 2)]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    _ ≤ ((25 / 4 * p * d : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg ((p : ℝ) * d)]) k
    _ ≤ ((25 * (p : ℝ) ^ 2 * logb 2 s) ^ (2 * h)) ^ k := by
        rw [pow_mul']
        exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) base 2) k

/-- **Theorem 1.2.** -/
theorem circuit_growth : CircuitGrowth := fun p n s h f hp hh hs hf k hk => by
  rw [pow_mul]
  exact levelL1_circuit_le hp hh (by rwa [Fintype.card_fin]) hf hk

/-- Theorem 1.2 for (-1)^f and all its restrictions, which is the form that the applications need. -/
theorem circuit_growth_restrict {ι : Type} [Fintype ι] {p s h : ℕ} {f : (ι → Bool) → Bool} (hp : p.Prime) (hh : 1 ≤ h)
    (hs : max (Fintype.card ι) 4 ≤ s) (hf : InSizeDepth (.andOrMod p) f s h) (fixed : Restriction ι) (k : ℕ) :
    Cube.levelL1 (plusMinus (restrict f fixed)) k ≤ (2 * (25 * (p : ℝ) ^ 2 * logb 2 s) ^ (2 * h)) ^ k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa using levelL1_plusMinus_zero (restrict f fixed)
  · rw [levelL1_plusMinus _ hk, mul_pow 2]
    exact mul_le_mul (le_self_pow₀ one_le_two hk.ne') (levelL1_circuit_le hp hh hs (hf.restrict fixed) hk)
      (levelL1_nonneg _ _) (by positivity)

end FourierGrowth
