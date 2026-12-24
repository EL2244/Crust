import Vrf.Vole.Statement.Trials
import Vrf.Vole.Proof.CompleteFigures
/-! # Completeness at every parameter set: the proofs -/
namespace Vrf.Vole
open Classical Common

theorem pow_le_of_rate {p : ℝ} {s n : ℕ} (h : s * 0.6932 ≤ n * p) (h1 : p ≤ 1) : (1 - p) ^ n ≤ 1 / 2 ^ s := by
  have l2 := Real.log_two_lt_d9
  calc (1 - p) ^ n ≤ Real.exp (-p) ^ n := pow_le_pow_left₀ (sub_nonneg.2 h1) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp (n * -p) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(s * Real.log 2)) := Real.exp_le_exp.2 (by nlinarith [s.cast_nonneg (α := ℝ)])
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div]
theorem Trials.rate {b d s : ℕ} (h : Trials b d s) : 2 ^ 34 ≤ 2 ^ (b - 64) / d ∧ 2 ^ (b - 64) / d ≤ 2 ^ 64 ∧
    25 * s * 2 ^ 32 ≤ 36 * (2 ^ (b - 64) / d + 1) := by
  obtain ⟨lo, hi, d0, d1, k⟩ := h
  refine ⟨(Nat.div_le_div (Nat.pow_le_pow_right two_pos (by omega : 40 ≤ b - 64)) d1 d0.ne' : 2 ^ 40 / 64 ≤ _),
    (Nat.div_le_self ..).trans (Nat.pow_le_pow_right two_pos (by omega)), Nat.le_of_mul_le_mul_right ?_ (?_ : 0 < d * 2 ^ (128 - b))⟩
  swap; · positivity
  have e : 2 ^ (b - 64) * 2 ^ (128 - b) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  have := Nat.mul_le_mul_right (2 ^ (128 - b)) (Nat.lt_div_mul_add (a := 2 ^ (b - 64)) d0).le
  rw [e] at this
  nlinarith
theorem trialFigures : TrialFigures := fun b d s h => by
  obtain ⟨lo, hi, k⟩ := h.rate
  have big : (2 : ℝ) ^ 104 ≤ 2 ^ b := pow_le_pow_right₀ one_le_two h.1
  have s0 : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ 104 := one_div_le_one_div_of_le (by positivity) big
  have s1 : (0 : ℝ) ≤ 1 / 2 ^ b := by positivity
  have both : (1 - ((2 ^ (b - 64) / d : ℕ) : ℝ) / 2 ^ 64 * (1 - 1 / 2 ^ b)) ^ 2 ^ 32 ≤ 1 / 2 ^ s ∧
      (1 - ((2 ^ (b - 64) / d * 2 ^ 64 - 2 ^ 32 : ℕ) : ℝ) / 2 ^ 128 * (1 - 1 / 2 ^ b)) ^ 2 ^ 32 ≤ 1 / 2 ^ s := by
    generalize 2 ^ (b - 64) / d = n at lo hi k
    generalize (1 : ℝ) / 2 ^ b = x at s0 s1
    have lo' : (2 : ℝ) ^ 34 ≤ n := by exact_mod_cast lo
    have hi' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hi
    have k' : (25 * s * 2 ^ 32 : ℝ) ≤ 36 * (n + 1) := by exact_mod_cast k
    have nx : (n : ℝ) * x ≤ 1 := by nlinarith
    rw [Nat.cast_sub (by omega)]
    push_cast
    constructor <;> apply pow_le_of_rate <;> push_cast <;> nlinarith [mul_nonneg n.cast_nonneg s1]
  refine ⟨fun G z q hc h1 h2 h3 => ?_, fun P hc ht => ?_⟩
  · have e : Nat.card {c : G.Chal // c ≠ 0 ∧ True} = 2 ^ b - 1 := by
      simp only [and_true]
      rw [← hc, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [stall, valid, e, hc, h1, h2, h3, min_eq_left hi, Nat.cast_sub Nat.one_le_two_pow, div_eq_mul_one_div _ ((2 : ℝ) ^ s)]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [sub_div, div_self (by positivity)]
    exact mul_le_mul_of_nonneg_left both.1 (by positivity)
  · rw [hc, ht, Nat.cast_pow 2 b, Nat.cast_ofNat, div_eq_mul_one_div _ ((2 : ℝ) ^ s)]
    exact mul_le_mul_of_nonneg_left both.2 (by positivity)
theorem trialSets : TrialSets := ⟨by decide, fun _ _ a b c d e => ⟨a, b, c, d, by omega⟩⟩
end Vrf.Vole
