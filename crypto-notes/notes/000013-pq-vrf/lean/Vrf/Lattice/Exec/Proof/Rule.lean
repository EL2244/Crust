import Vrf.Lattice.Exec.Statement
import Mathlib.Analysis.Complex.ExponentialBounds
/-! # The rule of the walk on integers is precise -/
namespace Vrf.Lattice.Exec
open Finset

theorem taylor_eq (a : ℤ) {d : ℕ} (hd : 0 < d) (n : ℕ) (p : ℤ × ℤ) (hp : 0 < p.2) : 0 < (taylor a d n p).2 ∧
    ((taylor a d n p).1 : ℝ) / (taylor a d n p).2 =
      ∑ k ∈ range n, ((a : ℝ) / d) ^ k / k.factorial + ((a : ℝ) / d) ^ n / n.factorial * (p.1 / p.2) := by
  induction n generalizing p with
  | zero => simp [taylor, hp]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (p.2 * (d * (n + 1) : ℕ) + a * p.1, p.2 * (d * (n + 1) : ℕ)) (by positivity)
    refine ⟨h1, ?_⟩
    rw [taylor, h2, sum_range_succ, Nat.factorial_succ, pow_succ]
    generalize (a / d : ℝ) ^ n = y
    have : (0 : ℝ) < p.2 := by exact_mod_cast hp
    have : (0 : ℝ) < d := by exact_mod_cast hd
    push_cast; field_simp; ring
theorem exp_tail (x : ℝ) (m k : ℕ) (h : |x| ≤ m) :
    |Real.exp x - ∑ i ∈ range (3 * m + k + 1), x ^ i / i.factorial| ≤ 2⁻¹ ^ k := by
  set n := 3 * m + k + 1
  have hn : (n : ℝ) = 3 * m + k + 1 := by simp [n]
  have b := Complex.exp_bound' (x := x) (n := n) (by
    rw [Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]; push_cast
    have : (0 : ℝ) ≤ m := by positivity
    have : (0 : ℝ) ≤ k := by positivity
    linarith)
  have e : Complex.exp x - ∑ i ∈ range n, (x : ℂ) ^ i / i.factorial = (Real.exp x - ∑ i ∈ range n, x ^ i / i.factorial : ℝ) := by
    push_cast; rfl
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at b
  refine b.trans ?_
  have h1 : (2 * |x|) ^ n / n.factorial ≤ 8 ^ m := (Real.pow_div_factorial_le_exp _ (by positivity) n).trans <| by
    calc Real.exp (2 * |x|) ≤ Real.exp (m * 2) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 1 ^ 2) ^ m := by rw [Real.exp_nat_mul, ← Real.exp_nat_mul 1 2]; norm_num
      _ ≤ 8 ^ m := pow_le_pow_left₀ (by positivity) (by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]) m
  have h2 : (2 : ℝ) ^ n = 8 ^ m * 2 ^ k * 2 := by rw [pow_succ, pow_add, pow_mul]; norm_num
  rw [mul_pow, h2, mul_div_assoc] at h1
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  have : (0 : ℝ) < 8 ^ m := by positivity
  nlinarith
theorem fixedExp_close (k : ℕ) (a : ℤ) (d : ℕ) : |(fixedExp k a d : ℝ) - 2 ^ k * Real.exp (a / d)| ≤ 2 := by
  unfold fixedExp
  split_ifs with h0 h1
  · simp [h0]
  · have hd : (0 : ℝ) < d := by positivity
    have : (a : ℝ) / d ≤ -k := by rw [div_le_iff₀ hd]; exact_mod_cast h1.trans_eq (neg_mul ..).symm
    have h2 : 2 ^ k * Real.exp (a / d) ≤ 1 := calc
      _ ≤ Real.exp 1 ^ k * Real.exp (-k) := mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k)
        (Real.exp_le_exp.2 this) (by positivity) (by positivity)
      _ = 1 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
    rw [Int.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]; linarith
  · have hd : 0 < d := Nat.pos_of_ne_zero h0
    obtain ⟨h2, h3⟩ := taylor_eq a hd (3 * (a.natAbs / d + 1) + k) (1, 1) one_pos
    have h4 := exp_tail (a / d) (a.natAbs / d + 1) k (by
      rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity), ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast (Nat.lt_div_mul_add (a := a.natAbs) hd).le.trans_eq (Nat.succ_mul ..).symm)
    simp only [Int.cast_one, div_one, mul_one] at h3
    rw [sum_range_succ, ← h3] at h4
    generalize taylor a d _ _ = p at *
    have hp : (0 : ℝ) < p.2 := by exact_mod_cast h2
    have l : ((2 ^ k * p.1 / p.2 : ℤ) : ℝ) ≤ 2 ^ k * (p.1 / p.2) := by
      rw [← mul_div_assoc, le_div_iff₀ hp]; exact_mod_cast Int.ediv_mul_le _ h2.ne'
    have u : (2 : ℝ) ^ k * (p.1 / p.2) < (2 ^ k * p.1 / p.2 : ℤ) + 1 := by
      rw [← mul_div_assoc, div_lt_iff₀ hp]; exact_mod_cast Int.lt_ediv_add_one_mul_self _ h2
    have h5 : |2 ^ k * Real.exp (a / d) - 2 ^ k * ((p.1 : ℝ) / p.2)| ≤ 1 := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by rw [← mul_pow]; simp)
    rw [abs_le] at *
    constructor <;> linarith [h5.1, h5.2]
theorem series_close (P : Params) (k : ℕ) (N I ε : ℤ) :
    |(series k P.S N I ε : ℝ) - 2 ^ k * ∑ n ∈ range 24, (-1) ^ n * g P N I (ε * (n + 1))| ≤ 48 := by
  rw [series, Int.cast_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 2 fun n _ => ?_).trans (by norm_num))
  have := fixedExp_close k (-((ε * (n + 1)) ^ 2 * N + 2 * (ε * (n + 1)) * |I|)) (2 * P.S)
  rw [Int.cast_mul, Int.cast_pow, mul_left_comm ((2 : ℝ) ^ k), Int.cast_neg, Int.cast_one, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine le_of_eq_of_le ?_ this
  unfold g; push_cast; rfl
theorem scaled {k : ℕ} (hk : 8 ≤ k) {a x : ℝ} (h : |a - 2 ^ k * x| ≤ 48) : |a / 2 ^ k - x| ≤ 2⁻¹ ^ (k - 14) := by
  have e : a / 2 ^ k - x = (a - 2 ^ k * x) / 2 ^ k := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k), div_le_iff₀ (by positivity), inv_pow, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  have : (2 : ℝ) ^ (8 + (k - 14)) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at this
  have : (0 : ℝ) < 2 ^ (k - 14) := by positivity
  nlinarith

theorem rule_precise : RulePrecise := fun P hc N I u => by
  have hk : 8 ≤ 8 * P.coin := by omega
  have ha := series_close P (8 * P.coin) N I 1
  have hb := series_close P (8 * P.coin) N I (-1)
  simp only [one_mul, neg_one_mul] at ha hb
  have e : (256 : ℝ) ^ P.coin = 2 ^ (8 * P.coin) := by rw [pow_mul]; norm_num
  simp only [rule, e]
  generalize 8 * P.coin = k at *
  generalize series k P.S N I 1 = a at *
  generalize series k P.S N I (-1) = b at *
  have p : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨((u + u / 2 ^ P.logμ : ℕ) : ℤ) / 2 ^ k, a / 2 ^ k, ((if -N ≤ I ∧ I < N then b else 2 ^ k - a : ℤ) : ℝ) / 2 ^ k,
    scaled hk ?_, scaled hk ha, scaled hk ?_, ?_⟩
  · have q : (0 : ℝ) < 2 ^ P.logμ := by positivity
    have l : ((u / 2 ^ P.logμ : ℕ) : ℝ) ≤ u / 2 ^ P.logμ := Nat.cast_div_le.trans_eq (by simp)
    have r : (u : ℝ) / 2 ^ P.logμ < (u / 2 ^ P.logμ : ℕ) + 1 := by
      rw [div_lt_iff₀ q]; exact_mod_cast (Nat.lt_div_mul_add (by positivity)).trans_eq (Nat.succ_mul ..).symm
    have : 2 ^ k * (u * P.μ / 2 ^ k) = u + (u : ℝ) / 2 ^ P.logμ := by rw [Params.μ, inv_pow]; field_simp
    rw [this, Int.cast_natCast, Nat.cast_add, abs_le]
    constructor <;> linarith
  · unfold back
    split_ifs
    · exact hb
    · rw [abs_le] at *; push_cast; unfold away; constructor <;> linarith [ha.1, ha.2]
  · simp only [Step.of, ← add_div, div_lt_div_iff_of_pos_right p, ← Int.cast_add, Int.cast_lt]
end Vrf.Lattice.Exec
