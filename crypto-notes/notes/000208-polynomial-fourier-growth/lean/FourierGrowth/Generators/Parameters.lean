import FourierGrowth.Generators.Algorithm
/-!
# The generator of Chattopadhyay, Hatami, Hosseini and Lovett

We choose the parameters of the walk for `n` bits, Fourier growth `b^k` and error 2^(-m), and obtain the theorem that
the paper quotes in Section 6.2: `polarizingWalk_fools` and `polarizingWalk_seedLength`. The constants are generous.
-/
noncomputable section
namespace FourierGrowth.Generators
open Complexity Real

/-- The number of steps, O(b² log(n/ε)). -/
def steps (n b m : ℕ) : ℕ := 128 * b ^ 2 * (Nat.clog 2 n + m)

/-- The number of bits in the parities that a step has to fool, O(log log n + log(b/ε)). -/
def width (n b m : ℕ) : ℕ := (Nat.clog 2 (Nat.clog 2 n) + Nat.clog 2 b + m) * 13

variable (F : Fields) {n b m : ℕ}

/-- The generator. Its second parameter is the base `b` of the Fourier growth. -/
def polarizingWalk : Generator where
  seedLength n b m := steps n b m * 4 * fieldDegree (width n b m * 5)
  output n b m seed := runWalk F n (4 * b) (steps n b m) (width n b m) (width n b m * 5) seed
  seedLength_polyTime := by polytime [polyTime_fieldDegree]
  output_polyTime := by polytime [polyTime_runWalk F]

/-! ## The error -/

/-- The field is large enough. -/
theorem field_large (hm : 1 ≤ m) :
    (width n b m * width n b m * Nat.clog 2 n + width n b m) * 2 ^ width n b m ≤ 2 ^ (width n b m * 5) := by
  have digits : Nat.clog 2 n ≤ 2 ^ width n b m := (Nat.clog_le_iff_le_pow one_lt_two).1 (by unfold width; omega)
  have two : 2 ^ 1 ≤ 2 ^ width n b m := Nat.pow_le_pow_right two_pos (by unfold width; omega)
  have self : width n b m ≤ 2 ^ width n b m := Nat.lt_two_pow_self.le
  rw [pow_mul]
  generalize 2 ^ width n b m = q at *
  have cube : width n b m ≤ q ^ 3 := self.trans (Nat.le_self_pow (by norm_num) q)
  calc _ ≤ (q * q * q + q ^ 3) * q := by gcongr
    _ = 2 ^ 1 * q ^ 4 := by ring
    _ ≤ q * q ^ 4 := Nat.mul_le_mul_right _ two
    _ = _ := by ring

/-- The errors of all steps add up to at most ε/2. -/
theorem walking_error (hm : 1 ≤ m) : (steps n b m : ℝ) / 2 ^ width n b m ≤ 1 / 2 ^ m / 2 := by
  suffices steps n b m * (2 ^ m * 2) ≤ 2 ^ width n b m by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast this
  rw [width, pow_mul]
  generalize h : Nat.clog 2 (Nat.clog 2 n) + Nat.clog 2 b + m = l
  have digits : Nat.clog 2 n ≤ 2 ^ l := (Nat.clog_le_iff_le_pow one_lt_two).1 (by omega)
  have base : b ≤ 2 ^ l := (Nat.clog_le_iff_le_pow one_lt_two).1 (by omega)
  have error : 2 ^ m ≤ 2 ^ l := Nat.pow_le_pow_right two_pos (by omega)
  have := m.lt_two_pow_self
  generalize 2 ^ l = q at *
  calc _ ≤ 128 * q ^ 2 * (q + q) * (q * 2) := by unfold steps; gcongr; omega
    _ = 2 ^ 9 * q ^ 4 := by ring
    _ ≤ q ^ 9 * q ^ 4 := by gcongr; omega
    _ = _ := by ring

/-- Every 128 b² steps halve the distance from the boundary, so the error of rounding is at most ε/2. -/
theorem rounding_error (hb : 1 ≤ b) :
    n * (1 - (1 / (4 * b : ℕ) : ℝ) ^ 2 / 8) ^ steps n b m / 2 ≤ 1 / 2 ^ m / 2 := by
  have one : (1 : ℝ) ≤ b := Nat.one_le_cast.2 hb
  have rate : (1 / (4 * b : ℕ) : ℝ) ^ 2 / 8 = 1 / (128 * b ^ 2 : ℕ) := by push_cast; field_simp; ring
  have long : (1 : ℝ) ≤ (128 * b ^ 2 : ℕ) := by push_cast; linarith [one_le_pow₀ (n := 2) one]
  have halves : (1 - 1 / (128 * b ^ 2 : ℕ) : ℝ) ^ (128 * b ^ 2) ≤ 1 / 2 :=
    (one_sub_div_pow_le_exp_neg long).trans exp_neg_one_lt_half.le
  have nonneg : (0 : ℝ) ≤ (1 - 1 / (128 * b ^ 2 : ℕ)) ^ (128 * b ^ 2) :=
    pow_nonneg (sub_nonneg.2 ((div_le_one (by linarith)).2 long)) _
  have digits : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog one_lt_two n
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  rw [rate, steps, pow_mul]
  calc _ ≤ (2 : ℝ) ^ Nat.clog 2 n * (1 / 2) ^ (Nat.clog 2 n + m) :=
        mul_le_mul digits (pow_le_pow_left₀ nonneg halves _) (pow_nonneg nonneg _) (by positivity)
    _ = _ := by rw [one_div_pow, pow_add]; field_simp

/-- **The generator fools every function whose restrictions have L_{1,k} ≤ b^k**, with error 2^(-m). -/
theorem polarizingWalk_fools (hb : 1 ≤ b) (hm : 1 ≤ m) {f : (Fin n → Bool) → Bool} (growth : HasGrowth f b) :
    Fools ((polarizingWalk F).outputLaw n b m) f (1 / 2 ^ m) := by
  have one : (1 : ℝ) ≤ b := Nat.one_le_cast.2 hb
  obtain ⟨X, hX, runs⟩ := law_runWalk F (B := 4 * b) (steps n b m) (by omega) (field_large (n := n) (b := b) hm)
  have fools := walk_fools (p := 1 / (4 * b : ℕ)) hX growth (by positivity)
    ((div_le_one (by positivity)).2 (by push_cast; linarith)) (by push_cast; field_simp) (steps n b m)
  rw [← runs, Fintype.card_fin] at fools
  exact le_trans fools ((add_le_add (walking_error hm) (rounding_error hb)).trans_eq (add_halves _))

/-! ## The seed -/

/-- **The seed has length O(b² log(n/ε) (log log n + log(b/ε))).** -/
theorem polarizingWalk_seedLength : ∃ C > (0 : ℝ), ∀ n b m : ℕ, 2 ≤ n → 1 ≤ b → 1 ≤ m →
    (polarizingWalk F).seedLength n b m ≤ C * (b : ℝ) ^ 2 * (logb 2 n + m) * (logb 2 (logb 2 n) + logb 2 b + m) := by
  refine ⟨128 * 2 * 4 * 6 * 4 * 13 * 5, by norm_num, fun n b m hn hb hm => ?_⟩
  have one : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have log_n : 1 ≤ logb 2 n := one_le_logb one_lt_two (by exact_mod_cast hn)
  have digits := clog_two_lt_logb_add_one n
  have log_digits : logb 2 (Nat.clog 2 n) ≤ 1 + logb 2 (logb 2 n) :=
    calc _ ≤ logb 2 (2 * logb 2 n) := logb_le_logb_of_le one_lt_two (by linarith [logb_le_clog_two n]) (by linarith)
      _ = _ := by rw [logb_mul two_ne_zero (by linarith), logb_self_eq_one one_lt_two]
  calc _ ≤ ((steps n b m * 4 * (6 * (width n b m * 5)) : ℕ) : ℝ) :=
        Nat.cast_le.2 (Nat.mul_le_mul_left _ (fieldDegree_le (by unfold width; omega)))
    _ ≤ 128 * (b : ℝ) ^ 2 * (2 * (logb 2 n + m)) * 4 * (6 * (4 * (logb 2 (logb 2 n) + logb 2 b + m) * 13 * 5)) := by
        push_cast [steps, width]
        gcongr _ * ?_ * _ * (_ * (?_ * _ * _))
        · linarith
        · linarith [clog_two_lt_logb_add_one b, clog_two_lt_logb_add_one (Nat.clog 2 n),
            logb_nonneg one_lt_two log_n, logb_nonneg one_lt_two (Nat.one_le_cast.2 hb)]
    _ = _ := by ring

end FourierGrowth.Generators
