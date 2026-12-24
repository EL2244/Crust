import EquivalenceEncryption.Definitions.Scheme
import EquivalenceEncryption.Background.Codes
import Shared.Probability.Fourier.Abelian

/-! # The noise (Lemma 8.1)

The weight `χ y` is the squared modulus of the Fourier transform of a sine window on `1, …, B`. So the Fourier transform of `χ` is
the correlation of that window with a shifted copy of itself. It is exactly zero once the shift is `B` or more. -/

noncomputable section
namespace EquivalenceEncryption
open Finset Real ComplexConjugate
open ZMod (stdAddChar)
variable {p : OddPrime} {B : ℕ}

/-! ## The character `y ↦ ωʸ` -/

theorem re_stdAddChar_intCast (a : ℤ) : (stdAddChar (a : 𝔽 p)).re = cos (2 * π * a / p.val) := by
  rw [ZMod.stdAddChar_coe, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

theorem re_stdAddChar (y : 𝔽 p) : (stdAddChar y).re = cos (2 * π * y.val / p.val) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using re_stdAddChar_intCast (p := p) y.val

/-! ## The window -/

/-- Half a period of the sine, which is positive on `1, …, B`. -/
def window (B b : ℕ) : ℝ := sin (b * (π / (B + 1)))

theorem sum_sin_sq (θ : ℝ) (m : ℕ) :
    2 * sin θ * ∑ b ∈ Icc 1 m, sin (b * θ) ^ 2 = (m + 1) * sin θ - sin ((m + 1) * θ) * cos (m * θ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih, show (m : ℝ) * θ = (m + 1) * θ - θ by ring, Nat.cast_succ,
      add_one_mul (m + 1 : ℝ) θ, cos_sub, sin_add]
    linear_combination sin θ * sin_sq_add_cos_sq ((m + 1) * θ)

theorem sum_sin_mul_sin (θ : ℝ) (m : ℕ) : ∑ b ∈ Icc 1 m, sin (b * θ) * sin ((b + 1) * θ) =
    cos θ * ∑ b ∈ Icc 1 m, sin (b * θ) ^ 2 + sin (m * θ) * sin ((m + 1) * θ) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih, show (m : ℝ) * θ = (m + 1) * θ - θ by ring,
      Nat.cast_succ, add_one_mul (m + 1 : ℝ) θ, sin_sub, sin_add]
    ring

theorem sin_at_end (B : ℕ) : sin ((B + 1) * (π / (B + 1))) = 0 := by rw [mul_div_cancel₀ _ (by positivity), sin_pi]

theorem sum_window_sq (pos : 0 < B) : ∑ b ∈ Icc 1 B, window B b ^ 2 = (B + 1) / 2 := by
  have sin_pos : 0 < sin (π / (B + 1)) := sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos (by simpa))
  have sum := sum_sin_sq (π / (B + 1)) B
  rw [sin_at_end] at sum
  exact mul_left_cancel₀ sin_pos.ne' (by unfold window; linarith)

theorem sum_window_mul_next (pos : 0 < B) : ∑ b ∈ Icc 1 B, window B b * window B (b + 1) = cos (π / (B + 1)) * ((B + 1) / 2) := by
  simpa [window, sin_at_end, ← sum_window_sq pos] using sum_sin_mul_sin (π / (B + 1)) B

/-! ## The weights -/

theorem χ_eq (B : ℕ) (y : 𝔽 p) :
    χ B y = 2 / (p.val * (B + 1)) * ‖∑ b ∈ Icc 1 B, (window B b : ℂ) * stdAddChar (b * y : 𝔽 p)‖ ^ 2 := by
  have angle (b : ℕ) : π * b / (B + 1) = b * (π / (B + 1)) := by ring
  simp only [χ, window, angle]

theorem χ_neg (B : ℕ) (y : 𝔽 p) : χ B (-y) = χ B y := by
  rw [χ_eq, χ_eq, ← Complex.norm_conj]
  simp only [map_sum, map_mul, Complex.conj_ofReal, mul_neg, AddChar.map_neg_eq_conj, Complex.conj_conj]

/-- By the Cauchy–Schwarz inequality. -/
theorem χ_le (B : ℕ) (y : 𝔽 p) : χ B y ≤ B / p.val := by
  obtain rfl | pos := B.eq_zero_or_pos
  · simp [χ]
  have p_pos : (0 : ℝ) < p.val := Nat.cast_pos.2 p.prime.pos
  have square : ‖∑ b ∈ Icc 1 B, (window B b : ℂ) * stdAddChar (b * y : 𝔽 p)‖ ^ 2 ≤ (B + 1) / 2 * B := calc
    _ ≤ (∑ b ∈ Icc 1 B, |window B b| * 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (by simp)) 2
    _ ≤ (∑ b ∈ Icc 1 B, |window B b| ^ 2) * ∑ _b ∈ Icc 1 B, 1 ^ 2 := sum_mul_sq_le_sq_mul_sq ..
    _ = _ := by simp [sum_window_sq pos]
  rw [χ_eq]
  exact (mul_le_mul_of_nonneg_left square (by positivity)).trans_eq (by field_simp)

/-! ## The Fourier transform -/

/-- The correlation of the window with its shift by `a`. This is the Fourier transform of `χ`: the bias of `a` times the noise. -/
def noiseBias (B : ℕ) (a : 𝔽 p) : ℝ :=
  2 / (B + 1) * ∑ b ∈ Icc 1 B, ∑ c ∈ Icc 1 B, if (b : 𝔽 p) + a = c then window B b * window B c else 0

theorem sum_χ_mul_stdAddChar (B : ℕ) (a : 𝔽 p) : ∑ y, χ B y * stdAddChar (a * y) = (noiseBias B a : ℂ) := by
  have p_ne : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.prime.ne_zero
  have expand (y : 𝔽 p) : χ B y * stdAddChar (a * y) = ∑ b ∈ Icc 1 B, ∑ c ∈ Icc 1 B,
      2 / (p.val * (B + 1)) * (window B b * window B c : ℂ) * stdAddChar (y * (b + a - c) : 𝔽 p) := by
    rw [χ_eq]
    push_cast
    rw [← Complex.mul_conj', map_sum, sum_mul_sum]
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    rw [show y * (b + a - c) = b * y + a * y - c * y by ring, AddChar.map_sub_eq_mul_conj, AddChar.map_add_eq_mul,
      map_mul conj, Complex.conj_ofReal]
    ring
  simp only [expand, noiseBias, mul_sum, Complex.ofReal_sum]
  refine sum_comm.trans (sum_congr rfl fun b _ => sum_comm.trans (sum_congr rfl fun c _ => ?_))
  rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card]
  simp only [sub_eq_zero]
  split_ifs
  · push_cast
    field_simp
  · simp

/-- The noise has no frequencies outside `(-B, B)`. -/
theorem small_of_noiseBias_ne_zero {a : 𝔽 p} (h : noiseBias B a ≠ 0) : ∃ x : ℤ, |x| < B ∧ a = x := by
  obtain ⟨b, hb, h⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  obtain ⟨c, hc, h⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [mem_Icc] at hb hc
  exact ⟨c - b, abs_lt.2 (by omega), by simp [← (ite_ne_right_iff.1 h).1]⟩

theorem noiseBias_neg (B : ℕ) (a : 𝔽 p) : noiseBias B (-a) = noiseBias B a := by
  rw [noiseBias, sum_comm]
  exact congrArg _ (sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    if_congr (add_neg_eq_iff_eq_add.trans eq_comm) (mul_comm ..) rfl)

/-- A shift by 0 or 1 does not wrap around. -/
theorem noiseBias_natCast (pos : 0 < B) (small : 2 * B < p.val) {k : ℕ} (hk : k ≤ 1) :
    noiseBias B (k : 𝔽 p) = 2 / (B + 1) * ∑ b ∈ Icc 1 B, window B b * window B (b + k) := by
  refine congrArg _ (sum_congr rfl fun b hb => ?_)
  rw [mem_Icc] at hb
  have same (c : ℕ) (hc : c ∈ Icc 1 B) : (b : 𝔽 p) + k = c ↔ b + k = c := by
    rw [mem_Icc] at hc
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [sum_congr rfl fun c hc => if_congr (same c hc) rfl rfl, sum_ite_eq, ite_eq_left_iff, mem_Icc]
  intro beyond
  rw [show b + k = B + 1 by omega]
  simp [window, sin_at_end]

theorem noiseBias_zero (pos : 0 < B) (small : 2 * B < p.val) : noiseBias B (0 : 𝔽 p) = 1 := by
  rw [← Nat.cast_zero, noiseBias_natCast pos small zero_le_one]
  simp only [add_zero, ← sq, sum_window_sq pos]
  field_simp

theorem noiseBias_one (pos : 0 < B) (small : 2 * B < p.val) : noiseBias B (1 : 𝔽 p) = cos (π / (B + 1)) := by
  rw [← Nat.cast_one, noiseBias_natCast pos small le_rfl, sum_window_mul_next pos]
  field_simp

theorem le_noiseBias_one (pos : 0 < B) (small : 2 * B < p.val) : 1 - 5 / B ^ 2 ≤ noiseBias B (1 : 𝔽 p) := by
  have angle : (π / (B + 1)) ^ 2 ≤ 2 * 5 / B ^ 2 := by
    rw [div_pow]
    gcongr
    exacts [(pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2).trans (by norm_num), by linarith]
  rw [noiseBias_one pos small]
  linarith [one_sub_sq_div_two_le_cos (x := π / (B + 1)), mul_div_assoc 2 5 ((B : ℝ) ^ 2)]

/-! ## The distribution -/

theorem mass_noise (pos : 0 < B) (small : 2 * B < p.val) (y : 𝔽 p) : (noise p B).mass y = χ B y := by
  have total : ∑ y : 𝔽 p, χ B y = 1 :=
    Complex.ofReal_injective (by simpa [noiseBias_zero pos small] using sum_χ_mul_stdAddChar B (0 : 𝔽 p))
  rw [noise, dite_eq_left total, Law.mass_ofFinset, ite_eq_left (mem_univ y)]

theorem cex_noise (pos : 0 < B) (small : 2 * B < p.val) (a : 𝔽 p) :
    ((noise p B).cex fun y => stdAddChar (a * y)) = noiseBias B a := by
  simp only [Law.cex_eq_sum_mass, mass_noise pos small, sum_χ_mul_stdAddChar]

theorem abs_sin_nat_mul_le (a : ℕ) (x : ℝ) : |sin (a * x)| ≤ a * |sin x| := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ, add_one_mul, add_one_mul, sin_add]
    refine (abs_add_le _ _).trans (add_le_add (le_trans ?_ ih) ?_) <;> rw [abs_mul]
    exacts [mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _), mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)]

theorem one_sub_cos_int_mul_le (a : ℤ) (x : ℝ) : 1 - cos (a * x) ≤ a ^ 2 * (1 - cos x) := by
  have half (x : ℝ) : 1 - cos x = 2 * |sin (x / 2)| ^ 2 := by
    rw [sq_abs, sin_sq, cos_sq, mul_div_cancel₀ _ two_ne_zero]
    ring
  have natural (a : ℕ) : 1 - cos (a * x) ≤ a ^ 2 * (1 - cos x) := by
    rw [half, half, mul_div_assoc]
    linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_sin_nat_mul_le a (x / 2)) 2]
  obtain ⟨a, rfl | rfl⟩ := a.eq_nat_or_neg <;> simpa using natural a

theorem le_noiseBias (pos : 0 < B) (small : 2 * B < p.val) (a : ℤ) : 1 - 5 * a ^ 2 / B ^ 2 ≤ noiseBias B (a : 𝔽 p) := by
  have mean (a : ℤ) : ((noise p B).ex fun y => 1 - cos (a * (2 * π * y.val / p.val))) = 1 - noiseBias B (a : 𝔽 p) := by
    rw [Law.ex_sub, Law.ex_const, ← Complex.ofReal_re (noiseBias ..), ← cex_noise pos small, Law.re_cex]
    refine congrArg _ (Law.ex_congr _ fun y => ?_)
    rw [show (a : 𝔽 p) * y = (a * y.val : ℤ) by simp, re_stdAddChar_intCast, Int.cast_mul, Int.cast_natCast]
    congr 1
    ring
  have le := (noise p B).ex_mono fun y => one_sub_cos_int_mul_le a (2 * π * y.val / p.val)
  have one := mean 1
  simp only [Int.cast_one, one_mul] at one
  rw [Law.ex_const_mul, mean, one] at le
  rw [mul_comm, mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left (le_noiseBias_one pos small) (sq_nonneg (a : ℝ))]

end EquivalenceEncryption
