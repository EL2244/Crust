import PolyhedronDiameter.Rounds
import PolyhedronDiameter.Statements

/-!
# A long minor with a small support (Section 8.2)

All elements start at level `r`. Each round costs 2^O(r) d^(1/r), and after `5 * r` rounds at most one element in `2 ^ r`
is left in the support.
-/

noncomputable section
namespace PolyhedronDiameter
open Finset Real

variable {r d : ℕ}

/-! ## The parameters (8.1) -/

namespace Parameters

/-- The fraction that is neglected. -/
def ρ (r : ℕ) : ℝ := 1 / (64 * r * 4 ^ r)

/-- The ratio between the scales of consecutive levels. -/
def q (r d : ℕ) : ℝ := (2 * d * ℓ (ρ r) / ρ r) ^ (r : ℝ)⁻¹

/-- The bound on the number of steps in a round. -/
def P (r d : ℕ) : ℝ := 256 * r * (5 * r) * ℓ (ρ r) * q r d / ρ r ^ 3

theorem ρ_pos (hr : 1 ≤ r) : 0 < ρ r := by
  have : (0 : ℝ) < r := Nat.cast_pos.2 hr
  unfold ρ
  positivity

theorem ρ_le_one (hr : 1 ≤ r) : ρ r ≤ 1 :=
  div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le (by linarith [(Nat.one_le_cast (α := ℝ)).2 hr])
    (one_le_pow₀ (by norm_num))) (by positivity)

theorem one_le_range (hr : 1 ≤ r) (hd : 1 ≤ d) : 1 ≤ 2 * d * ℓ (ρ r) / ρ r :=
  (one_le_div (ρ_pos hr)).2 <| (ρ_le_one hr).trans <|
    one_le_mul_of_one_le_of_one_le (by linarith [(Nat.one_le_cast (α := ℝ)).2 hd]) (one_le_ℓ (ρ_pos hr) (ρ_le_one hr))

theorem one_le_q (hr : 1 ≤ r) (hd : 1 ≤ d) : 1 ≤ q r d := one_le_rpow (one_le_range hr hd) (by positivity)

theorem q_pow (hr : 1 ≤ r) (hd : 1 ≤ d) : q r d ^ r = 2 * d * ℓ (ρ r) / ρ r :=
  rpow_inv_natCast_pow (zero_le_one.trans (one_le_range hr hd)) (by omega)

theorem admissible (hr : 1 ≤ r) (hd : 1 ≤ d) : Admissible (ρ r) (5 * r * ρ r) (q r d) (P r d) r := by
  have pos := ρ_pos hr
  refine ⟨pos, ρ_le_one hr, by positivity, one_le_q hr hd, le_of_eq ?_⟩
  unfold P
  field_simp

theorem ℓ_le (hr : 1 ≤ r) : ℓ (ρ r) ≤ 8 * r := by
  have one : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  have pos := one_pos.trans_le one
  have expand : ℓ (ρ r) = 8 * log 2 + log r + r * (2 * log 2) := by
    rw [ℓ, show 4 / ρ r = 2 ^ 8 * r * (2 ^ 2) ^ r by rw [ρ, div_div_eq_mul_div]; norm_num; ring,
      log_mul (by positivity) (by positivity), log_mul (by positivity) pos.ne', log_pow, log_pow, log_pow]
    norm_num
  have two : log 2 ≤ 0.7 := by linarith [log_two_lt_d9]
  linarith [log_le_sub_one_of_pos pos, mul_le_mul_of_nonneg_left two pos.le]

/-- **Equation (8.7), the loss in length.** -/
theorem cost_le (hr : 1 ≤ r) (hd : 1 ≤ d) : (4 * P r d + 4) ^ (5 * r) ≤ M r d := by
  have one : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  have pos := one_pos.trans_le one
  have hq := zero_le_one.trans (one_le_q hr hd)
  have hρ := ρ_pos hr
  have hP := (admissible hr hd).steps_nonneg
  have four : (4 : ℝ) ^ r = (2 ^ r) ^ 2 := by rw [← pow_mul, pow_mul']; norm_num
  have ratio : q r d ^ r ≤ (2 ^ 12) ^ r * d :=
    calc q r d ^ r ≤ 2 * d * (8 * r) / ρ r := by rw [q_pow hr hd]; gcongr; exact ℓ_le hr
      _ = 2 ^ 10 * r ^ 2 * (2 ^ r) ^ 2 * d := by rw [ρ, four]; field_simp; ring
      _ ≤ (2 * r) ^ 10 * (2 ^ r) ^ 2 * d := by rw [mul_pow]; gcongr; norm_num
      _ ≤ (2 ^ r) ^ 10 * (2 ^ r) ^ 2 * d := by gcongr ?_ ^ 10 * _ * _; exact_mod_cast Nat.mul_le_pow (a := 2) (by norm_num) r
      _ = _ := by rw [← pow_add, ← pow_mul, pow_mul']
  have round : 4 * P r d + 4 ≤ 2 ^ (6 * r + 37) * r ^ 6 * q r d := by
    have large : (1 : ℝ) ≤ (2 ^ r) ^ 6 * r ^ 6 * q r d := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ one_le_two)) (one_le_pow₀ one)) (one_le_q hr hd)
    have : P r d ≤ 5 * 2 ^ 29 * ((2 ^ r) ^ 6 * r ^ 6 * q r d) :=
      calc P r d ≤ 256 * r * (5 * r) * (8 * r) * q r d / ρ r ^ 3 := by unfold P; gcongr; exact ℓ_le hr
        _ = _ := by rw [ρ, four]; field_simp; ring
    rw [pow_add, pow_mul']
    linarith
  calc (4 * P r d + 4) ^ (5 * r) ≤ (2 ^ (6 * r + 37) * r ^ 6 * q r d) ^ (5 * r) := pow_le_pow_left₀ (by linarith) round _
    _ = (2 ^ (6 * r + 37) * r ^ 6) ^ (5 * r) * (q r d ^ r) ^ 5 := by rw [mul_pow _ (q r d), pow_mul' (q r d)]
    _ ≤ (2 ^ (6 * r + 37) * r ^ 6) ^ (5 * r) * ((2 ^ 12) ^ r * d) ^ 5 := by gcongr
    _ = (2 ^ (6 * r + 37) * 2 ^ 12 * r ^ 6) ^ (5 * r) * d ^ 5 := by
        rw [mul_pow _ (d : ℝ), ← pow_mul', ← mul_assoc, ← mul_pow, mul_right_comm]
    _ = M r d := by rw [← pow_add, M]; push_cast; rfl

/-- The fraction of the elements that is left after `5 * r` rounds. The point is that (3/4)^5 < 1/4. -/
theorem fraction_left (hr : 1 ≤ r) :
    2 * ((5 * r + 1) * ρ r) + ((3 / 4) ^ (5 * r) * 2 ^ r + 4 * (2 ^ (r + 1) * (5 * r * ρ r))) / 2 ≤ 1 / 2 ^ r := by
  have one : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  have two : (2 : ℝ) ≤ 2 ^ r := le_self_pow₀ one_le_two (by omega)
  have hρ := ρ_pos hr
  have four : (2 : ℝ) ^ r * 2 ^ r = 4 ^ r := by rw [← mul_pow]; norm_num
  have decay : (3 / 4 : ℝ) ^ (5 * r) * (2 ^ r * 2 ^ r) ≤ 1 := by
    rw [four, pow_mul, ← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have neglected : r * ρ r * (2 ^ r * 2 ^ r) = 1 / 64 := by
    have := one_pos.trans_le one
    rw [four, ρ]
    field_simp
  rw [le_div_iff₀ (by positivity), pow_succ]
  generalize (3 / 4 : ℝ) ^ (5 * r) = y at *
  generalize (2 : ℝ) ^ r = x at *
  have hρx : 0 ≤ ρ r * x := mul_nonneg hρ.le (by linarith)
  linarith [mul_le_mul_of_nonneg_right one hρx, mul_le_mul_of_nonneg_right two (mul_nonneg (Nat.cast_nonneg r) hρx)]

end Parameters

/-! ## The proposition -/

open Parameters in
/-- **Proposition 2.5.** -/
theorem long_minor : LongMinor := by
  intro r d n hr hd hn 𝒦 convex rank long
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have par := admissible hr hd
  have hM : (0 : ℝ) < M r d := (pow_pos (by linarith [par.steps_nonneg]) _).trans_le (cost_le hr hd)
  have ne : 𝒦 ≠ [] := List.ne_nil_of_length_pos ((Nat.cast_pos.1 hM).trans_le long)
  -- Start with all elements at level `r`, and make `5 * r` rounds.
  have start := (convex.isComplex_unionOf ne).small_at_top rank par.pos par.le_one par.ratio (q_pow hr hd).ge
  obtain ⟨ℳ, level, minor, length, small, decayed⟩ :=
    many_rounds par convex start (5 * r) (by simp) ((cost_le hr hd).trans (Nat.cast_le.2 long))
  refine ⟨ℳ, minor, (div_le_iff₀' hM).2 (length.trans (mul_le_mul_of_nonneg_right (cost_le hr hd) (Nat.cast_nonneg _))), ?_⟩
  -- The potential began at `2 ^ r * n`, and what is left of it bounds the support.
  have initial : potential (fun _ : Fin n => r) = 2 ^ r * n := by
    simp [potential, height, Nat.one_le_iff_ne_zero.1 hr, mul_comm]
  have few := small.card_support_le (minor.isComplex_unionOf convex)
  simp only [initial, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at few decayed
  rw [← one_div_mul_eq_div]
  linarith [mul_le_mul_of_nonneg_right (fraction_left hr) (Nat.cast_nonneg n)]

end PolyhedronDiameter
