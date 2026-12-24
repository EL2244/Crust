import ParityInterpolation.Games.Doubling
import ParityInterpolation.Games.Raising

/-!
# The parameters (Section 6.1)

Strategies have size `s = 2 ^ d`, there are `J = d + 2` grades, and `ε = 1 / d`. The paper's constants are taken to be
`κ₁ = 144` and `κ₂ = 32`.
-/

namespace ParityInterpolation

open Real

/-- The paper's `c`: the length of the short list, which is polynomial in `s`. -/
def shortLength (d : ℕ) : ℕ := 2 ^ (32 * d)

/-- `r = O(d⁴)`, `N = c ^ (11 d²)`, `D = log (4 c N²)` and `R = s D + 1`. -/
def parameters (d : ℕ) : Parameters where
  r := 144 * d ^ 4
  N := 2 ^ (352 * d ^ 3)
  D := 2 + 32 * d + 704 * d ^ 3
  R := 2 ^ d * (2 + 32 * d + 704 * d ^ 3) + 1

/-- At level `i`, the long grade `k` has the quota `2 ^ k` times this number. -/
noncomputable def baseQuota (d i : ℕ) : ℝ := (1 - 1 / d) ^ i * ((parameters d).r / 2)

/-- The length of the list of grade `k` at level `i`. -/
def listLength (d i k : ℕ) : ℕ := shortLength d ^ if k = 0 then 1 else 6 * i * k

variable {d i : ℕ}

theorem shortLength_pos : 0 < shortLength d := Nat.two_pow_pos _

theorem listLength_pos {k : ℕ} : 0 < listLength d i k := Nat.pow_pos shortLength_pos

theorem grades_le (hd : 2 ≤ d) : d + 2 ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction <;> omega

/-- No list is longer than `c ^ (9 d²)`. -/
theorem listLength_le (hd : 2 ≤ d) (hi : i ≤ d) (k : Fin (d + 2)) : listLength d i k ≤ 2 ^ (288 * d ^ 3) :=
  calc _ ≤ shortLength d ^ (9 * d ^ 2) := Nat.pow_le_pow_right shortLength_pos <| by
        have : i * k ≤ d * (d + 1) := Nat.mul_le_mul hi (by omega)
        split_ifs <;> nlinarith
    _ = _ := by rw [shortLength, ← pow_mul]; congr 1; ring

theorem quarter_le_pow (hd : 2 ≤ d) (hi : i ≤ d) : 1 / 4 ≤ (1 - 1 / d : ℝ) ^ i := by
  have two : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have le : 1 / (d : ℝ) ≤ 1 := div_le_self zero_le_one (by linarith)
  have half : 1 / 2 ≤ (1 - 1 / d : ℝ) ^ (d / 2 : ℝ) := by
    refine le_trans (le_of_eq ?_) (one_add_mul_self_le_rpow_one_add (s := -(1 / d)) (by linarith) (p := d / 2) (by linarith))
    field_simp
    ring
  calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
    _ ≤ ((1 - 1 / d : ℝ) ^ (d / 2 : ℝ)) ^ 2 := by gcongr
    _ = (1 - 1 / d : ℝ) ^ d := by rw [← rpow_natCast, ← rpow_mul (by linarith), ← rpow_natCast]; congr 1; push_cast; ring
    _ ≤ _ := pow_le_pow_of_le_one (by linarith) (sub_le_self _ (by positivity)) hi

/-- Over all the levels, the quotas fall by a factor of at most 4. -/
theorem le_baseQuota (hd : 2 ≤ d) (hi : i ≤ d) : 18 * (d : ℝ) ^ 4 ≤ baseQuota d i := by
  have := mul_le_mul_of_nonneg_right (quarter_le_pow hd hi) (show 0 ≤ (d : ℝ) ^ 4 by positivity)
  simp only [baseQuota, parameters]
  push_cast
  linarith

theorem quota_pos (hd : 2 ≤ d) (hi : i ≤ d) {k : ℕ} : 0 < quota (baseQuota d i) k := by
  have : 0 < baseQuota d i := lt_of_lt_of_le (by positivity) (le_baseQuota hd hi)
  unfold quota
  split_ifs <;> positivity

theorem baseQuota_le (hd : 2 ≤ d) : baseQuota d i ≤ (parameters d).r / 2 :=
  mul_le_of_le_one_left (by positivity) <| pow_le_one₀
    (sub_nonneg.2 (div_le_self zero_le_one (Nat.one_le_cast.2 (by omega)))) (sub_le_self _ (by positivity))

theorem baseQuota_succ : baseQuota d (i + 1) = (1 - 1 / d) * baseQuota d i := by
  rw [baseQuota, baseQuota, pow_succ', mul_assoc]

/-- What is used of the first half of (6.1), and the fact that the quotas beyond the last grade exceed `s`. -/
theorem quotas_suffice (hd : 2 ≤ d) (hi : i < d) : QuotasSuffice (2 ^ d) (d + 2) (1 / d) (baseQuota d i) := by
  have two : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨Nat.two_pow_pos d, by omega, by positivity, div_le_self zero_le_one (by linarith), ?_, ?_⟩
  · have : log (2 * 2 ^ d) ≤ d + 1 := by
      rw [← pow_succ', log_pow, Nat.cast_succ]
      exact mul_le_of_le_one_right (by positivity) (by linarith [log_le_sub_one_of_pos two_pos])
    push_cast
    calc 6 * (d + 2) * log (2 * 2 ^ d) ≤ 6 * (d + 2) * (d + 1 : ℝ) := by gcongr
      _ ≤ 18 * (d : ℝ) ^ 2 := by nlinarith
      _ = (1 / d : ℝ) ^ 2 * (18 * (d : ℝ) ^ 4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_baseQuota hd hi.le) (by positivity)
  · have : 1 ≤ baseQuota d (i + 1) := by linarith [le_baseQuota hd hi, one_le_pow₀ (n := 4) (one_le_two.trans two)]
    rw [← baseQuota_succ]
    push_cast
    exact (pow_lt_pow_right₀ one_lt_two (by omega)).trans_le (le_mul_of_one_le_right (by positivity) this)

/-- The second half of (6.1). -/
theorem parameters_suffice (hd : 2 ≤ d) : (parameters d).Suffice (2 ^ d) (d + 2) (shortLength d) where
  r_pos := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  N_pos := Nat.two_pow_pos _
  J_pos := by omega
  start := le_of_eq <| by
    change 2 ^ 2 * 2 ^ (32 * d) * (2 ^ (352 * d ^ 3)) ^ 2 = 2 ^ (2 + 32 * d + 704 * d ^ 3)
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  rounds := Nat.lt_succ_self _
  room := by
    have R : (parameters d).R ≤ 2 ^ d * (768 * d ^ 3) :=
      Nat.mul_lt_mul_of_pos_left (by have := Nat.le_self_pow three_ne_zero d; omega) (Nat.two_pow_pos d)
    have J := grades_le hd
    rw [shortLength, pow_mul', show (parameters d).r = 144 * d ^ 4 from rfl]
    generalize 2 ^ d = s at R J ⊢
    have ds : d ≤ s := by omega
    have four : 4 ≤ s := by omega
    calc _ ≤ 16 * (144 * s ^ 4) * s * (s * (768 * s ^ 3)) ^ 2 := by
          gcongr
          exact R.trans (by gcongr)
      _ = 16 * 144 * 768 ^ 2 * s ^ 13 := by ring
      _ ≤ s ^ 19 * s ^ 13 := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left four 19))
      _ = s ^ 32 := by ring

end ParityInterpolation
