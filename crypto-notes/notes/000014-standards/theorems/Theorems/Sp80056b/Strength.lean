import Standards.Sp80056b
import Theorems.Sp80090b.Entropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Appendix D and 6.3: the estimates of security strength over the real numbers. -/
namespace Standards.Sp80056b
open Real Set
variable {nBits s : ℕ}

/-! ## D Maximum security strength estimates -/

/-- D. -/
theorem cbrt_eq {x : ℝ} (h : 0 < x) : cbrt x = x ^ (1 / 3 : ℝ) ∧ cbrt x ^ 3 = x := by
  have : cbrt x = x ^ (1 / 3 : ℝ) := by
    rw [← rpow_logb two_pos (by simp) h, ← rpow_mul two_pos.le, rpow_logb two_pos (by simp) h, mul_one_div]; rfl
  exact ⟨this, by rw [this, ← rpow_natCast, ← rpow_mul h.le]; norm_num⟩

private theorem one_lt (h : 2 ≤ nBits) : 1 < nBits * log 2 := by
  have : (2 : ℝ) ≤ nBits := by exact_mod_cast h
  nlinarith [log_two_gt_d9]

/-- The arguments of both cube roots are positive. -/
private theorem pos (h : 0 < nBits) : 0 < nBits * log 2 ∧ 0 < log (nBits * log 2) ^ 2 := by
  have L : 0 < nBits * log 2 := by have := log_pos one_lt_two; positivity
  refine ⟨L, sq_pos_of_ne_zero (log_ne_zero_of_pos_of_ne_one L ?_)⟩
  obtain rfl | h : nBits = 1 ∨ 2 ≤ nBits := by omega
  · simp; linarith [log_two_lt_d9]
  · exact (one_lt h).ne'

private theorem E_def (nBits : ℕ) :
    E ℝ nBits = (1923 / 1000 * cbrt (nBits * log 2) * cbrt (log (nBits * log 2) ^ 2) - 469 / 100) / log 2 := rfl

/-- D. -/
theorem E_eq (h : 0 < nBits) : E ℝ nBits =
    (1.923 * (nBits * log 2) ^ (1 / 3 : ℝ) * (log (nBits * log 2) ^ 2) ^ (1 / 3 : ℝ) - 4.69) / log 2 := by
  rw [E_def, (cbrt_eq (pos h).1).1, (cbrt_eq (pos h).2).1]; norm_num

/-- The cube of the first term. -/
private theorem cube (h : 0 < nBits) :
    (E ℝ nBits * log 2 + 4.69) ^ 3 = 1.923 ^ 3 * (nBits * log 2 * log (nBits * log 2) ^ 2) := by
  rw [E_def, div_mul_cancel₀ _ (log_pos one_lt_two).ne', show (4.69 : ℝ) = 469 / 100 by norm_num, sub_add_cancel,
    mul_pow, mul_pow, (cbrt_eq (pos h).1).2, (cbrt_eq (pos h).2).2]
  ring

private theorem lt_of_cube {x y : ℝ} (h : (x * log 2 + 4.69) ^ 3 < (y * log 2 + 4.69) ^ 3) : x < y :=
  lt_of_mul_lt_mul_right (lt_of_add_lt_add_right ((Odd.pow_lt_pow (by decide)).1 h)) (log_nonneg one_le_two)

/-- D: the estimate grows with the length. -/
theorem E_strictMonoOn : StrictMonoOn (E ℝ) (Ici 1) := by
  intro m hm n hn h
  have two := log_pos one_lt_two
  refine lt_of_cube ?_
  rw [cube hm, cube hn]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  obtain rfl | hm : m = 1 ∨ 2 ≤ m := by have : 1 ≤ m := hm; omega
  · have := le_log_one_add_of_nonneg (x := 0.38) (by norm_num)
    have u : log (1 + 0.38) ≤ log (2 * log 2) := log_le_log (by norm_num) (by linarith [log_two_gt_d9])
    have : log (log 2) < 0 := log_neg two (by linarith [log_two_lt_d9])
    calc
      _ < 2 * log 2 * log (2 * log 2) ^ 2 := by
        rw [log_mul two_ne_zero two.ne'] at u ⊢
        rw [Nat.cast_one, one_mul, mul_comm 2, mul_assoc]
        exact mul_lt_mul_of_pos_left (by nlinarith [log_two_lt_d9]) two
      _ ≤ _ := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast h
        gcongr
        linarith
  · have := log_pos (one_lt hm)
    have : (m : ℝ) < n := by exact_mod_cast h
    gcongr

private theorem le_estimate (k : ℤ) : 8 * k ≤ estimate ℝ nBits ↔ 8 * k - 4 < E ℝ nBits := by
  change 8 * k ≤ 8 * ⌈E ℝ nBits / 8 - (1 : ℕ) / 2⌉ ↔ _
  rw [mul_le_mul_iff_right₀ (by norm_num), Int.le_ceil_iff]
  constructor <;> intro h <;> norm_num at h <;> linarith

/-- D: no multiple of 8 is nearer to `E`. -/
theorem estimate_nearest (nBits : ℕ) : 8 ∣ estimate ℝ nBits ∧ |E ℝ nBits - estimate ℝ nBits| ≤ 4 ∧
    ∀ m : ℤ, 8 ∣ m → |E ℝ nBits - estimate ℝ nBits| ≤ |E ℝ nBits - m| := by
  obtain ⟨j, hj⟩ : 8 ∣ estimate ℝ nBits := Dvd.intro _ rfl
  have lo := (le_estimate j).1 hj.ge
  have hi := not_lt.1 ((le_estimate (nBits := nBits) (j + 1)).not.1 (by omega))
  rw [hj]
  push_cast at hi ⊢
  have near : |E ℝ nBits - 8 * j| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨by simp, near, ?_⟩
  rintro _ ⟨k, rfl⟩
  push_cast
  obtain h | rfl | h : k + 1 ≤ j ∨ k = j ∨ j + 1 ≤ k := by omega
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact near.trans (le_abs.2 (.inl (by linarith)))
  · rfl
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    exact near.trans (le_abs.2 (.inr (by linarith)))

/-- D. -/
theorem estimate_monotoneOn : MonotoneOn (estimate ℝ) (Ici 1) := fun _ hm _ hn h =>
  (le_estimate _).2 (((le_estimate _).1 le_rfl).trans_le (E_strictMonoOn.monotoneOn hm hn h))

/-- Six terms of the series of `ln y = 2 artanh x` for `x = (y - 1)/(y + 1)`. -/
private noncomputable def series (y : ℝ) : ℝ :=
  2 * ∑ i ∈ Finset.range 6, ((y - 1) / (y + 1)) ^ (2 * i + 1) / (2 * i + 1)

private theorem log_bounds {y : ℝ} (k : ℕ) (h : 2 ^ k ≤ y ∧ y ≤ 2 ^ (k + 1)) :
    k * log 2 + series (y / 2 ^ k) ≤ log y ∧ log y ≤ k * log 2 + series (y / 2 ^ k) + 0.000002 := by
  have k0 : (0 : ℝ) < 2 ^ k := by positivity
  have e : log y = k * log 2 + log (y / 2 ^ k) := by rw [log_div (by linarith) k0.ne', log_pow]; ring
  have z1 := (one_le_div k0).2 h.1
  have z2 := (div_le_iff₀ k0).2 (h.2.trans_eq (pow_succ' ..))
  rw [e, series]
  generalize y / 2 ^ k = z at *
  have x0 : 0 ≤ (z - 1) / (z + 1) := div_nonneg (by linarith) (by linarith)
  have x1 : (z - 1) / (z + 1) ≤ 1 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have lo := sum_range_le_log_div x0 (by linarith) 6
  have hi := log_div_le_sum_range_add x0 (by linarith) 6
  rw [show (1 + (z - 1) / (z + 1)) / (1 - (z - 1) / (z + 1)) = z by field_simp; ring] at lo hi
  have : ((z - 1) / (z + 1)) ^ (2 * 6 + 1) / (1 - ((z - 1) / (z + 1)) ^ 2) ≤
      (1 / 3) ^ (2 * 6 + 1) / (1 - (1 / 3) ^ 2) := by gcongr
  constructor <;> norm_num at * <;> linarith

/-- Bounds on `E` from a comparison of cubes, with `a < ln 2 < b` and `nBits × ln 2` between `2^k` and `2^(k + 1)`. -/
private theorem bounds (k : ℕ) {lo hi : ℝ} (h :
    let a : ℝ := 0.6931471803
    let b : ℝ := 0.6931471808
    (0 ≤ lo ∧ 0 ≤ hi ∧ 2 ^ k ≤ nBits * a ∧ nBits * b ≤ 2 ^ (k + 1) ∧ 0 ≤ series (nBits * a / 2 ^ k)) ∧
      (lo * b + 4.69) ^ 3 < 1.923 ^ 3 * (nBits * a * (k * a + series (nBits * a / 2 ^ k)) ^ 2) ∧
      1.923 ^ 3 * (nBits * b * (k * b + series (nBits * b / 2 ^ k) + 0.000002) ^ 2) < (hi * a + 4.69) ^ 3) :
    lo < E ℝ nBits ∧ E ℝ nBits < hi := by
  extract_lets a b at h
  obtain ⟨⟨lo0, hi0, ha, hb, s0⟩, hlo, hhi⟩ := h
  have a0 : 0 < a := by norm_num [a]
  have a2 : a ≤ log 2 := log_two_gt_d9.le
  have b2 : log 2 ≤ b := log_two_lt_d9.le
  have ab : nBits * a ≤ nBits * b := by gcongr; linarith
  have one : 1 ≤ nBits * a := (one_le_pow₀ one_le_two).trans ha
  have n0 : 0 < nBits := Nat.pos_of_ne_zero (by rintro rfl; norm_num at one)
  have La : nBits * a ≤ nBits * log 2 := by gcongr
  have Lb : nBits * log 2 ≤ nBits * b := by gcongr
  constructor <;> refine lt_of_cube ?_ <;> rw [cube n0]
  · refine lt_of_le_of_lt (by gcongr) (hlo.trans_le ?_)
    gcongr
    exact le_trans (by gcongr) ((log_bounds k ⟨ha, ab.trans hb⟩).1.trans (log_le_log (by linarith) La))
  · refine lt_of_le_of_lt ?_ (hhi.trans_le (by gcongr))
    have := log_nonneg (one.trans La)
    gcongr
    exact ((log_le_log (by linarith) Lb).trans (log_bounds k ⟨ha.trans ab, hb⟩).2).trans (by gcongr)

private theorem row (k : ℕ) {x ε : ℝ} {s : ℤ} (h : x - ε < E ℝ nBits ∧ E ℝ nBits < x + ε)
    (hs : s = 8 * k ∧ 8 * k - 4 ≤ x - ε ∧ x + ε ≤ 8 * k + 4) : |E ℝ nBits - x| < ε ∧ estimate ℝ nBits = s := by
  have lo := (le_estimate (nBits := nBits) k).2 (by push_cast; linarith)
  have hi := (le_estimate (nBits := nBits) (k + 1)).not.2 (by push_cast; linarith)
  have := (estimate_nearest nBits).1
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by omega⟩

/-- Table 4: each printed value is `E` rounded to the printed digits. -/
theorem table4 :
    (|E ℝ 2048 - 110.1| < 0.05 ∧ estimate ℝ 2048 = 112) ∧
    (|E ℝ 3072 - 131.97| < 0.005 ∧ estimate ℝ 3072 = 128) ∧
    (|E ℝ 4096 - 149.73| < 0.005 ∧ estimate ℝ 4096 = 152) ∧
    (|E ℝ 6144 - 178.42| < 0.005 ∧ estimate ℝ 6144 = 176) ∧
    (|E ℝ 8192 - 201.7| < 0.05 ∧ estimate ℝ 8192 = 200) := by
  refine ⟨row 14 (bounds 10 ?_) ?_, row 16 (bounds 11 ?_) ?_, row 19 (bounds 11 ?_) ?_, row 22 (bounds 12 ?_) ?_,
    row 25 (bounds 12 ?_) ?_⟩ <;> norm_num [series, Finset.sum_range_succ]

/-! ## 6.3 RSA key-pair generators -/

/-- 6.3: Table 2 agrees with Appendix D. -/
theorem ES_eq_estimate (nBits : ℕ) : ES ℝ nBits = estimate ℝ nBits := by
  have rows : ∀ row ∈ table2, row.2 = estimate ℝ row.1 := by simp [table2, table4]
  unfold ES
  split
  next h =>
    obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 h
    exact rows (nBits, _) (by simp [e])
  · rfl

/-- 6.3. -/
theorem ES_monotoneOn : MonotoneOn (ES ℝ) (Ici 1) := funext ES_eq_estimate ▸ estimate_monotoneOn

private theorem threshold (k N : ℕ) (h : 0 < k ∧ 0 < N) (below : E ℝ N < 8 * k - 4) (above : 8 * k - 4 < E ℝ (N + 1)) :
    8 * k ≤ ES ℝ nBits ↔ N + 1 ≤ nBits := by
  rw [ES_eq_estimate, le_estimate, Int.cast_natCast]
  refine ⟨fun e => not_lt.1 fun lt => ?_, fun e => above.trans_le (E_strictMonoOn.monotoneOn (by simp) ?_ e)⟩
  · obtain rfl | n0 := nBits.eq_zero_or_pos
    · have : E ℝ 0 ≤ 0 := by
        rw [E_def]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (log_nonneg one_le_two)
        norm_num [cbrt, Sp80090b.Functions.exp2, Sp80090b.Functions.log2]
      have : (1 : ℝ) ≤ k := by exact_mod_cast h.1
      linarith
    · linarith [E_strictMonoOn.monotoneOn n0 h.2 (Nat.le_of_lt_succ lt)]
  · exact le_trans (by simp) e

/-- 6.3 and D: the estimate reaches 112 bits at the length 1962, before 2048. -/
theorem le_ES_iff : 112 ≤ ES ℝ nBits ↔ 1962 ≤ nBits := by
  refine threshold 14 1961 (by simp) (bounds 10 (lo := 0) ?_).2 (bounds 10 (hi := 109) ?_).1 <;>
    norm_num [series, Finset.sum_range_succ]

/-- 6.3.1.1, 1a and 1b: the highest strength is available from the length 13911. -/
theorem max_le_ES_iff : 256 ≤ ES ℝ nBits ↔ 13911 ≤ nBits := by
  refine threshold 32 13910 (by simp) (bounds 13 (lo := 0) ?_).2 (bounds 13 (hi := 253) ?_).1 <;>
    norm_num [series, Finset.sum_range_succ]

/-- D, last paragraph: the condition of 6.3 also holds for the even lengths from 1962 to 2046. -/
theorem approved_iff : (approved nBits ↔ Fips186.validLength nBits) ∧
    (nBits % 2 = 0 ∧ 112 ≤ ES ℝ nBits ↔ approved nBits ∨ nBits % 2 = 0 ∧ 1962 ≤ nBits ∧ nBits ≤ 2046) := by
  simp [approved, Fips186.validLength, le_ES_iff]; omega

/-- 6.3.1.1, 1a and 1b. -/
theorem adequate_iff : adequate ℝ s nBits ↔ 112 ≤ s ∧ s ≤ 256 ∧ s ≤ ES ℝ nBits := by
  simp [adequate, and_assoc]

/-- 6.3.1.1: what steps 1a and 1b imply for the length. -/
theorem adequate.le (h : adequate ℝ s nBits) : 1962 ≤ nBits := by
  have := adequate_iff.1 h
  exact le_ES_iff.1 (by omega)

end Standards.Sp80056b
