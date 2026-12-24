import Standards.Sp80056bSecond
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Rify

/-! Appendix D over the real numbers, and the proof that the list of thresholds computes it. -/
namespace Standards.Sp80056bSecond.Mathematics
open Real

noncomputable def E (nBits : ℕ) : ℝ :=
  (1.923 * (nBits * log 2) ^ (1 / 3 : ℝ) * (log (nBits * log 2) ^ 2) ^ (1 / 3 : ℝ) - 4.69) / log 2

/-- The nearest multiple of 8. -/
noncomputable def ES (nBits : ℕ) : ℤ := 8 * round (E nBits / 8)

theorem le_E_iff (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    c ≤ E n ↔ ((c * log 2 + 4.69) / 1.923) ^ 3 ≤ n * log 2 * log (n * log 2) ^ 2 := by
  have l2 : 0 < log 2 := log_pos one_lt_two
  rw [E, le_div_iff₀ l2, le_sub_iff_add_le, mul_assoc, ← mul_rpow (by positivity) (by positivity),
    ← div_le_iff₀' (by norm_num), one_div, le_rpow_inv_iff_of_pos (by positivity) (by positivity) three_pos,
    rpow_ofNat]

theorem le_E_mono {m n : ℕ} {c : ℝ} (hc : 0 ≤ c) (hm : 2 ≤ m) (h : m ≤ n) (le : c ≤ E m) : c ≤ E n := by
  have l2 := log_two_gt_d9
  have ⟨hm, h⟩ : (2 : ℝ) ≤ m ∧ (m : ℝ) ≤ n := by exact_mod_cast And.intro hm h
  have one : 1 ≤ m * log 2 := by nlinarith
  have := log_nonneg one
  rw [le_E_iff _ hc] at *
  refine le.trans ?_
  gcongr

theorem E_lt_of_le_one {n : ℕ} (h : n ≤ 1) : E n < 0 := by
  have ⟨l, u⟩ := And.intro log_two_gt_d9 log_two_lt_d9
  rw [← not_le, le_E_iff _ le_rfl, not_le]
  interval_cases n
  · norm_num
  · have a : log (log 2) ≤ 0 := log_nonpos (by linarith) (by linarith)
    have b : -1 ≤ log (log 2) := by
      have := one_sub_inv_le_log_of_pos (show 0 < log 2 by linarith)
      have : (log 2)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
      linarith
    have : log (log 2) ^ 2 ≤ 1 := by nlinarith
    norm_num; nlinarith

/-- `log y` is `j log 2 - series y j` up to `error y j`. -/
def series (y : ℚ) (j : ℕ) : ℚ := ∑ i ∈ Finset.range 24, (1 - y / 2 ^ j) ^ (i + 1) / (i + 1)

def error (y : ℚ) (j : ℕ) : ℚ := |1 - y / 2 ^ j| ^ 25 / (1 - |1 - y / 2 ^ j|)

theorem abs_log_le {y : ℚ} {j : ℕ} (h : |1 - y / 2 ^ j| < 1) : |series y j + (log y - j * log 2)| ≤ error y j := by
  have h' : |(1 - y / 2 ^ j : ℝ)| < 1 := by exact_mod_cast h
  have y0 : (y : ℝ) ≠ 0 := by rintro e; simp [e] at h'
  have := abs_log_sub_add_sum_range_le h' 24
  rw [sub_sub_cancel, log_div y0 (by positivity), log_pow] at this
  simpa [series, error] using this

/-- Tests that show `c ≤ E n` and `E n < c` with bounds on `log 2`. -/
def Reaches (c : ℚ) (n : ℕ) : Prop :=
  let (y, j) : ℚ × ℕ := (n * 0.6931471803, n.log2)
  let l := j * 0.6931471803 - series y j - error y j
  0 ≤ c ∧ |1 - y / 2 ^ j| < 1 ∧ 0 ≤ l ∧ ((c * 0.6931471808 + 4.69) / 1.923) ^ 3 ≤ y * l ^ 2

def Misses (c : ℚ) (n : ℕ) : Prop :=
  let (y, j) : ℚ × ℕ := (n * 0.6931471808, n.log2)
  let l := j * 0.6931471808 - series y j + error y j
  0 ≤ c ∧ |1 - y / 2 ^ j| < 1 ∧ 2 ≤ n ∧ y * l ^ 2 < ((c * 0.6931471803 + 4.69) / 1.923) ^ 3

instance (c n) : Decidable (Reaches c n) := by unfold Reaches; infer_instance
instance (c n) : Decidable (Misses c n) := by unfold Misses; infer_instance

theorem Reaches.le {c n} (h : Reaches c n) : c ≤ E n := by
  have ⟨l, u⟩ := And.intro log_two_gt_d9.le log_two_lt_d9.le
  obtain ⟨hc, hy, h0, h⟩ := h
  have a := (abs_le.1 (abs_log_le hy)).1
  have n0 : (0 : ℝ) < n := by
    rcases n with _ | n
    · simp at hy
    · positivity
  rify at hc h0 h
  rw [le_E_iff _ hc]
  push_cast at a
  have b : log (n * 0.6931471803) ≤ log (n * log 2) := by gcongr
  have d : (n.log2 : ℝ) * 0.6931471803 ≤ n.log2 * log 2 := by gcongr
  refine le_trans (by gcongr) (h.trans ?_)
  gcongr
  linarith

theorem Misses.lt {c n} (h : Misses c n) : E n < c := by
  have ⟨l, u⟩ := And.intro log_two_gt_d9.le log_two_lt_d9.le
  obtain ⟨hc, hy, h2, h⟩ := h
  have a := (abs_le.1 (abs_log_le hy)).2
  rify at hc h2 h
  rw [← not_le, le_E_iff _ hc, not_le]
  push_cast at a
  have b : log (n * log 2) ≤ log (n * 0.6931471808) := by gcongr
  have d : (n.log2 : ℝ) * log 2 ≤ n.log2 * 0.6931471808 := by gcongr
  have e : 0 ≤ log (n * log 2) := log_nonneg (by nlinarith)
  refine lt_of_le_of_lt ?_ (h.trans_le (by gcongr))
  gcongr
  linarith

theorem le_round_iff (n : ℕ) (k : ℤ) : k ≤ round (E n / 8) ↔ 8 * k - 4 ≤ E n := by
  rw [round_eq, Int.le_floor]; constructor <;> intro <;> linarith

theorem threshold_le_iff (i : Fin 19) (n : ℕ) : thresholds[i] ≤ n ↔ 14 + (i : ℤ) ≤ round (E n / 8) := by
  have ⟨two, up, down⟩ : 3 ≤ thresholds[i] ∧ Reaches (108 + 8 * i.val) thresholds[i] ∧
      Misses (108 + 8 * i.val) (thresholds[i] - 1) := by revert i; decide +kernel
  have ⟨up, down⟩ := And.intro up.le down.lt
  rw [le_round_iff]
  push_cast at up down ⊢
  rw [show (8 : ℝ) * (14 + i.val) - 4 = 108 + 8 * i.val by ring]
  refine ⟨fun h => le_E_mono (by positivity) (by omega) h up, fun h => ?_⟩
  by_contra! lt
  by_cases small : n ≤ 1
  · linarith [E_lt_of_le_one small, i.val.cast_nonneg (α := ℝ)]
  · exact down.not_ge (le_E_mono (by positivity) (by omega) (by omega) h)

/-- No `E` in the range lies halfway between two multiples of 8. -/
theorem E_ne (i : Fin 19) (n : ℕ) : E n ≠ 108 + 8 * i.val := fun e => by
  have ⟨two, up⟩ : 2 ≤ thresholds[i] ∧ Reaches (108.001 + 8 * i.val) thresholds[i] := by
    clear e; revert i; decide +kernel
  have le := (threshold_le_iff i n).2 ((le_round_iff ..).2 (by rw [e]; push_cast; linarith))
  have := le_E_mono (by positivity) two le up.le
  push_cast at this; linarith

theorem strength_eq (n : ℕ) : (strength n : ℤ) = max 104 (min 256 (ES n)) := by
  have : thresholds.countP (· ≤ n) = (List.finRange 19).countP fun i : Fin 19 => 14 + (i : ℤ) ≤ round (E n / 8) := by
    rw [show thresholds = (List.finRange 19).map (thresholds[·]) from rfl, List.countP_map]
    exact List.countP_congr fun i _ => by simpa using threshold_le_iff i n
  rw [strength, this, ES]
  generalize round (E n / 8) = r
  rcases le_or_gt r 13 with h | h
  · rw [List.countP_eq_zero.2 fun i _ => by simp; omega]; omega
  rcases le_or_gt 32 r with h | h
  · rw [List.countP_eq_length.2 fun i _ => by simp; omega]; simp; omega
  interval_cases r <;> decide

theorem le_strength_iff {s : ℕ} (h : 112 ≤ s ∧ s ≤ 256) (n : ℕ) : s ≤ strength n ↔ s ≤ ES n := by
  have := strength_eq n; omega

/-- Tables 2 and 4. -/
theorem tables : ∀ r ∈ ([(2048, 110.1, 112), (3072, 131.97, 128), (4096, 149.73, 152), (6144, 178.42, 176),
    (8192, 201.7, 200)] : List (ℕ × ℚ × ℤ)), |E r.1 - r.2.1| ≤ 0.05 ∧ ES r.1 = r.2.2 := by
  intro r hr
  have ⟨up, down, s⟩ : Reaches (r.2.1 - 0.05) r.1 ∧ Misses (r.2.1 + 0.05) r.1 ∧
      strength r.1 = r.2.2 ∧ 104 < r.2.2 ∧ r.2.2 < 256 := by revert r; decide +kernel
  have ⟨up, down, e⟩ := And.intro up.le (And.intro down.lt (strength_eq r.1))
  push_cast at up down
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by omega⟩

/-- The formula gives 112 from 1962 bits on, and the text asks for 2048. -/
theorem le_ES_iff (n : ℕ) : 112 ≤ ES n ↔ 1962 ≤ n := by
  have := threshold_le_iff 0 n
  rw [ES]; simp [thresholds] at this; omega

theorem le_of_adequate {s n : ℕ} (h : 112 ≤ s) (a : Adequate s n) : 1962 ≤ n := by
  have := strength_eq n
  have := le_ES_iff n
  omega

end Standards.Sp80056bSecond.Mathematics
