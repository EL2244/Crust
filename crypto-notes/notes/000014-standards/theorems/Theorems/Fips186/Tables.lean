import Standards.Fips186
import Theorems.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Table A.1 against the formulas in its footnotes, in B.9 and in B.10. Here `L = nlen / 2`. -/
namespace Standards.Fips186
open Real

private theorem logb_values : logb 2 1024 = 10 ∧ (10 < logb 2 1536 ∧ logb 2 1536 < 11) ∧ logb 2 2048 = 11 := by
  have h (n : ℕ) : logb 2 ((2 : ℝ) ^ n) = n := by rw [logb_pow, logb_self_eq_one one_lt_two, mul_one]
  have h10 := h 10; have h11 := h 11
  norm_num at h10 h11
  exact ⟨h10, ⟨h10 ▸ logb_lt_logb one_lt_two (by norm_num) (by norm_num),
    h11 ▸ logb_lt_logb one_lt_two (by norm_num) (by norm_num)⟩, h11⟩

private theorem greatest_le {x : ℝ} {n : ℕ} (h : n ≤ x ∧ x < n + 1) : IsGreatest {s : ℕ | s ≤ x} n :=
  ⟨h.1, fun _ hs => Nat.le_of_lt_succ (by exact_mod_cast hs.trans_lt h.2)⟩

private theorem greatest_lt {x : ℝ} {n : ℕ} (h : n < x ∧ x ≤ n + 1) : IsGreatest {s : ℕ | s < x} n :=
  ⟨h.1, fun _ hs => Nat.le_of_lt_succ (by exact_mod_cast hs.trans_le h.2)⟩

/-- B.9, inputs, and footnote 10 of A.1.1: at the first length of each row, the column for probable primes holds
the greatest sum that B.9 admits, without and with a residue. -/
theorem TableA1_probable_eq (c : Residue) : ∀ L ∈ [1024, 1536, 2048],
    IsGreatest {s : ℕ | s ≤ (L : ℕ) - logb 2 L - if c.isSome then 10 else 7} (TableA1 (2 * L) c).probable := by
  have := logb_values
  cases c <;> simp only [List.forall_mem_cons, List.not_mem_nil, TableA1] <;>
    refine ⟨greatest_le ?_, greatest_le ?_, greatest_le ?_, nofun⟩ <;> norm_num <;> constructor <;> linarith

/-- Footnote 10 of A.1.1. -/
theorem TableA1_residue (c : Residue) (h : c.isSome) :
    [2048, 3072, 4096].map (TableA1 · c |>.probable) = [1004, 1515, 2027] := by
  simp [TableA1, h]

/-- Footnote 9 of A.1.1, for probable primes: the greatest sums. Table A.1 has 1007, 1518 and 2030. -/
theorem footnote9_probable : ∀ x ∈ [(1024, 1007), (1536, 1519), (2048, 2030)],
    IsGreatest {s : ℕ | s < (x.1 : ℕ) - logb 2 x.1 - 6} x.2 := by
  have := logb_values
  simp only [List.forall_mem_cons, List.not_mem_nil]
  refine ⟨greatest_lt ?_, greatest_lt ?_, greatest_lt ?_, nofun⟩ <;> norm_num <;> constructor <;> linarith

/-- Footnote 9 of A.1.1, for provable primes: the greatest sums are those of Table A.1. -/
theorem TableA1_provable_eq : ∀ L ∈ [1024, 1536, 2048],
    IsGreatest {s : ℕ | s < (L : ℕ) / 2 - logb 2 L - 7} (TableA1 (2 * L)).provable := by
  have := logb_values
  simp only [List.forall_mem_cons, List.not_mem_nil, TableA1]
  refine ⟨greatest_lt ?_, greatest_lt ?_, greatest_lt ?_, nofun⟩ <;> norm_num <;> constructor <;> linarith

/-- B.10: the greatest sums that it recommends. Table A.1 has 494, 750 and 1005. -/
theorem recommended_provable : ∀ x ∈ [(1024, 495), (1536, 750), (2048, 1006)],
    IsGreatest {s : ℕ | s ≤ (x.1 : ℕ) / 2 - logb 2 x.1 - 7} x.2 := by
  have := logb_values
  simp only [List.forall_mem_cons, List.not_mem_nil]
  refine ⟨greatest_le ?_, greatest_le ?_, greatest_le ?_, nofun⟩ <;> norm_num <;> constructor <;> linarith

private theorem logb_le {a L : ℝ} (ha : 3 ≤ a) (h : a ≤ L) : logb 2 L ≤ logb 2 a + (L - a) / 2 := by
  have h2 := log_two_gt_d9
  have := log_le_sub_one_of_pos (show 0 < L / a by apply div_pos <;> linarith)
  rw [log_div (by linarith) (by linarith), div_sub_one (by linarith), le_div_iff₀ (by linarith)] at this
  rw [logb, logb, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by linarith)]
  have : 0 ≤ log L - log a := sub_nonneg.2 (log_le_log (by linarith) h)
  nlinarith

/-- Table A.1: for every valid length, its sums meet the bounds of footnote 9 (the second implies the one that
B.10 recommends), the bound of B.9 and the one that B.10 requires. -/
theorem TableA1_bounds {L : ℕ} (h : 2048 ≤ 2 * L) (c : Residue) :
    ((TableA1 (2 * L) c).probable < L - logb 2 L - 6 ∧ (TableA1 (2 * L) c).provable < L / 2 - logb 2 L - 7) ∧
    (TableA1 (2 * L) c).probable ≤ L - logb 2 L - (if c.isSome then 10 else 7) ∧
    (TableA1 (2 * L) c).provable + ceilDiv L 2 + 4 ≤ L := by
  have := logb_values
  have key (a : ℕ) (ha : 3 ≤ a) (h : a ≤ L) : (a : ℝ) ≤ L ∧ logb 2 L ≤ logb 2 a + (L - a) / 2 :=
    ⟨by exact_mod_cast h, logb_le (by exact_mod_cast ha) (by exact_mod_cast h)⟩
  unfold TableA1 ceilDiv
  split_ifs
  all_goals first
    | have := key 2048 (by omega) (by omega)
    | have := key 1536 (by omega) (by omega)
    | have := key 1024 (by omega) (by omega)
  all_goals push_cast at this ⊢; refine ⟨⟨?_, ?_⟩, ?_, by omega⟩ <;> linarith

/-- B.10: with the recommended lengths, the interval for `p` holds `5 L` steps of `2 p₀ p₁ p₂`, the distance
between two candidates. -/
theorem candidates_fit {L N₁ N₂ p₀ p₁ p₂ : ℕ} (hL : 1 ≤ L) (h : N₁ + N₂ ≤ L / 2 - logb 2 L - 7)
    (h₀ : len p₀ = ceilDiv L 2 + 1) (h₁ : len p₁ = N₁) (h₂ : len p₂ = N₂) :
    floorRoot L + 5 * L * (2 * p₀ * p₁ * p₂) < 2 ^ L := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' hL
  have hr : (floorRoot (L + 1) : ℝ) ^ 2 ≤ 2 * (2 ^ L) ^ 2 := by exact_mod_cast Nat.sqrt_le' _
  have lt (p : ℕ) : (p : ℝ) ≤ 2 ^ (len p : ℝ) := by exact_mod_cast (lt_two_pow_len p).le
  have hc : (ceilDiv (L + 1) 2 : ℝ) * 2 ≤ L + 2 := by exact_mod_cast (by unfold ceilDiv; omega)
  have h4 : ((L + 1 : ℕ) * (p₀ * p₁ * p₂) : ℝ) * 2 ^ 5 ≤ 2 ^ L * 2 ^ (1 / 2 : ℝ) := by
    rw [← rpow_logb two_pos (by norm_num) (show (0 : ℝ) < (L + 1 : ℕ) by positivity)]
    calc _ ≤ 2 ^ logb 2 (L + 1 : ℕ) * (2 ^ (len p₀ : ℝ) * 2 ^ (len p₁ : ℝ) * 2 ^ (len p₂ : ℝ)) * (2 : ℝ) ^ 5 := by
          gcongr <;> apply lt
      _ ≤ _ := by
        simp only [← rpow_natCast, ← rpow_add two_pos, h₀, h₁, h₂]
        exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast at h ⊢; linarith)
  have h5 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1.5 := by rw [← sqrt_eq_rpow]; exact sqrt_le_iff.2 (by norm_num)
  have : (0 : ℝ) < 2 ^ L := by positivity
  have : (floorRoot (L + 1) : ℝ) ≤ 1.5 * 2 ^ L := abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
  rw [← Nat.cast_lt (α := ℝ)]; push_cast at h4 ⊢
  linarith [mul_le_mul_of_nonneg_left h5 ‹(0 : ℝ) < 2 ^ L›.le, pow_succ (2 : ℝ) L]

end Standards.Fips186
