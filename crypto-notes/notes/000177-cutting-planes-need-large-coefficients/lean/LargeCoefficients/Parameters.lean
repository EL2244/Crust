import LargeCoefficients.Game.Formula
import Shared.LinearAlgebra.GrowthTactic
/-!
# The parameters (Section 5.1)

For large `w` the standard game is admissible, `R ≥ 2 ^ (k/2)`, and both `w` and `k` are `m ^ (1/10 + o(1))`.
-/
noncomputable section
namespace LargeCoefficients
open Filter Game

/-- The paper's `λ = ⌈lg w⌉`. -/
def lg (w : ℕ) : ℕ := Nat.clog 2 w

variable {w s : ℕ}

theorem lg_pos (h : 2 ≤ w) : 0 < lg w := Nat.clog_pos one_lt_two h
theorem lg_le (w : ℕ) : lg w ≤ w := Nat.clog_le_of_le_pow w.lt_two_pow_self.le
theorem le_two_pow_lg (w : ℕ) : w ≤ 2 ^ lg w := Nat.le_pow_clog one_lt_two w

theorem polylog_le_rpow (C d : ℕ) {δ : ℝ} (pos : 0 < δ) : ∀ᶠ w : ℕ in atTop, (C * lg w ^ d : ℕ) ≤ (w : ℝ) ^ δ := by
  growth

/-! ## The standard game -/

namespace Game

@[simp] theorem standard_w : (standard w).w = w := rfl
theorem standard_k : (standard w).k = 8 * (w * lg w) := mul_assoc ..
theorem standard_n : (standard w).n = 8 * (w * lg w) + 1 := congrArg (· + 1) standard_k
theorem standard_L : (standard w).L = 320 * (standard w).n * w ^ 2 * lg w := rfl

theorem le_mul_lg (h : 2 ≤ w) : w ≤ w * lg w := Nat.le_mul_of_pos_right w (lg_pos h)

theorem standard_w_le_k (h : 2 ≤ w) : (standard w).w ≤ (standard w).k := by
  have := le_mul_lg h
  rw [standard_w, standard_k]; omega

instance : NeZero (standard w).n := ⟨Nat.succ_ne_zero _⟩

instance : NeZero (standard (w + 2)).L :=
  ⟨by have := lg_pos (Nat.le_add_left 2 w); rw [standard_L, standard_n]; positivity⟩

theorem standard_n_le (h : 2 ≤ w) : (standard w).n ≤ 9 * (w * lg w) := by
  have := le_mul_lg h
  rw [standard_n]; omega

theorem standard_N_lt (h : 2 ≤ w) : (standard w).N < 20 * w ^ 3 := by
  have : (w + 1) * (standard w).n ≤ 18 * w ^ 3 := by
    grw [standard_n_le h, lg_le, (by omega : w + 1 ≤ 2 * w)]; exact le_of_eq (by ring)
  have : 0 < w ^ 3 := by positivity
  rw [N, standard_w]; omega

theorem standard_admissible (h : 160 ≤ w) : (standard w).Admissible := by
  have two : 2 ≤ w := by omega
  have := le_mul_lg two
  refine ⟨by rw [standard_w]; omega, by rw [standard_w, standard_n]; omega, Nat.lt_succ_self _,
    ⟨40 * w * lg w, by rw [standard_L, standard_w]; ring⟩, ?_⟩
  have small : 4 * (standard w).N * (standard w).L + 4 ≤ 2 ^ (lg w * 14) := calc
    _ ≤ 160 ^ 6 * w ^ 8 := by
      grw [standard_N_lt two, standard_L, standard_n_le two, lg_le]
      have : 1 ≤ w ^ 8 := Nat.one_le_pow _ _ (by omega)
      linarith
    _ ≤ w ^ 6 * w ^ 8 := by gcongr
    _ ≤ _ := by rw [← pow_add, pow_mul]; exact Nat.pow_le_pow_left (le_two_pow_lg w) 14
  have log : Real.log (4 * (standard w).N * (standard w).L + 4) ≤ (lg w * 14 : ℕ) := calc
    _ ≤ Real.log (2 ^ (lg w * 14)) := Real.log_le_log (by positivity) (by exact_mod_cast small)
    _ ≤ _ := by
      rw [Real.log_pow]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((Real.log_le_sub_one_of_pos two_pos).trans (by norm_num))
  grw [log, standard_L, standard_w]
  norm_cast
  linarith [Nat.zero_le ((standard w).n * w ^ 2 * lg w)]

theorem standard_le_R (h : 160 ≤ w) : (2 ^ ((standard w).k / 2) : ℕ) ≤ (standard w).R := by
  have := standard_N_lt (w := w) (by omega)
  have choices : w * (4 * (standard w).N + 2) ^ w ≤ 2 ^ (4 * (w * lg w)) := calc
    _ ≤ 2 ^ w * (4 * (standard w).N + 2) ^ w := Nat.mul_le_mul_right _ w.lt_two_pow_self.le
    _ ≤ (160 * w ^ 3) ^ w := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) w
    _ ≤ (2 ^ lg w * (2 ^ lg w) ^ 3) ^ w := by have := le_two_pow_lg w; gcongr; omega
    _ = _ := by rw [← pow_succ', ← pow_mul, ← pow_mul]; congr 1; ring
  have : 0 < w := by omega
  rw [R, le_div_iff₀ (by positivity)]
  norm_cast
  grw [standard_w, choices, M, standard_k, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by omega)

theorem le_standard_m (h : 2 ≤ w) : w ^ 10 ≤ (standard w).m := by
  have k : w ≤ (standard w).k := standard_w_le_k h
  have n : w ≤ (standard w).n := k.trans (Nat.le_succ _)
  have L : 1 * w * w ^ 2 * 1 ≤ (standard w).L := by have := lg_pos h; rw [standard_L]; gcongr <;> omega
  calc w ^ 10 = w * w ^ 2 * (1 * w * w ^ 2 * 1) ^ 2 * w := by ring
    _ ≤ w * (standard w).n ^ 2 * (standard w).L ^ 2 * (standard w).k := by gcongr
    _ ≤ _ := by rw [m_eq, card_weight, standard_w]; exact Nat.mul_le_mul (by omega) (by omega)

theorem standard_m_le (h : 2 ≤ w) : (standard w).m ≤ (16 * (w * lg w)) ^ 10 := by
  have hw := le_mul_lg h
  have n := standard_n_le h
  have k : (standard w).k + 2 ≤ 10 * (w * lg w) := by rw [standard_k]; omega
  have L : (standard w).L = 320 * (standard w).n * w * (w * lg w) := by rw [standard_L]; ring
  generalize w * lg w = z at hw n k L
  have le (d) (hd : d ≤ 10) : z ^ d ≤ z ^ 10 := Nat.pow_le_pow_right (by omega) hd
  grw [m_eq, card_weight, standard_w, k, L, n, hw]
  linarith [le 4 (by omega), le 5 (by omega), le 8 (by omega), Nat.zero_le (z ^ 10)]

end Game

/-! ## From `w` to the size -/

/-- `s` is `w¹⁰` up to logarithmic factors. This holds for the number of input bits and for the number of clauses. -/
structure AboutTenthPower (w s : ℕ) : Prop where
  lower : w ^ 10 ≤ s
  upper : s ≤ (32 * (w * lg w)) ^ 10

theorem aboutTenthPower (h : 2 ≤ w) (lower : (standard w).m ≤ s) (upper : s ≤ 900 * (standard w).m) : AboutTenthPower w s :=
  ⟨(le_standard_m h).trans lower, by have := standard_m_le h; rw [mul_pow] at this ⊢; omega⟩

theorem aboutTenthPower_m (i : ℕ) : AboutTenthPower (i + 2) (standard (i + 2)).m :=
  aboutTenthPower (by omega) le_rfl (by omega)

theorem AboutTenthPower.le (h : AboutTenthPower w s) : w ≤ s := (Nat.le_self_pow (by omega) w).trans h.lower

theorem AboutTenthPower.mul_le (h : AboutTenthPower w s) (hw : 2 ≤ w) (C : ℕ) : C * s ≤ 2 ^ ((C + 70) * lg w) := calc
  _ ≤ 2 ^ C * (2 ^ 5 * (2 ^ lg w * 2 ^ lg w)) ^ 10 := by
    have := le_two_pow_lg w
    have := (lg_le w).trans this
    exact Nat.mul_le_mul C.lt_two_pow_self.le (h.upper.trans (by gcongr; omega))
  _ ≤ _ := by
    simp only [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by have := lg_pos hw; nlinarith)

/-- `2ʷ` outgrows every polynomial in the size. -/
theorem poly_le_two_pow (C d : ℕ) : ∀ᶠ w in atTop, ∀ s, AboutTenthPower w s → (C * s) ^ d ≤ 2 ^ (w - 4) := by
  have large : ∀ᶠ w in atTop, (C + 70) * lg w * d + 4 ≤ w := by growth
  filter_upwards [large, eventually_ge_atTop 2] with w large two s h
  grw [h.mul_le two, ← pow_mul]
  exact Nat.pow_le_pow_right two_pos (Nat.le_sub_of_add_le large)

/-- `w ≥ s ^ (1/10 - o(1))`. -/
theorem rpow_le_sub {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ w in atTop, ∀ s, AboutTenthPower w s → (s : ℝ) ^ (1 / 10 - ε) ≤ (w - 4 : ℕ) := by
  filter_upwards [polylog_le_rpow 64 1 pos, eventually_ge_atTop 8] with w large eight s h
  have hs : (0 : ℝ) < s := by have := h.le; exact_mod_cast (by omega : 0 < s)
  rw [Real.rpow_sub hs, div_le_iff₀ (by positivity)]
  calc (s : ℝ) ^ (1 / 10 : ℝ) ≤ (32 * (w * lg w) : ℕ) := by
        rw [one_div, Real.rpow_inv_le_iff_of_pos hs.le (Nat.cast_nonneg _) (by norm_num)]; exact_mod_cast h.upper
    _ ≤ (w - 4 : ℕ) * ((64 * lg w ^ 1 : ℕ) : ℝ) := by
      norm_cast; linarith [Nat.mul_le_mul_right (lg w) (by omega : w ≤ 2 * (w - 4))]
    _ ≤ _ := by have := h.le; grw [large]; gcongr

/-- `w ≤ s ^ (1/10 + o(1))`, with room for logarithmic factors. -/
theorem le_rpow (C d : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ w in atTop, ∀ s, AboutTenthPower w s → (w * (C * lg w ^ d) : ℕ) ≤ (s : ℝ) ^ (1 / 10 + ε) := by
  filter_upwards [polylog_le_rpow C d pos, eventually_ge_atTop 1] with w large one s h
  have le := h.le
  rw [Real.rpow_add (by exact_mod_cast (by omega : 0 < s)), Nat.cast_mul]
  refine mul_le_mul ?_ (large.trans (by gcongr)) (Nat.cast_nonneg _) (by positivity)
  rw [one_div, Real.le_rpow_inv_iff_of_pos w.cast_nonneg s.cast_nonneg (by norm_num)]
  exact_mod_cast h.lower

end LargeCoefficients
