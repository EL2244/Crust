import QuantumMerkle.Budget
import Shared.LinearAlgebra.GrowthTactic

/-! # The explicit bounds in terms of the budget

The calculation in the proofs of Theorem 1.1 and Corollary 6.4. Increasing `ℓ` by one multiplies a party's queries by at most
`8`, so the largest `ℓ` that fits the budget `n` uses an eighth of it: `1 / m ≤ 24 t k² / n`. And `k⁴ ≤ log⁷ n`. -/

namespace QuantumMerkle
open Filter
open Real (logb)
variable {n t ℓ : ℕ}

theorem le_labelBits (pos : 1 ≤ t) (fits : queryCount ℓ t ≤ n) : ℓ ≤ labelBits n t := by
  have : 2 ^ ℓ ≤ n := (Nat.le_mul_of_pos_left _ (by positivity)).trans fits
  exact Nat.le_findGreatest ((Nat.le_log2 ((Nat.two_pow_pos ℓ).trans_le this).ne').2 this) fits

theorem le_of_labelBits (pos : 1 ≤ t) (eq : labelBits n t = ℓ) (large : 12 ≤ ℓ) : n ≤ 24 * t * leaves ℓ ^ 2 * 2 ^ ℓ :=
  calc n ≤ 3 * t * leaves (ℓ + 1) ^ 2 * 2 ^ (ℓ + 1) := le_of_not_ge fun fits => by have := le_labelBits pos fits; omega
    _ ≤ 3 * t * (2 * leaves ℓ) ^ 2 * 2 ^ (ℓ + 1) := by gcongr; exact leaves_succ_le large
    _ = _ := by ring

/-- As `n` grows so does `ℓ`, uniformly in `t ≤ √n`. -/
theorem eventually_labelBits {p : ℕ → Prop} (h : ∀ᶠ ℓ in atTop, p ℓ) :
    ∀ᶠ n : ℕ in atTop, ∀ t, 1 ≤ t → t ^ 2 ≤ n → p (labelBits n t) := by
  obtain ⟨ℓ, h⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (queryCount ℓ 1 ^ 2)] with n big t pos few
  refine h _ (le_labelBits pos (Nat.mul_self_le_mul_self_iff.1 (le_of_eq_of_le ?_ (Nat.mul_le_mul big few))))
  simp only [queryCount]
  ring

theorem nine_mul_le_leaves (large : 116 ≤ ℓ) : 9 * ℓ ≤ leaves ℓ := by
  have grows (d : ℕ) (le : 11 ≤ d) : 18 * 3 ^ d ≤ 2 ^ d * 2 ^ d := by
    rw [← mul_pow]
    induction d, le using Nat.le_induction with
    | base => norm_num
    | succ d _ ih => simp only [pow_succ]; omega
  have deep : 11 ≤ depth ℓ := by have := depth_le_iff (ℓ := ℓ) (d := 10); omega
  refine Nat.le_of_mul_le_mul_right (le_trans ?_ (grows _ deep)) (Nat.two_pow_pos (depth ℓ))
  linarith [depth_le_iff.1 (le_refl (depth ℓ))]

/-- What Corollary 6.4 needs to know about the largest `ℓ` that fits. -/
structure FillsBudget (n t ℓ : ℕ) : Prop where
  large : 12 ≤ ℓ
  keyLength : logb 2 n ^ 2 ≤ entryBits ℓ ∧ entryBits ℓ ≤ logb 2 n ^ 3
  error : 2 * t * (leaves ℓ : ℝ) ^ 2 / 2 ^ ℓ ≤ 48 * t ^ 2 * logb 2 n ^ 7 / n
  advantage : ∀ T ≥ n,
    3200 * T / (t * (2 ^ ℓ) ^ 2) + 110 * (leaves ℓ : ℝ) ^ 2 / 2 ^ ℓ ≤ 2 ^ 21 * t * logb 2 n ^ 7 * T / n ^ 2

private theorem bounds_of_le {n t k m L : ℝ} (n0 : 0 < n) (t0 : 0 < t) (m0 : 0 < m) (fills : n ≤ 24 * t * k ^ 2 * m)
    (few : k ^ 4 ≤ L) : 2 * t * k ^ 2 / m ≤ 48 * t ^ 2 * L / n ∧
      ∀ T ≥ n, 3200 * T / (t * m ^ 2) + 110 * k ^ 2 / m ≤ 2 ^ 21 * t * L * T / n ^ 2 := by
  have inverse : 1 / m ≤ 24 * t * k ^ 2 / n := by rwa [div_le_div_iff₀ m0 n0, one_mul]
  refine ⟨?_, fun T le => ?_⟩
  · calc _ = 2 * t * k ^ 2 * (1 / m) := by ring
      _ ≤ 2 * t * k ^ 2 * (24 * t * k ^ 2 / n) := by gcongr
      _ = 48 * t ^ 2 * k ^ 4 / n := by ring
      _ ≤ _ := by gcongr
  · have T0 := n0.trans_le le
    calc _ = 3200 * T / t * (1 / m) ^ 2 + 110 * k ^ 2 * (1 / m) := by field_simp
      _ ≤ 3200 * T / t * (24 * t * k ^ 2 / n) ^ 2 + 110 * k ^ 2 * (24 * t * k ^ 2 / n) := by gcongr
      _ = (3200 * 24 ^ 2 * T + 110 * 24 * n) * t * k ^ 4 / n ^ 2 := by field_simp
      _ ≤ 2 ^ 21 * T * t * L / n ^ 2 := by gcongr ?_ * _ * ?_ / _; linarith
      _ = _ := by ring

theorem eventually_fillsBudget : ∀ᶠ n : ℕ in atTop, ∀ t, 1 ≤ t → t ^ 2 ≤ n → FillsBudget n t (labelBits n t) := by
  have grows : ∀ᶠ ℓ : ℕ in atTop, 116 ≤ ℓ ∧ 576 * ℓ ^ 7 ≤ 2 ^ ℓ := by growth
  filter_upwards [eventually_labelBits grows, eventually_gt_atTop 0] with n big n0 t pos few
  have upper : (labelBits n t : ℝ) ≤ logb 2 n := (Nat.cast_le.2 labelBits_le_log2).trans (Real.log2_le_logb n)
  obtain ⟨huge, exponential⟩ := big t pos few
  generalize eq : labelBits n t = ℓ at *
  have large : 12 ≤ ℓ := by omega
  have fills := le_of_labelBits pos eq large
  have k4 := leaves_pow_four_le large
  have lower : logb 2 n ≤ (3 * ℓ : ℕ) := by
    have : n ≤ 2 ^ (3 * ℓ) := Nat.le_of_mul_le_mul_left (a := n) (h := by
      calc n * n ≤ _ := Nat.mul_le_mul fills fills
        _ = t ^ 2 * (576 * leaves ℓ ^ 4) * (2 ^ ℓ) ^ 2 := by ring
        _ ≤ n * 2 ^ ℓ * (2 ^ ℓ) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul few (by omega))
        _ = _ := by ring) n0
    rw [← Real.logb_two_two_pow (3 * ℓ)]
    exact Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 n0) (by exact_mod_cast this)
  obtain ⟨error, advantage⟩ := bounds_of_le (n := n) (t := t) (k := leaves ℓ) (m := 2 ^ ℓ) (Nat.cast_pos.2 n0)
    (Nat.cast_pos.2 pos) (by positivity) (by exact_mod_cast fills)
    (le_trans (by exact_mod_cast k4) (pow_le_pow_left₀ ℓ.cast_nonneg upper 7))
  refine ⟨large, ⟨?_, ?_⟩, error, fun T le => advantage T (Nat.cast_le.2 le)⟩
  · have : (3 * ℓ) ^ 2 ≤ entryBits ℓ := by linarith [Nat.mul_le_mul_right ℓ (nine_mul_le_leaves huge), le_entryBits large]
    exact (pow_le_pow_left₀ (ℓ.cast_nonneg.trans upper) lower 2).trans (by exact_mod_cast this)
  · exact le_trans (by exact_mod_cast entryBits_le large) (pow_le_pow_left₀ ℓ.cast_nonneg upper 3)

end QuantumMerkle
