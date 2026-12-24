import AffineExtractors.Statements
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.LinearAlgebra.GrowthTactic

/-!
# The parameters of the main theorems

Theorem 1.2 takes bins of a size `L` that makes the output about `k ^ (1/28)` bits long. Corollary 9.9 takes
`L ≈ k ^ (1/40)`, and a seeded extractor with error `2 ^ -ν` for `ν ≈ k ^ (1/90)`. As `log n ≤ k ^ (1/100)`, every
condition is an inequality between powers of `k`.
-/

namespace AffineExtractors

open Complexity Filter Real

variable {n k r : ℕ}

/-! ## Theorem 1.2 -/

theorem le_clog {t : ℕ} (h : 2 ^ t ≤ n) : t ≤ Nat.clog 2 n :=
  (Nat.clog_pow 2 t one_lt_two).ge.trans (Nat.clog_mono_right 2 h)

theorem root_le_two_pow {j : ℕ} (pos : 0 < r) (h : Nat.log 2 k + 1 ≤ r * j) : (k : ℝ) ^ (1 / r : ℝ) ≤ 2 ^ j := by
  rw [one_div, rpow_inv_le_iff_of_pos k.cast_nonneg (by positivity) (Nat.cast_pos.2 pos), rpow_natCast, ← pow_mul']
  exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two k).le.trans (Nat.pow_le_pow_right two_pos h)

/-- A power of two `L` for which `8Lχ` is between a quarter of `k ^ (1/28)` and all of it. -/
def binSize (n k : ℕ) : ℕ := 2 ^ (Nat.log 2 k / 28 - Nat.clog 2 (8 * chi n))

@[ptime] theorem ptime_binSize {α : Type*} {e : α → Tree} {n k : α → ℕ} (hn : PTime e n) (hk : PTime e k) :
    PTime e fun a => binSize (n a) (k a) :=
  .powNat (.const 2) (by unfold chi; ptime) <| (show PTime e fun a => k a + 1 by ptime).pbound.of_le fun a =>
    (Nat.pow_le_pow_right two_pos ((Nat.sub_le _ _).trans (Nat.div_le_self _ 28))).trans (Nat.pow_log_le_add_one 2 _)

/-- With this size Theorem 9.1 applies, and gives the length and the error of Theorem 1.2. -/
theorem binSize_fits (hn : 2 ^ 1000 ≤ n) (hk : logb 2 n ^ 100 ≤ k) :
    8 * chi n ≤ binSize n k ∧ (8 * binSize n k * chi n) ^ 28 ≤ k ∧
      (k : ℝ) ^ (1 / 40 : ℝ) / 2 ≤ (8 * binSize n k * chi n : ℕ) ∧ (k : ℝ) ^ (1 / 60 : ℝ) ≤ binSize n k / 2 := by
  have large := le_clog hn
  have power : (Nat.clog 2 n - 1) ^ 100 ≤ k := by
    have : ((Nat.clog 2 n - 1 : ℕ) : ℝ) ≤ logb 2 n := by
      have := Nat.ceil_lt_add_one (logb_nonneg one_lt_two (Nat.one_le_cast.2 ((Nat.one_le_two_pow).trans hn)))
      rw [← Nat.cast_two, natCeil_logb_natCast, Nat.cast_two] at this
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) this 100).trans hk
  unfold binSize chi
  generalize Nat.clog 2 n = c at large power
  clear hn hk
  -- Let `a` and `b` be the logarithms of `k` and of `8χ = 48c`. Then `a ≥ 996`, and `b` is about `a / 100`.
  have upper := Nat.le_pow_clog one_lt_two (8 * (6 * c))
  have lower : 2 ^ Nat.clog 2 (8 * (6 * c)) < 2 * (8 * (6 * c)) := Nat.pow_clog_lt_mul one_lt_two (by omega)
  generalize Nat.clog 2 (8 * (6 * c)) = b at upper lower
  have ha : 249 * 4 ≤ Nat.log 2 k := Nat.le_log_of_pow_le one_lt_two <|
    calc 2 ^ (249 * 4) ≤ (999 ^ 25) ^ 4 := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) 4
      _ ≤ k := by rw [← pow_mul]; exact (Nat.pow_le_pow_left (by omega) _).trans power
  have pos : k ≠ 0 := by rintro rfl; simp at ha
  have hb : b * 100 ≤ 166 * 4 + (Nat.log 2 k + 1) := (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    calc 2 ^ (b * 100) ≤ (98 * (c - 1)) ^ 100 := by rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) _
      _ ≤ (98 ^ 25) ^ 4 * k := by rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul_left _ power
      _ ≤ (2 ^ 166) ^ 4 * 2 ^ (Nat.log 2 k + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) 4) (Nat.lt_pow_succ_log_self one_lt_two k).le
      _ = _ := by rw [← pow_mul, ← pow_add]
  obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 k / 28 = j + 1 + b := ⟨Nat.log 2 k / 28 - b - 1, by omega⟩
  rw [hj, Nat.add_sub_cancel]
  have length : 8 * 2 ^ (j + 1) * (6 * c) = 2 ^ (j + 1) * (8 * (6 * c)) := by ring
  refine ⟨upper.trans (Nat.pow_le_pow_right two_pos (by omega)), ?_, ?_, ?_⟩
  · calc _ ≤ (2 ^ (j + 1) * 2 ^ b) ^ 28 := by rw [length]; gcongr
      _ = 2 ^ ((j + 1 + b) * 28) := by rw [← pow_add, ← pow_mul]
      _ ≤ k := (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_log_le_self 2 pos)
  · have : 2 ^ (j + 1 + b) ≤ 2 * (8 * 2 ^ (j + 1) * (6 * c)) := by
      rw [length, pow_add, mul_left_comm]
      exact Nat.mul_le_mul_left _ lower.le
    rw [div_le_iff₀' two_pos]
    exact (root_le_two_pow (r := 40) (j := j + 1 + b) (by norm_num) (by omega)).trans (by exact_mod_cast this)
  · refine (root_le_two_pow (r := 60) (j := j) (by norm_num) (by omega)).trans_eq ?_
    push_cast
    ring

/-! ## Corollary 9.9 -/

/-- A power of two between `k ^ (1/r)` and twice that. -/
def roughRoot (r k : ℕ) : ℕ := 2 ^ (Nat.log 2 k / r + 1)

theorem le_roughRoot (pos : 0 < r) (k : ℕ) : (k : ℝ) ^ (1 / r : ℝ) ≤ roughRoot r k := by
  rw [one_div, rpow_inv_le_iff_of_pos k.cast_nonneg (Nat.cast_nonneg _) (Nat.cast_pos.2 pos), rpow_natCast]
  norm_cast
  rw [roughRoot, ← pow_mul']
  exact (Nat.lt_pow_succ_log_self one_lt_two k).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_mul_div_succ _ pos))

theorem roughRoot_le (pos : 0 < r) (hk : 0 < k) : roughRoot r k ≤ 2 * (k : ℝ) ^ (1 / r : ℝ) := by
  rw [roughRoot, pow_succ', Nat.cast_mul, Nat.cast_two]
  gcongr
  rw [one_div, le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) k.cast_nonneg (Nat.cast_pos.2 pos), rpow_natCast]
  norm_cast
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self _ _)).trans (Nat.pow_log_le_self 2 hk.ne')

@[ptime] theorem ptime_roughRoot {α : Type*} {e : α → Tree} {k : α → ℕ} (r : ℕ) (hk : PTime e k) :
    PTime e fun a => roughRoot r (k a) :=
  .powNat (.const 2) (by ptime) <| (show PTime e fun a => (k a + 1) * 2 by ptime).pbound.of_le fun a =>
    Nat.mul_le_mul_right 2 <| (Nat.pow_le_pow_right two_pos (Nat.div_le_self _ r)).trans (Nat.pow_log_le_add_one 2 _)

/-- What the proof needs of the size `L` of a bin and of the logarithm `ν` of the inverse error of the seeded
extractor. -/
structure Suitable (n k L ν : ℕ) : Prop where
  /-- Theorem 9.1 applies, already at dimension `k / 10`. -/
  chi_le : 8 * chi n ≤ L
  dimension : 10 * (8 * L * chi n) ^ 28 ≤ k
  /-- Trevisan's extractor applies, with a seed of `23000 ν²` bits. -/
  nu_pos : 0 < ν
  input : n ≤ 2 ^ ν
  entropy : 200 * ν ≤ k
  seed : 23000 * ν ^ 2 ≤ 8 * L * chi n
  /-- Together they have the error of Corollary 9.9. -/
  total_error : (2 : ℝ) ^ (23000 * ν ^ 2) * 2 ^ (-(L / 2 : ℝ)) + 2⁻¹ ^ ν ≤ 2 ^ (-(k : ℝ) ^ (1 / 90 : ℝ))

/-- The dimension `k` is large when `n` is. -/
theorem eventually_dimension {p : ℕ → Prop} (h : ∀ᶠ k in atTop, p k) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, logb 2 n ^ 100 ≤ k → p k := by
  obtain ⟨k₀, h⟩ := eventually_atTop.1 h
  filter_upwards [show ∀ᶠ n : ℕ in atTop, (k₀ : ℝ) ≤ logb 2 n ^ 100 by growth] with n hn k hk
  exact h k (Nat.cast_le.1 (hn.trans hk))

theorem clog_le_roughRoot (h : logb 2 n ^ 100 ≤ k) : Nat.clog 2 n ≤ roughRoot 100 k := by
  rw [← natCeil_logb_natCast, Nat.ceil_le]
  refine le_trans ?_ (le_roughRoot (by norm_num) k)
  rwa [Nat.cast_two, one_div, le_rpow_inv_iff_of_pos (by positivity) k.cast_nonneg (by norm_num), rpow_natCast]

theorem eventually_suitable :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, logb 2 n ^ 100 ≤ k → Suitable n k (roughRoot 40 k) (roughRoot 90 k + 1) := by
  have powers {l L ν : ℕ → ℕ} (hl : ∀ᶠ k in atTop, (l k : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 100 : ℝ))
      (hL : ∀ᶠ k in atTop, (L k : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 40 : ℝ))
      (hν : ∀ᶠ k in atTop, (ν k : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 90 : ℝ)) :
      ∀ᶠ k in atTop, 10 * (8 * L k * (6 * l k)) ^ 28 ≤ k ∧ 200 * (ν k + 1) ≤ k ∧
        48 * l k + 100000 * (ν k + 1) ^ 2 ≤ (k : ℝ) ^ (1 / 40 : ℝ) := by growth
  have upper (r : ℕ) (pos : 0 < r := by norm_num) := (eventually_gt_atTop 0).mono fun k => roughRoot_le (k := k) pos
  filter_upwards [eventually_dimension (powers (upper 100) (upper 40) (upper 90)), eventually_gt_atTop 1]
    with n large hn k hk
  obtain ⟨dimension, entropy, le_root⟩ := large k hk
  have hL : (k : ℝ) ^ (1 / 40 : ℝ) ≤ _ := le_roughRoot (r := 40) (by norm_num) k
  have hν : (k : ℝ) ^ (1 / 90 : ℝ) ≤ _ := le_roughRoot (r := 90) (by norm_num) k
  have hl := clog_le_roughRoot hk
  have l_le : roughRoot 100 k ≤ roughRoot 90 k := Nat.pow_le_pow_right two_pos (by omega)
  generalize roughRoot 100 k = l, roughRoot 40 k = L, roughRoot 90 k = ν at *
  have le_L : 48 * l + 100000 * (ν + 1) ^ 2 ≤ L := by
    exact_mod_cast le_root.trans hL
  have L_le : L ≤ 8 * L * chi n :=
    le_mul_of_le_of_one_le (by omega) (Nat.mul_pos (by norm_num) (Nat.clog_pos one_lt_two hn))
  exact {
    chi_le := by unfold chi; omega
    dimension := le_trans (by unfold chi; gcongr) dimension
    nu_pos := ν.succ_pos
    input := (Nat.le_pow_clog one_lt_two n).trans (Nat.pow_le_pow_right two_pos (by omega))
    entropy := entropy
    seed := by omega
    total_error := by
      have short : 2 * (23000 * (ν + 1) ^ 2 + (ν + 1)) ≤ L := by have := Nat.le_self_pow two_ne_zero (ν + 1); omega
      generalize 23000 * (ν + 1) ^ 2 = d at short
      have short : 2 * (d + (ν + 1) : ℝ) ≤ L := by exact_mod_cast short
      calc (2 : ℝ) ^ d * 2 ^ (-(L / 2 : ℝ)) + 2⁻¹ ^ (ν + 1) = 2 ^ (d + -(L / 2) : ℝ) + 2 ^ (-(ν + 1 : ℕ) : ℝ) := by
            rw [rpow_add two_pos, rpow_natCast, rpow_neg zero_le_two (ν + 1 : ℕ), rpow_natCast, inv_pow]
        _ ≤ 2 ^ (-(k : ℝ) ^ (1 / 90 : ℝ) - 1) + 2 ^ (-(k : ℝ) ^ (1 / 90 : ℝ) - 1) :=
            add_le_add (rpow_le_rpow_of_exponent_le one_le_two (by linarith))
              (rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith))
        _ = _ := by rw [rpow_sub two_pos, rpow_one, add_halves] }

/-- An error of `2 ^ (-k ^ (1/90))` is negligible, since `k ^ (1/90) ≥ (log n) ^ (10/9)`. -/
theorem eventually_negligible (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, logb 2 n ^ 100 ≤ k → (2 : ℝ) ^ (-(k : ℝ) ^ (1 / 90 : ℝ)) ≤ 1 / n ^ c := by
  filter_upwards [show ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-(logb 2 n ^ 100) ^ (1 / 90 : ℝ)) ≤ 1 / n ^ c by growth]
    with n hn k hk
  refine le_trans (rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)) hn
  exact rpow_le_rpow (by positivity) hk (by norm_num)

end AffineExtractors
