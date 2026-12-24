import Mathlib
import Foundations.Math.Growth
import Foundations.Extra

/-! For large input length `n`, the number of levels for merging about `n^(1/10)` short windows can be chosen so
that the number of players is polylogarithmic and the number of guessed bits is `n^(1-Ω(1))` (`exists_height`). The
circuit sizes that arise are at most `2^(3n)` (`size_le`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

open Filter

/-- Let `m = c ^ (2 e)` with `m ^ k < t`. Whenever `s ^ e * t ≤ n ^ e`, we have
`c ^ k * s ≤ n * t ^ (-1 / 2 e)`. -/
private theorem pow_mul_le_nthRoot {c e k n s t : ℕ} (he : 0 < e) (hk : (c ^ (2 * e)) ^ k < t)
    (hs : s ^ e * t ≤ n ^ e) : c ^ k * s ≤ Nat.nthRoot (2 * e) (n ^ (2 * e) / t) := by
  have ht : 0 < t := (Nat.zero_le _).trans_lt hk
  rw [Nat.le_nthRoot_iff (by omega), Nat.le_div_iff_mul_le ht]
  refine Nat.le_of_mul_le_mul_left ?_ ht
  calc t * ((c ^ k * s) ^ (2 * e) * t) = (c ^ (2 * e)) ^ k * (s ^ e * t) ^ 2 := by ring
    _ ≤ t * (n ^ e) ^ 2 := by gcongr
    _ = t * n ^ (2 * e) := by ring

/-- Choice of the number `h` of levels for `t` windows of length `s`, where `m = ℓ ^ (22 e)`. -/
theorem exists_height {e : ℕ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
    let t := Nat.nthRoot 10 n
    let ℓ := Nat.clog 2 n
    let m := ℓ ^ (22 * e)
    2 ≤ m ∧ m ≤ 2 ^ ℓ ∧ ∃ h, t ≤ m ^ h ∧ m ^ h ≤ 2 ^ ℓ ∧ 2 + h * (m * ℓ ^ 4) ≤ ℓ ^ (22 * e + 6) ∧
      ∀ s, s ^ e * t ≤ n ^ e → (ℓ ^ 11) ^ h * max s 1 ≤ 2 ^ ℓ ∧
        (t ^ 2 + (2 * m ^ h * ℓ ^ 10 + m * ℓ ^ (11 * h + 7) * max s 1 + 12 * ℓ * ℓ ^ (22 * e + 6))) ^ (21 * e) ≤
          n ^ (21 * e - 1) := by
  have he' : (1 : ℝ) ≤ e := Nat.one_le_cast.2 he
  have hδ : 0 < 1 / (20 * e : ℝ) ∧ 1 / (20 * e : ℝ) ≤ 1 / 20 := ⟨by positivity, by gcongr; linarith⟩
  -- `W n` is roughly `n * t ^ (-1 / 2 e)`
  obtain ⟨W, hW, upW⟩ : ∃ W : ℕ → ℕ, (∀ n, W n = Nat.nthRoot (2 * e) (n ^ (2 * e) / Nat.nthRoot 10 n)) ∧
      UpExp W (1 - 1 / (20 * e)) := by
    refine ⟨_, fun _ => rfl,
      (((UpExp.id.pow _).div (LowExp.id.nthRoot (by omega))).nthRoot (by omega)).mono (le_of_eq ?_)⟩
    push_cast
    field_simp
    ring
  have total : UpExp (fun n => Nat.nthRoot 10 n ^ 2 +
      (2 * (Nat.clog 2 n ^ (22 * e) * Nat.nthRoot 10 n) * Nat.clog 2 n ^ 10 +
        Nat.clog 2 n ^ (22 * e) * Nat.clog 2 n ^ 18 * W n + 12 * Nat.clog 2 n * Nat.clog 2 n ^ (22 * e + 6)))
      (1 - 1 / (20 * e)) := by growth
  have total' := total.eventually_pow_le (a := 21 * e - 1) (b := 21 * e) (by
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    linarith)
  have length : ∀ᶠ n in atTop, Nat.clog 2 n ^ 11 * W n ≤ n := by growth
  have count : ∀ᶠ n in atTop, Nat.clog 2 n ^ (22 * e) * Nat.nthRoot 10 n ≤ n := by growth
  have windows : ∀ᶠ n in atTop, 1 < Nat.nthRoot 10 n := by growth
  filter_upwards [total', length, count, windows, eventually_gt_atTop 2] with n total length count ht hn t ℓ m
  have hℓ : 2 ≤ ℓ := (Nat.lt_clog_iff_pow_lt one_lt_two).2 hn
  have hnℓ : n ≤ 2 ^ ℓ := Nat.le_pow_clog one_lt_two n
  have hm : 2 ≤ m := hℓ.trans (Nat.le_self_pow (by omega) ℓ)
  have hmt : m * t ≤ n := count
  -- `k + 1` is the smallest exponent such that `t ≤ m ^ (k + 1)`
  obtain ⟨k, hk, hk'⟩ : ∃ k, m ^ k < t ∧ t ≤ m ^ (k + 1) :=
    ⟨_, Nat.pow_pred_clog_lt_self hm ht, by
      rw [← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos (Nat.clog_pos hm ht)]
      exact Nat.le_pow_clog hm t⟩
  have hh : m ^ (k + 1) ≤ m * t := by rw [pow_succ']; gcongr
  have hhℓ : m ^ (k + 1) ≤ 2 ^ ℓ := hh.trans (hmt.trans hnℓ)
  refine ⟨hm, (Nat.le_self_pow k.succ_ne_zero m).trans hhℓ, k + 1, hk', hhℓ, ?_, fun s hs => ?_⟩
  · have hkℓ : k + 1 ≤ ℓ := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left hm _).trans hhℓ)
    have two : 2 ≤ ℓ ^ (22 * e + 5) := hℓ.trans (Nat.le_self_pow (by omega) ℓ)
    calc 2 + (k + 1) * (m * ℓ ^ 4) ≤ ℓ ^ (22 * e + 5) + ℓ * (m * ℓ ^ 4) := by gcongr
      _ = 2 * ℓ ^ (22 * e + 5) := by ring
      _ ≤ ℓ * ℓ ^ (22 * e + 5) := by gcongr
      _ = _ := by ring
  · have hs' : max s 1 ^ e * t ≤ n ^ e := by
      rcases max_choice s 1 with h | h <;> rw [h]
      · exact hs
      · rw [one_pow, one_mul]
        exact ((Nat.le_mul_of_pos_left t (by omega)).trans hmt).trans (Nat.le_self_pow he.ne' n)
    have hw : (ℓ ^ 11) ^ k * max s 1 ≤ W n := by
      rw [hW]
      refine pow_mul_le_nthRoot he ?_ hs'
      rwa [← pow_mul ℓ, ← mul_assoc]
    refine ⟨?_, le_trans (Nat.pow_le_pow_left ?_ _) total⟩
    · calc (ℓ ^ 11) ^ (k + 1) * max s 1 = ℓ ^ 11 * ((ℓ ^ 11) ^ k * max s 1) := by ring
        _ ≤ ℓ ^ 11 * W n := by gcongr
        _ ≤ 2 ^ ℓ := length.trans hnℓ
    · have : m * ℓ ^ (11 * (k + 1) + 7) * max s 1 = m * ℓ ^ 18 * ((ℓ ^ 11) ^ k * max s 1) := by ring
      rw [this]
      gcongr

/-- Bounds on the circuit sizes, where `Γ = 2 (12 ℓ) ^ 3 4 ^ n`. -/
theorem size_le (A : ℕ) : ∀ᶠ n : ℕ in atTop,
    let t := Nat.nthRoot 10 n
    let ℓ := Nat.clog 2 n
    2 ^ n * ((2 ^ t ^ 3 + 1) ^ 2 * (n + n ^ A + 3)) ≤ 2 * (12 * ℓ) ^ 3 * (2 ^ n) ^ 2 ∧
      (2 ^ ℓ + 4 ^ ℓ + 1) * (2 * (12 * ℓ) ^ 3 * (2 ^ n) ^ 2) ≤ 2 ^ (3 * n) := by
  have inputs : ∀ᶠ n in atTop, n + n ^ A + 3 ≤ 2 ^ Nat.nthRoot 10 n := by growth
  have exponent : ∀ᶠ n in atTop, (Nat.nthRoot 10 n ^ 3 + 1) * 2 + Nat.nthRoot 10 n ≤ n := by growth
  have steps : ∀ᶠ n in atTop, (2 * n + (2 * n) ^ 2 + 1) * (2 * (12 * Nat.clog 2 n) ^ 3) ≤ 2 ^ n := by growth
  filter_upwards [inputs, exponent, steps, eventually_gt_atTop 1] with n inputs exponent steps hn t ℓ
  have hℓ : 0 < ℓ := Nat.clog_pos one_lt_two hn
  constructor
  · have succ : 2 ^ t ^ 3 + 1 ≤ 2 ^ (t ^ 3 + 1) := by
      have : 1 ≤ 2 ^ t ^ 3 := Nat.one_le_two_pow
      omega
    calc 2 ^ n * ((2 ^ t ^ 3 + 1) ^ 2 * (n + n ^ A + 3)) ≤ 2 ^ n * ((2 ^ (t ^ 3 + 1)) ^ 2 * 2 ^ t) := by gcongr
      _ = 2 ^ n * 2 ^ ((t ^ 3 + 1) * 2 + t) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ n * 2 ^ n := by gcongr
      _ ≤ _ := by rw [← sq]; exact Nat.le_mul_of_pos_left _ (by positivity)
  · have hn' : 2 ^ ℓ ≤ 2 * n := by
      have := Nat.pow_pred_clog_lt_self one_lt_two hn
      rw [← Nat.succ_pred_eq_of_pos hℓ, pow_succ']
      exact Nat.mul_le_mul_left 2 this.le
    calc (2 ^ ℓ + 4 ^ ℓ + 1) * (2 * (12 * ℓ) ^ 3 * (2 ^ n) ^ 2)
        = (2 ^ ℓ + (2 ^ ℓ) ^ 2 + 1) * (2 * (12 * ℓ) ^ 3) * (2 ^ n) ^ 2 := by
          rw [pow_right_comm 2 ℓ 2, ← mul_assoc]
          rfl
      _ ≤ (2 * n + (2 * n) ^ 2 + 1) * (2 * (12 * ℓ) ^ 3) * (2 ^ n) ^ 2 := by gcongr
      _ ≤ 2 ^ n * (2 ^ n) ^ 2 := by gcongr
      _ = _ := by ring

end Pke.Keys.Forehead
