import SpnFromLpn.Tree.Length

/-!
# The size of a scale, and its losses

The scale `(i, j)` is the tree of height `d = i + j` with `K = 2 ^ 2 ^ i` and `t = 4 ^ d`. For this tree every loss in the
reduction is a constant power of `2 ^ 2 ^ d`.
-/

namespace SpnFromLpn
open Filter

/-- If `i` and `j` are small enough, then the tree has at most `N` gates (compare Lemma 9.17). -/
theorem scale_fits : ∀ᶠ C : ℕ in atTop, ∀ {N i j : ℕ}, 1 ≤ i + j → C * (i + j + 1) ^ 2 + 2 ^ i * (j + C) ≤ Nat.log 2 N →
    Fits N (2 ^ 2 ^ i) (2 ^ (2 * (i + j))) (i + j) := by
  obtain ⟨c, length⟩ := tree_length
  filter_upwards [eventually_ge_atTop (2 * c + 2)] with C large N i j tall fits
  have hK : 2 ^ i ≤ 2 ^ i * (j + C) := Nat.le_mul_of_pos_right _ (by omega)
  have ht : 2 * (i + j + 1) ≤ C * (i + j + 1) ^ 2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow (by omega) _)
  have below {x : ℕ} (h : x ≤ Nat.log 2 N) : 2 ^ x ≤ N :=
    Nat.pow_le_of_le_log (by rintro rfl; rw [Nat.log_zero_right] at fits; omega) h
  have two : 2 ≤ 2 ^ (2 * (i + j)) := Nat.le_self_pow (by omega) _
  refine ⟨Nat.two_pow_pos _, two, below (by omega), below (by omega), (length _ i j two).trans ?_⟩
  rw [← pow_mul, ← pow_mul, ← pow_add]
  refine below (fits.trans' (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ (by omega))))
  calc _ = 2 * c * ((i + j) * (i + j + 1)) := by ring
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem le_one_third {a x s : ℕ} (pos : 0 < s) (h : 3 * (a * s) ≤ x) : (a : ℝ) / x ≤ 1 / s / 3 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.2 pos
  obtain rfl | hx := x.eq_zero_or_pos
  · rw [Nat.cast_zero, div_zero]
    positivity
  · rw [div_div, div_le_div_iff₀ (Nat.cast_pos.2 hx) (by positivity)]
    linarith [show (3 : ℝ) * (a * s) ≤ x by exact_mod_cast h]

/-- If there are far more addresses than queries, then each of the three terms in `secure_of_lpn` is small. -/
theorem scale_losses {c C s d : ℕ} (large : 9 * c + 3 ≤ C) (two : 2 ≤ s) (long : s ^ C ≤ 2 ^ 2 ^ d) :
    1 ≤ d ∧ (s * addresses d) ^ c ≤ (2 ^ 2 ^ d) ^ C ∧
      ((s * addresses d) ^ c * (1 / ((2 ^ 2 ^ d) ^ C : ℕ) + 1 / 2 ^ 2 ^ (2 * d)) + s ^ c / addresses d : ℝ) ≤ 1 / s := by
  have tall : C ≤ 2 ^ d := (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 ((Nat.pow_le_pow_left two C).trans long)
  have small : s ≤ 2 ^ 2 ^ d := (Nat.le_self_pow (by omega) _).trans long
  have many : 2 ^ 2 ^ d ≤ addresses d := addresses_eq d ▸ Nat.pow_le_pow_right Nat.two_pos (by omega)
  have precise : (2 ^ 2 ^ d) ^ C ≤ 2 ^ 2 ^ (2 * d) := by
    rw [two_mul, pow_add, pow_mul]
    exact Nat.pow_le_pow_right (by omega) tall
  have table : (s * addresses d) ^ c ≤ (2 ^ 2 ^ d) ^ (9 * c) := by
    rw [pow_mul _ 9, pow_succ' _ 8, ← pow_mul' 2 8]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul small (addresses_le d)) c
  have room {x a : ℕ} (le : s ≤ x) (ha : a + 3 ≤ C) : 3 * (x ^ a * s) ≤ x ^ C :=
    calc _ ≤ x * x * (x ^ a * x) :=
          Nat.mul_le_mul (by linarith [Nat.mul_le_mul (two.trans le) (two.trans le)]) (Nat.mul_le_mul_left _ le)
      _ = x ^ (a + 3) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) ha
  have hard := (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right s table)).trans (room small large)
  have advantage := le_one_third (by omega) hard
  have error := le_one_third (by omega) (hard.trans precise)
  have collision := le_one_third (by omega) ((room (a := c) le_rfl (by omega)).trans (long.trans many))
  refine ⟨Nat.pos_of_ne_zero (by rintro rfl; omega), table.trans (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
  rw [mul_add, mul_one_div, mul_one_div]
  push_cast at advantage error collision ⊢
  linarith

end SpnFromLpn
