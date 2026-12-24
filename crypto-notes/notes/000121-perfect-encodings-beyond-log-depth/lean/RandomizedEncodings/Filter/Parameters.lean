import RandomizedEncodings.Filter.Construction
import Shared.Algebra.Fields.Subfields

/-!
# A filter that kills all lower powers, with few lines

Over the field with `Q = 2 ^ m ^ 2` elements, a filter in base two kills all lower powers, but has more than `Q` lines.
We use base `q = 2 ^ m` instead, and add a filter in base two over the subfield with `q` elements. Both have only `m`
digits, so together they have `2 ^ O(m log² m)` lines.
-/

noncomputable section

namespace RandomizedEncodings.PowerFilter

theorem pow_le_two_pow_log {m : ℕ} (hm : 2 ≤ m) (e : ℕ) : m ^ e ≤ 2 ^ (2 * Nat.log 2 m * e) := by
  have := Nat.log_pos one_lt_two hm
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((Nat.lt_pow_succ_log_self one_lt_two m).le.trans
    (Nat.pow_le_pow_right two_pos (by omega))) e

theorem exists_selecting_filter {F : Type} [Field F] [Fintype F] [CharP F 2] {m : ℕ} (hm : 64 ≤ m)
    (hF : Fintype.card F = 2 ^ m ^ 2) : ∃ Φ : PowerFilter F, Φ.Selects (Fintype.card F - 1) ∧
      Φ.Within (m ^ 6) (m ^ 6) (m ^ 10) (2 ^ (25 * m * Nat.log 2 m ^ 2)) := by
  have big (e : ℕ) : 64 * m ^ e ≤ m * m ^ e := Nat.mul_le_mul_right _ hm
  have toTwo := pow_le_two_pow_log (m := m) (by omega)
  have hL := Nat.log_pos one_lt_two (show 2 ≤ m by omega)
  have below := Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
  have above : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self one_lt_two m
  generalize Nat.log 2 m = L at *
  -- The filter in base `2 ^ m` treats the `L + 2` highest bits of each digit by the design.
  have base : 2 ^ (L + 2) * 2 ^ (m - (L + 2)) = 2 ^ m := by
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have := Nat.lt_two_pow_self (n := L)
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have four : 2 ^ (L + 2) = 2 ^ L * 4 := pow_add 2 L 2
  obtain ⟨Φ, kills, passes, hΦ⟩ := exists_digit_filter (F := F) (j := m) (h := L + 2) (l := m - (L + 2)) (n := m ^ 3)
    (by rw [base, hF, sq, pow_mul]) hF.le (le_trans (by omega) (Nat.le_mul_of_pos_left m (by omega)))
    (Nat.mul_le_mul (by omega) (Nat.sub_le _ _))
    (by linarith [Nat.mul_le_mul_right m (show 2 ^ (L + 2) ≤ 4 * m by omega), big 1, big 2])
  rw [base] at kills
  have hq := GaloisField.fintype_card 2 m (by omega)
  obtain ⟨Ψ, kills', passes', hΨ⟩ := exists_digit_filter (F := GaloisField 2 m) (j := m) (h := 1) (l := 0) (n := m ^ 3)
    hq hq.le (by omega) (by simp) (by linarith [big 1, big 2])
  have power : Fintype.card F = Fintype.card (GaloisField 2 m) ^ m := by rw [hq, hF, sq, pow_mul]
  obtain ⟨f⟩ := FiniteField.nonempty_ringHom_of_card_eq_pow power
  refine ⟨Φ.tensor Ψ f, selects_tensor f (Nat.sub_pos_of_lt Fintype.one_lt_card).ne' ?_ (hq ▸ kills) passes
    ⟨fun e he => kills' e he (one_dvd e), passes'⟩, (hΦ.tensor f hΨ).mono (pow_add m 3 3).ge ?_ ?_ ?_⟩
  · exact power ▸ Nat.sub_one_dvd_pow_sub_one _ m
  · linarith [big 4, big 5, Nat.zero_le (m ^ 4)]
  · linarith [big 8, big 9]
  · rw [hq, ← pow_mul, ← pow_mul]
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (toTwo _)) (toTwo _)).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by
      linarith [Nat.le_mul_of_pos_right m hL, Nat.le_mul_of_pos_right (m * L) hL])

end RandomizedEncodings.PowerFilter
