import ManyRounds.Cipher.Field
import Shared.Algebra.Polynomial.Roots

/-! # Few elements lie in a proper subfield

A proper subfield has 2^d elements for some d ≤ u/2, and they are roots of x^(2^d) - x. -/

namespace ManyRounds
open Finset Classical

variable {u : ℕ} {K : BinaryField u}

private theorem card_proper_subfield {F : Subfield K} (proper : F ≠ ⊤) : ∃ d < u / 2, Fintype.card F = 2 ^ (d + 1) := by
  obtain ⟨⟨d, pos⟩, -, size : _ = 2 ^ d⟩ := FiniteField.card F 2
  have tower := Module.card_eq_pow_finrank (K := F) (V := K)
  obtain ⟨y, outside⟩ := SetLike.exists_not_mem_of_ne_top F proper
  have smaller : Fintype.card F < Fintype.card K := Fintype.card_subtype_lt outside
  rw [size, K.card, Nat.pow_lt_pow_iff_right one_lt_two] at smaller
  rw [size, K.card, ← pow_mul, Nat.pow_right_inj one_lt_two] at tower
  have : d * 2 ≤ u := (Nat.mul_le_mul_left d (by nlinarith)).trans tower.ge
  exact ⟨d - 1, by omega, by rwa [Nat.sub_add_cancel pos]⟩

private theorem card_roots_le {n : ℕ} (two : 2 ≤ n) : #{x : K | x ^ n = x} ≤ n := by
  simpa [sub_eq_zero, FiniteField.X_pow_card_sub_X_natDegree_eq K two] using
    Polynomial.card_filter_eval_eq_zero_le (FiniteField.X_pow_card_sub_X_ne_zero K two) univ

theorem card_proper_subfields (K : BinaryField u) : #{x : K | ∃ F : Subfield K, x ∈ F ∧ F ≠ ⊤} ≤ 2 * 2 ^ (u / 2) := calc
  _ ≤ #((range (u / 2)).biUnion fun d => univ.filter fun x : K => x ^ 2 ^ (d + 1) = x) := card_le_card fun x hx => by
    obtain ⟨F, mem, proper⟩ := (mem_filter.1 hx).2
    obtain ⟨d, small, size⟩ := card_proper_subfield proper
    exact mem_biUnion.2 ⟨d, mem_range.2 small,
      mem_filter.2 ⟨mem_univ _, size ▸ congrArg Subtype.val (FiniteField.pow_card (⟨x, mem⟩ : F))⟩⟩
  _ ≤ ∑ d ∈ range (u / 2), 2 ^ (d + 1) :=
    card_biUnion_le.trans (sum_le_sum fun d _ => card_roots_le (Nat.le_self_pow d.succ_ne_zero 2))
  _ ≤ _ := by simp [pow_succ', ← mul_sum, Nat.geomSum_eq]

end ManyRounds
