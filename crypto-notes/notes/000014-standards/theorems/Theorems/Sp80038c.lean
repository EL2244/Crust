import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Vector
import Mathlib.SetTheory.Cardinal.Finite
import Theorems.Sp80038c.Modes

/-! What Appendices A and B of SP 800-38C assert of lengths and encodings, and the remaining examples. -/
namespace Standards.Sp80038c
variable {t q : ℕ}

theorem append_example : ([0, 0, 1] ++ [1, 0, 1, 1, 1] : Bits) = [0, 0, 1, 1, 0, 1, 1, 1] := rfl

theorem lg_example : Real.logb 2 (2 ^ 10) = 10 := by
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num

/-- The choice of `q` determines `n`. -/
theorem validNlen_iff [Parameters t q] (Nlen : ℕ) : validNlen q Nlen ↔ Nlen = 8 * (15 - q) := by
  have := Parameters.bounds t q
  simp [validNlen]; omega

theorem card_nonces [Parameters t q] : Nat.card {N : Bits // validNlen q len(N)} = 2 ^ (8 * (15 - q)) := by
  simp only [validNlen_iff (t := t)]
  exact (Nat.card_eq_fintype_card (α := List.Vector Bool _)).trans (by simp)

/-- A valid payload has fewer than `2^(8q - 4)` complete blocks.
With its last, incomplete block it can have that many. -/
theorem payload_blocks [Parameters t q] :
    (∀ Plen, validPlen q Plen → Plen / 128 < 2 ^ (8 * q - 4) ∧ ceilDiv Plen 128 ≤ 2 ^ (8 * q - 4)) ∧
      ∃ Plen, validPlen q Plen ∧ ceilDiv Plen 128 = 2 ^ (8 * q - 4) := by
  have := Parameters.bounds t q
  have e : 2 ^ (8 * q) = 16 * 2 ^ (8 * q - 4) := by rw [show 16 = 2 ^ 4 from rfl, ← pow_add]; congr; omega
  have := Nat.two_pow_pos (8 * q - 4)
  simp only [validPlen, ceilDiv, decide_eq_true_eq, e]
  exact ⟨fun _ _ => by omega, 8 * (16 * 2 ^ (8 * q - 4) - 1), by omega, by omega⟩

/-- The encoding 000 belongs to no permitted value of `t` or `q`. -/
theorem encodings_ne_zero [Parameters t q] (h h') :
    binary ((t - 2) / 2) 3 h ≠ #v[0, 0, 0] ∧ binary (q - 1) 3 h' ≠ #v[0, 0, 0] := by
  have := Parameters.bounds t q
  have zero : int (#v[0, 0, 0] : Vector Bool 3) = 0 := by decide
  constructor <;> intro e <;> rw [← e, int_binary] at zero <;> omega

/-- The first octet is 0xff in the second and third case only, and the reserved values do not occur. -/
theorem encoding_octets (a h) : let x := int ((encoding a h).take 16)
    (x / 256 = 0xff ↔ 2 ^ 16 - 2 ^ 8 ≤ a) ∧ x ≠ 0 ∧ ¬(0xff00 ≤ x ∧ x ≤ 0xfffd) := by
  have := int_take_encoding a h []
  simp only [List.append_nil] at this
  simp only [this]; split_ifs <;> omega

theorem Reserved_iff (lead : Vector Bool 16) : Reserved lead ↔ ∀ a h, int ((encoding a h).take 16) ≠ int lead := by
  have lt : int lead < 2 ^ 16 := by simpa using int_lt lead
  have e (a h) := List.append_nil _ ▸ int_take_encoding a h []
  refine ⟨fun r a h => by have := encoding_octets a h; unfold Reserved at r; omega, fun all => ?_⟩
  have h₁ := all 0xff00 (by omega); have h₂ := all (2 ^ 32) (by omega)
  rw [e] at h₁ h₂
  by_contra r
  unfold Reserved at r
  exact all (int lead) (by omega) (by rw [e, if_yes (by simp at h₁ h₂; omega)])

theorem padded_minimum (X : Bits) :
    ∃ k, IsLeast {k | 128 ∣ len(X) + k} k ∧ (padded X).flatten.toList = X ++ zeros k :=
  ⟨_, ⟨by simp [ceilDiv]; omega, fun k hk => by simp [ceilDiv] at *; omega⟩, flatten_padded X⟩

theorem blocksA_pos (A h) : 0 < (blocksA A h).1 ↔ A ≠ [] := by
  have := validAlen.sizes h
  rw [← List.length_pos_iff, blocksA]
  split
  · simp only; omega
  · simp only [ceilDiv, List.length_append]; omega

/-- The MAC lengths that Appendix A permits. -/
theorem permitted_Tlen (Tlen : ℕ) :
    (∃ t q, Parameters t q ∧ Tlen = 8 * t) ↔ 16 ∣ Tlen ∧ 32 ≤ Tlen ∧ Tlen ≤ 128 := by
  refine ⟨fun ⟨t, q, h, e⟩ => ?_, fun h => ⟨Tlen / 8, 2, ⟨?_, by simp⟩, by omega⟩⟩
  · have := h.t_mem; simp at this; omega
  · simp; omega

/-- With Appendix A and valid lengths, exactly one of the `2^Tlen` strings passes. -/
theorem existsUnique_tag [Parameters t q] (CIPH_K : Block → Block) (N A X : Bits)
    (h : validNlen q len(N) ∧ validAlen len(A) ∧ validPlen q len(X)) :
    ∃! T : Vector Bool (8 * t), (decryptionVerification CIPH_K (appendixA t q) N A (X ++ T)).isSome :=
  existsUnique_of_exists_of_unique (exists_tag CIPH_K N A X h) (tag_unique CIPH_K _ N A X)

theorem LongEnough_iff (Tlen MaxErrs : ℕ) (Risk : ℚ) (h) :
    LongEnough Tlen MaxErrs Risk h ↔ Tlen ≥ Real.logb 2 (MaxErrs / Risk) := by
  rw [ge_iff_le, Real.logb_le_iff_le_rpow one_lt_two (by have := h.1; have := h.2; positivity), Real.rpow_natCast]
  unfold LongEnough
  exact_mod_cast Iff.rfl

/-- The inequality asks for 30 bits in the first example, where 5.4 sets a floor of 32, and for 64 in the second. -/
theorem risk_examples : IsLeast {Tlen | LongEnough Tlen (2 ^ 10) (2 ^ (-20 : ℤ)) (by norm_num)} 30 ∧
    IsLeast {Tlen | LongEnough Tlen (2 ^ 32) (2 ^ (-32 : ℤ)) (by norm_num)} 64 := by
  have least (k : ℕ) : IsLeast {n : ℕ | (2 : ℚ) ^ k ≤ 2 ^ n} k :=
    ⟨le_refl ((2 : ℚ) ^ k), fun _ h => (pow_le_pow_iff_right₀ (one_lt_two (α := ℚ))).1 h⟩
  constructor
  · convert least 30 using 4; norm_num [LongEnough]
  · convert least 64 using 4; norm_num [LongEnough]

end Standards.Sp80038c
