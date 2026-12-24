import NoisyXor.Pads.Round

/-! # All the rounds

We start from a uniform matrix with addresses of `2 ^ (e + 2) * f` bits, where `f` is the length of a block, and each round
doubles the length of the addresses. One long step would not do, since a noisy lookup matrix with a large ratio of
addresses to pointers has too many lookups. The paper lists the same rounds in the opposite order. -/

noncomputable section
namespace NoisyXor.Pads
open Complexity Cryptography
open LpnObfuscation (two_pow_le)

variable {G : GateSet} {K T H e z n f r I loss top : ℕ} [NeZero T] {δ : ℝ}

/-- Each round costs `loss` levels, and multiplies the numbers of products and of errors by `2 ^ (2 z + 1)`. -/
theorem hasThreeParts_of_rounds (hf : z ≤ f) (hδ : 0 ≤ δ) (vectors : 2 ^ (2 ^ (e + 2) * f) ≤ r)
    (identity : ∀ l, f ≤ l → l ≤ n → Nonempty (Identity K T l f (2 ^ e * l) z))
    (matrix : ∀ l, f ≤ l → 2 ^ (e + 2) * l ≤ 2 * n → ∀ L ≤ top,
      ∃ ν ≤ 2 ^ z, ∃ M : NoisyMatrix (2 ^ (e + 2) * l) l K ν H, M.Secure G L (2 ^ (2 * z) * δ))
    (pointers : 2 * z + 2 * (K * n) + 4 ≤ loss) (blocks : f * (I * T + 1) ≤ loss) :
    ∀ i ≤ I, ∀ N ≤ n, N ≤ 2 ^ i * (2 ^ (e + 2) * f) → ∀ L, L + i * loss ≤ top →
      ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P), Fintype.card P ≤ i * T + 1 ∧
        HasThreeParts G P f (Str N) (2 ^ (H + i * (2 * z + 1))) r (2 ^ (i * (2 * z + 1)) * δ) L := by
  intro i
  induction i with
  | zero =>
    intro _ N _ short L _
    obtain ⟨number⟩ : Nonempty (Str N ↪ Fin r) :=
      Function.Embedding.nonempty_of_card_le (by simpa using (two_pow_le (by simpa using short)).trans vectors)
    exact ⟨Unit, inferInstance, inferInstance, by simp,
      hasThreeParts_uniform.mono number (Nat.zero_le _) (by positivity) le_rfl⟩
  | succ i ih =>
    intro hi N hN short L level
    simp only [add_one_mul] at level ⊢
    obtain done | long := le_or_gt N (2 ^ i * (2 ^ (e + 2) * f))
    · obtain ⟨P, _, _, few, parts⟩ := ih (by omega) N hN done L (by omega)
      exact ⟨P, inferInstance, inferInstance, by omega, parts.mono (.refl _) (two_pow_le (by omega))
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hδ) le_rfl⟩
    -- The new addresses have `4 m` bits and the old ones `2 m`, where the identity produces `m = 2 ^ e * l` bits.
    obtain ⟨l, hl⟩ : ∃ l, l = 2 ^ i * (2 * f) := ⟨_, rfl⟩
    have old_length : 2 ^ i * (2 ^ (e + 2) * f) = 2 * (2 ^ e * l) := by rw [hl]; ring
    have new_length : 2 ^ (e + 2) * l = 4 * (2 ^ e * l) := by ring
    have f_le : 2 * f ≤ l := hl ▸ Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)
    have l_le : l ≤ 2 ^ e * l := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e)
    rw [pow_succ', mul_assoc] at short
    obtain ⟨P, _, _, few, parts⟩ := ih (by omega) (2 * (2 ^ e * l)) (by omega) old_length.ge (L + loss) (by omega)
    obtain ⟨ν, hν, M, secure⟩ := matrix l (by omega) (by omega) (L + loss) (by omega)
    obtain ⟨identity⟩ := identity l (by omega) (by omega)
    have reads : ν * 2 ^ z ≤ 2 ^ (2 * z) := by rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ hν
    obtain ⟨write⟩ : Nonempty (ShortAddress ν z (2 ^ e * l) ↪ Str (2 * (2 ^ e * l))) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ reads).trans ((pow_add ..).ge.trans (two_pow_le (by omega)))
    obtain ⟨pad⟩ : Nonempty (Str N ↪ Str (2 ^ (e + 2) * l)) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact two_pow_le (by omega)
    have few_lookups := Nat.mul_le_mul_left K (show l ≤ n by omega)
    have all_rounds := Nat.mul_le_mul_right T hi
    have few_blocks := Nat.mul_le_mul_left f (show T + Fintype.card P ≤ I * T + 1 by rw [add_one_mul] at all_rounds; omega)
    have longer := (parts.mono write le_rfl le_rfl le_rfl).round (L := L) identity secure hν (by omega) (by omega)
    refine ⟨Fin T ⊕ P, inferInstance, inferInstance, by rw [Fintype.card_sum, Fintype.card_fin]; omega,
      longer.mono pad ?_ ?_ le_rfl⟩
    · exact (Nat.mul_le_mul reads (Nat.add_le_add_right (two_pow_le (Nat.le_add_right H (i * (2 * z + 1)))) _)).trans
        (le_of_eq (by ring))
    · have reads : ((ν * 2 ^ z : ℕ) : ℝ) ≤ 2 ^ (2 * z) := by exact_mod_cast reads
      have grown : δ ≤ 2 ^ (i * (2 * z + 1)) * δ := le_mul_of_one_le_left hδ (one_le_pow₀ one_le_two)
      exact (add_le_add (mul_le_mul_of_nonneg_left grown (by positivity))
        (mul_le_mul_of_nonneg_right reads (hδ.trans grown))).trans (le_of_eq (by ring))

end NoisyXor.Pads
