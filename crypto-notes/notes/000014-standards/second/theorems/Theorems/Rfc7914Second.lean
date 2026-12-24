import Standards.Rfc7914Second
import Theorems.Rfc8018Second

/-! # RFC 7914, second text: the definitions as mathematics, and in the words of the steps -/
namespace Standards.Rfc7914Second
open Rfc8018Second
variable {r : Nat}

/-- The bounds of Section 2, with divisions in the rational numbers. -/
theorem Parameters.of_isSome (N r p dkLen : Nat) : (Parameters.of N r p dkLen).isSome ↔
    (1 < N ∧ (∃ e, N = 2 ^ e) ∧ N < 2 ^ (128 * r / 8)) ∧
    (0 < p ∧ (p : ℚ) ≤ (2 ^ 32 - 1) * 32 / (128 * r)) ∧ 0 < dkLen ∧ dkLen ≤ (2 ^ 32 - 1) * 32 := by
  have cost : (N = 2 ^ N.log2 ∧ 0 < N.log2 ∧ N.log2 < 16 * r) ↔
      1 < N ∧ (∃ e, N = 2 ^ e) ∧ N < 2 ^ (128 * r / 8) := by
    rw [show 128 * r / 8 = 16 * r by omega]
    constructor
    · rintro ⟨e, h, h'⟩
      exact ⟨e ▸ Nat.one_lt_two_pow (by omega), ⟨_, e⟩, e ▸ Nat.pow_lt_pow_right (by decide) h'⟩
    · rintro ⟨h, ⟨e, rfl⟩, h'⟩
      rw [Nat.log2_two_pow]
      exact ⟨rfl, Nat.pos_of_ne_zero (Nat.one_lt_two_pow_iff.1 h), (Nat.pow_lt_pow_iff_right (by decide)).1 h'⟩
  rw [← cost, of, Option.isSome_dite]
  refine and_congr_right fun h => and_congr_left' (and_congr_right' ?_)
  rw [le_div_iff₀ (by have : 0 < r := by omega
                      positivity)]
  norm_num; norm_cast

theorem Parameters.of_eq {N r p dkLen : Nat} {x} (e : Parameters.of N r p dkLen = some x) :
    x.cost.N = N ∧ x.r = r ∧ x.p = p ∧ x.dkLen = dkLen := by
  unfold of at e; split at e <;> cases e
  next h => exact ⟨h.1.1.symm, rfl, rfl, rfl⟩

theorem getElem_matrix (X : Block) (i j : Fin 4) :
    (matrix X)[i][j].toNat = X.toNat / 2 ^ (32 * (4 * i.val + j.val)) % 2 ^ 32 := by
  simp [matrix, Nat.shiftRight_eq_div_pow]

/-- `B'` has the blocks of `Y` with even index, then those with odd index. -/
theorem map_shuffle : (List.finRange (2 * r)).map (shuffle · |>.val) =
    (List.range r).map (2 * ·) ++ (List.range r).map (2 * · + 1) := by
  refine List.ext_getElem (by simp; omega) fun a _ _ => ?_
  simp [shuffle, List.getElem_append]; split <;> simp

theorem shuffle_bijective : Function.Bijective (shuffle (r := r)) :=
  Finite.injective_iff_bijective.1 fun a b e => by
    simp only [shuffle, Fin.ext_iff] at *; split at e <;> split at e <;> simp at e <;> omega

/-- 4, for any sequence `X` that satisfies the equations of steps 1 and 2, where `Y[i]` is `X (i + 1)`. -/
theorem scryptBlockMix_steps (B : Blocks r) (h : 0 < r) (X : ℕ → Block) (first : X 0 = B[2 * r - 1])
    (next : ∀ i : Fin (2 * r), X (i + 1) = Salsa (X i ^^^ B[i])) (a : Fin (2 * r)) :
    (scryptBlockMix B)[a] = X (shuffle a + 1) := by
  have (i : Nat) (hi : i ≤ 2 * r) : (B.toList.take i).foldl (fun X B => Salsa (X ^^^ B)) B[2 * r - 1] = X i := by
    induction i with
    | zero => exact first.symm
    | succ i ih =>
      rw [List.take_succ_eq_append_getElem (by simpa), List.foldl_append, ih (by omega), next ⟨i, hi⟩]; rfl
  simp [scryptBlockMix, List.getElem_scanl, this _ (shuffle a).isLt]

/-- 5, for any sequences `V` and `X` that satisfy the equations of the steps. -/
theorem scryptROMix_steps (cost : Cost r) (B : Blocks r) (h : 0 < r) (V X : ℕ → Blocks r) (hV₀ : V 0 = B)
    (hV : ∀ i, V (i + 1) = scryptBlockMix (V i)) (hX₀ : X 0 = V cost.N)
    (hX : ∀ i, X (i + 1) = scryptBlockMix (Vector.zipWith (· ^^^ ·) (X i) (V (Integerify (X i) % cost.N)))) :
    scryptROMix cost B = X cost.N := by
  have e (j : Nat) : (scryptBlockMix · h)^[j] B = V j := by
    induction j <;> simp_all [Function.iterate_succ_apply', -Function.iterate_succ]
  simp only [scryptROMix, getElem_orbit, e, val_mod, ← hX₀, ← Int.natCast_emod, Int.toNat_natCast]
  suffices ∀ n, Nat.repeat _ n (X 0) = X n from this _
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.repeat, ih, hX]

/-- With parameters within the bounds, scrypt fails only where SHA-256 has no value. -/
theorem scrypt_eq_ok (x : Parameters) (S P : Bytes) (hP : P.length < 2 ^ 61) (hS : S.length + 68 < 2 ^ 61) :
    ∃ DK, scrypt x S P = pure DK := by
  have ok (S : Bytes) (hS : S.length + 68 < 2 ^ 61) (c n : Positive) (h : n.val ≤ (2 ^ 32 - 1) * 32) :
      ∃ DK, PBKDF2_HMAC_SHA256 P S c n = pure DK := by
    have := PBKDF2_eq (HMAC Fips180.SHA256.bytes) (P := P) (S := S) (dif_yes hP _ _)
      (show _ < 2 ^ 61 - 64 by omega) c n h _ h
    rw [PBKDF2_HMAC_SHA256]; cases e : PBKDF2 _ P S c n with
    | ok DK => exact ⟨DK, rfl⟩
    | error => rw [e] at this; cases this
  obtain ⟨B, e⟩ := ok S hS ⟨1, by decide⟩ ⟨x.p * (128 * x.r), Nat.mul_pos x.p.2 (by have := x.cost.bounds; omega)⟩ x.p_le
  rw [scrypt, e]
  exact ok _ (by have := x.p_le; simp; omega) _ _ x.dkLen_le

end Standards.Rfc7914Second
