import Standards.Rfc8018.Lemmas
import Standards.Sp800132.Lemmas
import Theorems.Fips198

/-! On whole bytes, PBKDF is PBKDF2 of RFC 8018, which replaces the RFC 2898 that the text cites. -/
namespace Standards.Sp800132
open Fips198 Rfc8018
open Rfc8017 (Positive)

private theorem getElem_of_eq {n} {X : Vector Bool (8 * n)} {x : Vector Byte n} (e : X.toList = bitsOfBytesMsb x)
    (k : Nat) (lt : k < 8 * n) : X[k] = x[k / 8][7 - k % 8] := by
  rw [← Vector.getElem_toList (by simpa), List.getElem_of_eq e, getElem_bitsOfBytesMsb, Vector.getElem_toList]

variable {B L max : Nat} (H : HashFunction B L) (hm : 8 * max ≤ 2 ^ B) (sizes : 0 < L ∧ L ≤ B ∧ B + L < max)
  (P S : Bytes)

/-- HMAC over `H` as RFC 8018 takes it. -/
abbrev prf : PRF := HMAC.PRF (.ofBitsMsb B L max (fun M _ => H M) sizes)

private theorem HMAC_eq {X : Bits} {Y : Bytes} (e : X = bitsOfBytesMsb Y) (hK h h') :
    (HMAC bitsMsb (@H) (bitsOfBytesMsb P) X hK h).toList = bitsOfBytesMsb (prf (@H) hm sizes P Y h') := by
  subst e; exact HMAC_Msb (@H) hm sizes P Y hK h (by bound)

private theorem U_eq (i h h') (j : Nat) : (U (@H) (bitsOfBytesMsb P) (bitsOfBytesMsb S) i h (j + 1)).val =
    bitsOfBytesMsb (Rfc8018.U (prf (@H) hm sizes) P S i h' (j + 1))[j] := by
  induction j with
  | zero =>
    rw [getElem_U_zero]
    exact HMAC_eq (@H) hm sizes P (by simp [U, INT, Int, bitsOfBytesMsb_bytesBE]) ..
  | succ j ih =>
    rw [getElem_U_succ]
    exact HMAC_eq (@H) hm sizes P (by rw [ih, getElem_U_of_lt _ _ _ (show j < j + 1 + 1 by omega)]) ..

theorem T_eq_F (c : Positive) (i h h') : (T (@H) (bitsOfBytesMsb P) (bitsOfBytesMsb S) c i h).toList =
    bitsOfBytesMsb (F (prf (@H) hm sizes) P S c i h') := by
  have xor {n} (X Y : Vector Bool (8 * n)) (x y : Vector Byte n) (e : X.toList = bitsOfBytesMsb x)
      (e' : Y.toList = bitsOfBytesMsb y) : (X ^^^ Y).toList = bitsOfBytesMsb (x ^^^ y).toList :=
    List.ext_getElem (by simp) fun k lt _ => by
      rw [Vector.getElem_toList, getElem_xor, getElem_of_eq e, getElem_of_eq e']; simp [getElem_bitsOfBytesMsb]
  obtain ⟨c, hc⟩ := c
  obtain ⟨c, rfl⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
  induction c with
  | zero =>
    rw [F_one, ← getElem_U_zero _ P S (h := h') Nat.one_pos, ← U_eq (@H) hm sizes P S i h, T_succ, T_zero]
    exact congrArg _ (by ext; simp)
  | succ c ih =>
    rw [T_succ, F_succ _ P S ⟨c + 1, by omega⟩]
    exact xor _ _ _ _ (ih _) (U_eq (@H) hm sizes P S i h h' (c + 1))

/-- The two functions give the same key or both refuse, wherever both take the password and the salt. -/
theorem PBKDF_eq_PBKDF2 [NeZero (8 * L)] (c dkLen : Positive) (hk h) (h' : P.length < max ∧ S.length + 4 < max - B) :
    (PBKDF (@H) c (bitsOfBytesMsb P) (bitsOfBytesMsb S) (8 * dkLen) hk h).map (·.toList) =
      (PBKDF2 (prf (@H) hm sizes) P S c dkLen).map (bitsOfBytesMsb ·.toList) := by
  have some := isSome_PBKDF (@H) _ _ c _ hk h
  have some' := isSome_PBKDF2 (prf (@H) hm sizes) P S c dkLen
  cases e : PBKDF .. <;> cases e' : PBKDF2 .. <;> simp [e, e', h'] at some some' ⊢ <;> try omega
  refine List.ext_getElem (by simp) fun k lt _ => ?_
  have lt : k < 8 * dkLen := by simpa using lt
  have : k / (8 * L) < 2 ^ 32 - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have div : k / 8 / L = k / (8 * L) := Nat.div_div_eq_div_mul ..
  rw [Vector.getElem_toList, getElem_PBKDF (@H) _ _ c _ e k lt ⟨h, by omega⟩, getElem_bitsOfBytesMsb, Vector.getElem_toList,
    getElem_PBKDF2 _ P S e' _ (by omega) ⟨h'.1, h'.2, by simp only [div]; omega⟩,
    getElem_of_eq (n := L) (T_eq_F (@H) hm sizes P S c (k / (8 * L) + 1) _ ⟨h'.1, h'.2, by omega⟩)]
  simp only [div, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- The premises hold for SHA-256 on every password and salt within its limit. -/
theorem PBKDF_SHA256 (c dkLen : Positive) (hk : 14 ≤ dkLen.val ∧ 16 ≤ S.length)
    (h : P.length < 2 ^ 61 ∧ S.length + 4 < 2 ^ 61 - 64) :
    (PBKDF (B := 64) (L := 32) (@Fips180.SHA256) c (bitsOfBytesMsb P) (bitsOfBytesMsb S) (8 * dkLen) (by bound)
      (by simp [Takes]; omega)).map (·.toList) =
      (PBKDF2 (HMAC.PRF Fips180.SHA256.bytes) P S c dkLen).map (bitsOfBytesMsb ·.toList) := by
  have := PBKDF_eq_PBKDF2 (B := 64) (L := 32) (max := 2 ^ 61) (@Fips180.SHA256) (by decide) (by decide) P S c dkLen
    (by bound) (by simp [Takes]; omega) h
  exact this

end Standards.Sp800132
