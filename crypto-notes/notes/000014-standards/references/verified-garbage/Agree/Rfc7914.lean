import Agree.Rfc8018
import Standards.Rfc7914.Fast
import VerifiedGarbage.Spec.Scrypt

/-! RFC 7914. The outside functions take strings of any length and fill what is missing with zeros or empty strings.
The theorems are about strings of the lengths in the text. -/
namespace Agree.Rfc7914
open Standards Standards.Rfc7914 VG.Spec
open Standards.Rfc8017 (Positive)
open Agree.Rfc8018 (flatMap_range xorBytes)
variable {r N : Nat}

/-! ## 2 Parameters -/

theorem isPowerOfTwo (h : N ≠ 0) : N &&& (N - 1) = 0 ↔ N.isPowerOfTwo :=
  (Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.symm.trans (and_iff_right h)).symm

/-- All numbers. The outside condition leaves the upper bound on `dkLen` to PBKDF2. -/
theorem valid (N r p dkLen : Nat) : Scrypt.valid N r p dkLen ∧ dkLen ≤ (2 ^ 32 - 1) * 32 ↔ Parameters N r p dkLen := by
  simp only [Scrypt.valid, Parameters, Cost, and_assoc]
  exact and_congr_right fun h => by rw [isPowerOfTwo (by omega)]

/-! ## 3 Salsa20/8 core -/

/-- Every state. -/
theorem doubleRound (x : Vector Word 16) : Scrypt.doubleRound x = doubleround x := by
  have step (x) (a b c : Fin 16) (n) : Scrypt.step x a b c n = step a b c n x := rfl
  simp (disch := decide) only [Scrypt.doubleRound, step, doubleround, rowround, columnround, quarterround_eq]

/-- Every state. -/
theorem core (x : Vector Word 16) : Scrypt.core x = core x := by
  rw [Standards.Rfc7914.core, Scrypt.core, funext doubleRound]; rfl

/-- Every string of 64 octets. -/
theorem salsa (T : Vector Byte 64) : Scrypt.salsa T.toList = (Salsa T).toList := by
  have words : (Vector.ofFn fun j : Fin 16 => Scrypt.wordLE T.toList j) =
      .ofFn fun i : Fin 16 => BitVec.ofNat 32 (natOfBytesLE (block 4 T.toList ⟨i, by bound⟩)) := by
    ext i hi : 1
    have append {n} (x : BitVec n) (y : Byte) : (x ++ y).toNat = y.toNat + 256 * x.toNat := by
      rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]; omega
    have get (k : Nat) (h : k < 64) : T.toList.getD k 0 = T[k] := by simp [h]
    simp (disch := omega) only [Vector.getElem_ofFn, Scrypt.wordLE, get]
    simp [Fast.take_drop T i hi, natOfBytesLE, BitVec.toNat_eq, append]
    omega
  rw [Scrypt.salsa, words, core, Salsa, Scrypt.serialize]
  simp [Vector.flatten, Function.comp_def, List.flatMap_def, bytesLE]; rfl

/-! ## 4 scryptBlockMix -/

/-- Every block of a string of `128 * r` octets. -/
theorem blk (B : Vector Byte (128 * r)) (i : Nat) (h : i < 2 * r) : Scrypt.blk B.toList i = (blocks r B)[i].toList := by
  simp [Scrypt.blk, blocks]

/-- Every positive `r` and string of `128 * r` octets. -/
theorem blockMix (B : Vector Byte (128 * r)) (h) : Scrypt.blockMix r B.toList = (scryptBlockMix r B h).toList := by
  let f (X B : Vector Byte 64) := Salsa (X ^^^ B)
  have Ys (k i : Nat) (e : i + k = 2 * r) (X : Vector Byte 64) : Scrypt.blockMixYs B.toList X.toList (List.range' i k) =
      (List.range k).map fun j => ((((blocks r B).toList.drop i).take (j + 1)).foldl f X).toList := by
    induction k generalizing i X with
    | zero => rfl
    | succ k ih =>
      rw [List.range'_succ, Scrypt.blockMixYs, blk B i (by omega), xorBytes, salsa, ih _ (by omega),
        List.drop_eq_getElem_cons (i := i) (by simp; omega), List.range_succ_eq_map]
      simp [f]
  have get (i : Nat) (hi : i < 2 * r) : (Scrypt.blockMixYs B.toList (Scrypt.blk B.toList (2 * r - 1))
      (List.range (2 * r))).getD i [] = (Y f (blocks r B) i h).toList := by
    rw [blk B _ (by omega), List.range_eq_range', Ys _ _ (by omega)]; simp [hi, Y]
  rw [← flatten_blocks (scryptBlockMix ..), Vector.toList_cast, ← flatMap_range
    (fun k => (Y f (blocks r B) (if k < r then 2 * k else 2 * (k - r) + 1) h).toList) _
    fun k hk => by rw [getElem_scryptBlockMix], Nat.two_mul, List.range_add, List.flatMap_append, List.flatMap_map]
  simp only [Scrypt.blockMix]
  congr 1 <;> refine congrArg List.flatten (List.map_congr_left fun i hi => ?_) <;> simp at hi <;>
    rw [get _ (by omega)] <;> simp [hi, Nat.not_lt.2]

/-! ## 5 scryptROMix -/

/-- The same inputs. -/
theorem integerify (B : Vector Byte (128 * r)) (h) : Scrypt.integerify r B.toList = Integerify r B h := by
  rw [Scrypt.integerify, blk B _ (by omega)]; rfl

/-- Every `r` and `N` in the range of the text, and string of `128 * r` octets. -/
theorem roMix (B : Vector Byte (128 * r)) (h : Cost N r) : Scrypt.roMix r N B.toList = (scryptROMix r B N h).toList := by
  have := h.pos
  have iterate (n : Nat) : Nat.repeat (Scrypt.blockMix r) n B.toList = (Nat.repeat (scryptBlockMix r ·) n B).toList :=
    (repeat_hom Vector.toList (fun _ => (blockMix ..).symm) ..).symm
  have loop (n : Nat) (X : Vector Byte (128 * r)) :
      (Scrypt.mixLoop r N ((List.range N).map (Nat.repeat (Scrypt.blockMix r) · B.toList)) n X.toList).1 =
      ((List.range n).foldl (fun X _ => scryptBlockMix r
        (X ^^^ Nat.repeat (scryptBlockMix r ·) (Integerify r X % N) B)) X).toList := by
    induction n generalizing X with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, ← ih, ← blockMix, ← xorBytes, ← iterate, ← integerify]
      simp [Scrypt.mixLoop, Nat.mod_lt _ this.1]
  rw [Scrypt.roMix, Scrypt.roMixAux, iterate, loop, foldl_const, List.length_range, scryptROMix_eq]

/-! ## 6 scrypt -/

variable (P S : Bytes) (p dkLen : Nat)

/-- Every input that ours takes. -/
theorem pbkdf2HmacSha256 (c h) :
    Pbkdf2.pbkdf2HmacSha256 P S c dkLen = some (PBKDF2_HMAC_SHA256 P S c dkLen h).toList := by
  have := Rfc8018.pbkdf2HmacSha256 P S ⟨c, h.2.1⟩ ⟨dkLen, h.2.2.1⟩ (by have := h.1; omega)
  rwa [PBKDF2_HMAC_SHA256_eq] at this

/-- All parameters in the ranges of the text, and every passphrase and salt within the limit of SHA-256. -/
theorem scrypt (h hP) : Scrypt.scrypt P S N r p dkLen = some (scrypt P S N r p dkLen h hP).toList := by
  have := h.1.pos; have := h.2.2
  have : 0 < p * (128 * r) ∧ p * (128 * r) ≤ (2 ^ 32 - 1) * 32 :=
    ⟨Nat.mul_pos h.2.1.1 (by omega), (Nat.le_div_iff_mul_le (by omega)).1 h.2.1.2⟩
  rw [scrypt_eq P S h hP (by bound) (by simp [*]) (by bound), ← pbkdf2HmacSha256, Scrypt.scrypt,
    if_yes ((valid ..).2 h).1, Nat.mul_assoc, pbkdf2HmacSha256 P S _ 1 (by bound), ← flatMap_range]
  · rfl
  · intro i hi
    rw [Vector.getElem_ofFn, ← roMix]; rfl

/-- The outside function refuses exactly the parameters outside the ranges of the text. -/
theorem scrypt_none : Scrypt.scrypt P S N r p dkLen = none ↔ ¬Parameters N r p dkLen := by
  rw [← valid, Scrypt.scrypt]
  split
  · rename_i h
    have : ¬p * 128 * r > (2 ^ 32 - 1) * 32 := by
      have : 0 < r := Nat.pos_of_ne_zero fun e => by have := h.1; have := h.2.2.1; simp [e] at *; omega
      have := (Nat.le_div_iff_mul_le (by omega)).1 h.2.2.2.2.1
      rw [Nat.mul_assoc]; omega
    simp [Pbkdf2.pbkdf2HmacSha256, Pbkdf2.pbkdf2, *]
  · simp [*]

/-! ## 7 ASN.1 syntax -/

/-- Every positive `N` and `dkLen`, all `r` and `p`, and the same passphrases and salts, with the refusals. -/
theorem KDF (N dkLen : Positive) (hP : Takes P S) :
    Scrypt.scrypt P S N r p dkLen = (scrypt.KDF r p P S N dkLen).map (·.toList) := by
  by_cases h : Parameters N r p dkLen
  · rw [scrypt P S p dkLen h hP, scrypt.KDF, dif_yes ⟨h, hP⟩]; rfl
  · rw [(scrypt_none ..).2 h, scrypt.KDF, dif_no (h ·.1)]; rfl

end Agree.Rfc7914
