import Agree.Fips197
import Standards.Sp80038d.Lemmas
import VerifiedGarbage.Spec.Gcm

/-! SP 800-38D. An outside block `x` is the block `bitsMsb x`, and an outside string `X` of bytes is the string
`bitsOfBytesMsb X`. The outside cipher `ciph` and `CIPH_K` are any pair that agrees under this reading. -/
namespace Agree.Sp80038d
open Standards Standards.Sp80038d
open VG.Spec

private theorem xor (x y : Gcm.Block) : bitsMsb (x ^^^ y) = bitsMsb x ^^^ bitsMsb y := by ext i hi; simp

private theorem zero : bitsMsb (0 : Gcm.Block) = zeros 128 := by ext i hi; simp

/-- Every string of 16 bytes. -/
theorem ofBytes (X : Bytes) (h : X.length = 16) : (bitsMsb (Gcm.ofBytes X)).toList = bitsOfBytesMsb X := by
  have : X.foldl (fun a b => 256 * a + b.toNat) 0 = natOfBitsMsb (first 128 (bitsOfBytesMsb X)).toList := by
    rw [toList_first, List.take_of_length_le (by simp [h]), natOfBitsMsb_bitsOfBytesMsb, natOfBytesBE, natOfBytesLE,
      List.foldr_reverse]
    simp only [Nat.add_comm]
  rw [Gcm.ofBytes, this, bitsMsb_ofNat_natOfBitsMsb, toList_first, List.take_of_length_le (by simp [h])]

/-- Every block. -/
theorem toBytes (x : Gcm.Block) : bitsOfBytesMsb (Gcm.toBytes x) = (bitsMsb x).toList := by
  rw [← bitsOfBytesMsb_bytesBE (n := 16)]
  exact congrArg _ (List.ext_getElem (by simp [Gcm.toBytes]) (by simp [Gcm.toBytes, bytesBE, bytesLE]))

/-- Every block. -/
theorem inc32 (x : Gcm.Block) : bitsMsb (Gcm.inc32 x) = inc 32 (bitsMsb x) := by
  have low : LSB 32 (bitsMsb x) = bitsMsb (x.extractLsb' 0 32) := by
    ext i hi; simp [← BitVec.getLsbD_eq_getElem, show 31 - i < 32 by omega]; congr 1; omega
  have high : MSB 96 (bitsMsb x) = bitsMsb (x.extractLsb' 32 96) := by
    ext i hi; simp [← BitVec.getLsbD_eq_getElem, show 95 - i < 96 by omega]; congr 1; omega
  simp only [Gcm.inc32, inc, low, high, binary, int, natOfBitsMsb, Vector.cast_rfl]
  refine (bitsMsb_append (x.extractLsb' 32 96) (x.extractLsb' 0 32 + 1)).trans ?_
  refine congrArg (fun y : BitVec 32 => bitsMsb (x.extractLsb' 32 96) ++ bitsMsb y) (BitVec.eq_of_toNat_eq ?_)
  simp [bitsMsb, Standards.natOfBitsLsb_bitsLsb, BitVec.toNat_add]
  omega

private theorem range (n : Nat) : List.range n = (List.finRange n).map (·.val) := List.ext_getElem (by simp) (by simp)

theorem R : bitsMsb Gcm.R = R := by decide +kernel

/-- Every pair of blocks. -/
theorem mul (x y : Gcm.Block) : bitsMsb (Gcm.mul x y) = bitsMsb x • bitsMsb y := by
  have shift (v : Gcm.Block) : bitsMsb (v >>> 1) = shiftRight (bitsMsb v) := by
    ext i hi; rcases i with _ | i <;> simp [getElem_shiftRight, ← BitVec.getLsbD_eq_getElem]; congr 1; omega
  have last (v : Gcm.Block) : LSB 1 (bitsMsb v) = #v[v.getLsbD 0] := by ext i hi; simp [show i = 0 by omega]
  have loop (l : List (Fin 128)) (z v : Gcm.Block) : bitsMsb (l.foldl (fun (s : Gcm.Block × Gcm.Block) (i : Fin 128) =>
      (if x.getMsbD i then s.1 ^^^ s.2 else s.1, if s.2.getLsbD 0 then s.2 >>> 1 ^^^ Gcm.R else s.2 >>> 1)) (z, v)).1 =
      (l.foldl (fun (s : Block × Block) i => (if (bitsMsb x)[i] = 0 then s.1 else s.1 ^^^ s.2,
        if LSB 1 s.2 = #v[0] then shiftRight s.2 else shiftRight s.2 ^^^ Standards.Sp80038d.R)) (bitsMsb z, bitsMsb v)).1 := by
    induction l generalizing z v with
    | nil => rfl
    | cons i l ih =>
      have : (bitsMsb x)[i] = x.getMsbD i := by simp [BitVec.getMsbD, ← BitVec.getLsbD_eq_getElem]
      simp only [List.foldl_cons, ih, this, last]
      cases x.getMsbD i <;> cases v.getLsbD 0 <;> simp [xor, shift, R]
  simp only [Standards.Sp80038d.mul, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, ← zero, ← loop]
  rw [Gcm.mul, range, List.foldl_map]

/-- Every string of whole blocks but the empty one, which the text does not hash. -/
theorem ghash (H : Gcm.Block) (X : Bytes) {Y : Bits} (e : bitsOfBytesMsb X = Y) (h) :
    bitsMsb (Gcm.ghash H (Gcm.blocks X)) = GHASH (bitsMsb H) Y h := by
  subst e
  have range : List.range (X.length / 16) = (List.finRange (len(bitsOfBytesMsb X) / 128)).map (·.val) :=
    List.ext_getElem (by simp; omega) (by simp)
  rw [GHASH_eq, Gcm.ghash, Gcm.ghashFrom, Gcm.blocks, range, List.map_map, List.foldl_map, ← zero]
  refine (List.foldl_hom bitsMsb fun y i => ?_).symm
  have := i.isLt
  rw [mul, xor]
  refine congrArg (fun b => (bitsMsb y ^^^ b) • bitsMsb H) (Vector.toList_inj.1 ?_)
  rw [Function.comp, ofBytes _ (by simp at *; omega), bitsOfBytesMsb_take, bitsOfBytesMsb_drop, toList_block,
    ← Nat.mul_assoc]

variable {ciph : Gcm.Block → Gcm.Block} {CIPH_K : Block → Block} (hc : ∀ x, bitsMsb (ciph x) = CIPH_K (bitsMsb x))
include hc

/-- Every string of bytes. -/
theorem gctr (icb : Gcm.Block) (X : Bytes) :
    bitsOfBytesMsb (Gcm.gctr ciph icb X) = (GCTR CIPH_K (bitsMsb icb) (bitsOfBytesMsb X)).toList := by
  have count (i : Nat) : bitsMsb (Nat.repeat Gcm.inc32 i icb) = counter i (bitsMsb icb) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Nat.repeat, inc32, ih]; rfl
  have zip (X Y : Bytes) : bitsOfBytesMsb (List.zipWith (· ^^^ ·) X Y) =
      List.zipWith (· ^^ ·) (bitsOfBytesMsb X) (bitsOfBytesMsb Y) :=
    List.ext_getElem (by simp [Nat.mul_min_mul_left]) fun i _ _ => by simp [getElem_bitsOfBytesMsb]
  have stream (n k : Nat) : bitsOfBytesMsb (((List.range' k n).map fun i => ciph (Nat.repeat Gcm.inc32 i icb)).flatMap Gcm.toBytes) =
      (List.range (128 * n)).map fun i => (CIPH_K (counter (k + i / 128) (bitsMsb icb)))[i % 128]'(Nat.mod_lt _ (by decide)) := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [List.range'_succ, List.map_cons, List.flatMap_cons, bitsOfBytesMsb_append, ih, toBytes, hc, count]
      refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
      simp only [List.getElem_append, Vector.length_toList, List.getElem_map, List.getElem_range, Vector.getElem_toList]
      split
      · simp only [show k + i / 128 = k by omega, show i % 128 = i by omega]
      · simp only [show k + 1 + (i - 128) / 128 = k + i / 128 by omega, show (i - 128) % 128 = i % 128 by omega]
  rw [Gcm.gctr, zip, Gcm.keystream, List.range_eq_range', stream]
  exact List.ext_getElem (by simp; omega) fun i _ _ => by simp [getElem_GCTR]

omit hc

private theorem zeros' (k : Nat) : bitsOfBytesMsb (Gcm.zeros k) = (zeros (8 * k)).toList :=
  List.ext_getElem (by simp [Gcm.zeros]) fun i _ _ => by simp [Gcm.zeros, getElem_bitsOfBytesMsb]

/-- Every number below `2^64`. The outside function reduces larger ones. -/
theorem be64 (x : Nat) (h : x < 2 ^ 64) : bitsOfBytesMsb (Gcm.be64 x) = (binary x 64 h).toList := by
  rw [binary, ← bitsOfBytesMsb_bytesBE (n := 8)]; congr 1
  refine List.ext_getElem (by simp [Gcm.be64]) fun i _ hi => ?_
  simp at hi
  apply BitVec.eq_of_toNat_eq
  simp [Gcm.be64, bytesBE, bytesLE, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

private theorem pad (X : Bytes) (k : Nat) : bitsOfBytesMsb (Gcm.zeros (Gcm.padLen X.length + k)) =
    (zeros (128 * ceilDiv len(bitsOfBytesMsb X) 128 - len(bitsOfBytesMsb X) + 8 * k)).toList := by
  rw [zeros', Vector.toList_replicate, Vector.toList_replicate]; congr 1; simp only [Gcm.padLen, ceilDiv, length_bitsOfBytesMsb]; omega

private theorem length (X : Bytes) (h) :
    bitsOfBytesMsb (Gcm.be64 (8 * X.length)) = (binary len(bitsOfBytesMsb X) 64 h).toList := by
  rw [← length_bitsOfBytesMsb, be64]

/-- Every IV of fewer than `2^61` bytes. -/
theorem j0 (H : Gcm.Block) (IV : Bytes) (h) : bitsMsb (Gcm.j0 H IV) = J₀ (bitsMsb H) (bitsOfBytesMsb IV) h := by
  rw [Gcm.j0, J₀]
  split
  · rw [dif_yes (by simp [*])]; apply Vector.toList_inj.1
    rw [ofBytes _ (by simp [*]), toList_first, List.take_of_length_le (by simp [*]), bitsOfBytesMsb_append,
      List.append_assoc, show bitsOfBytesMsb [0, 0, 0, 1] = (zeros 31).toList ++ [1] by decide +kernel]
  · rw [dif_no (by simp; omega)]
    exact ghash _ _ (by simp only [bitsOfBytesMsb_append, pad, length _ h]) _

include hc

/-- The tag, for strings of fewer than `2^61` bytes and the seven tag lengths of 5.2.1.2. -/
theorem fullTag (t : Nat) [TagLength (8 * t)] (IV C A : Bytes) (h) :
    bitsOfBytesMsb ((Gcm.fullTag ciph (ciph 0) IV A C).take t) =
      (tag CIPH_K (8 * t) (bitsOfBytesMsb IV) (bitsOfBytesMsb C) (bitsOfBytesMsb A) h).toList := by
  rw [tag, MSB, toList_first, ← zero, ← hc, ← j0, ← ghash _ _ ?_, ← toBytes, ← gctr hc, ← bitsOfBytesMsb_take]; rfl
  simp only [bitsOfBytesMsb_append, ← length _ h.2.1, ← length _ h.2.2]
  rw [show bitsOfBytesMsb (Gcm.zeros (Gcm.padLen A.length)) = _ from pad A 0,
    show bitsOfBytesMsb (Gcm.zeros (Gcm.padLen C.length)) = _ from pad C 0]; rfl

variable (L : Supported) (t : Nat) [TagLength (8 * t)]

/-- Every IV, plaintext and additional data of supported lengths, and the seven tag lengths of 5.2.1.2. The outside
function leaves the check of lengths to its caller. -/
theorem encrypt (IV P A : Bytes) (h) :
    (Gcm.encrypt ciph t IV P A).map bitsOfBytesMsb bitsOfBytesMsb =
      (GCM_AE CIPH_K L (8 * t) (bitsOfBytesMsb IV) (bitsOfBytesMsb P) (bitsOfBytesMsb A) h).map (·.toList) (·.toList) := by
  have C := gctr hc (Gcm.inc32 (Gcm.j0 (ciph 0) IV)) P
  rw [inc32, j0 _ _ (L.lt h).1, hc, zero] at C
  rw [Gcm.encrypt_eq, Gcm.encryptWith, GCM_AE_eq]
  simp only [Prod.map, ← C]
  rw [fullTag hc]

/-- Every IV, ciphertext and additional data of supported lengths, every string as the tag, and the seven tag
lengths. The outside function omits step 1, so that for other lengths `GCM_AD` fails and it need not. -/
theorem decryptWith (IV C A T : Bytes) (h : L.IV (8 * IV.length) ∧ L.P (8 * C.length) ∧ L.A (8 * A.length)) :
    (Gcm.decryptWith ciph (ciph 0) t IV C A T).map bitsOfBytesMsb = (GCM_AD CIPH_K L (8 * t) (bitsOfBytesMsb IV)
      (bitsOfBytesMsb C) (bitsOfBytesMsb A) (bitsOfBytesMsb T)).map (·.toList) := by
  simp only [← length_bitsOfBytesMsb] at h
  rw [GCM_AD_eq, dif_yes h, ← fullTag hc, Gcm.decryptWith]
  split
  next e => rw [if_yes (congrArg _ e.symm), Option.map_some, Option.map_some, gctr hc, inc32, j0 _ _ (L.lt h).1, hc, zero]
  next e => rw [if_no fun e' => e (bitsOfBytesMsb_inj e').symm]; rfl

omit hc

/-- An example of such lengths: the empty IV, with the tag that the outside function computes. -/
theorem emptyIV (H : Gcm.Block) (C A : Bytes) (C' A' T' : Bits) :
    (Gcm.decryptWith ciph H t [] C A ((Gcm.fullTag ciph H [] A C).take t)).isSome ∧
      GCM_AD CIPH_K L (8 * t) [] C' A' T' = none := by
  rw [GCM_AD_eq, dif_no fun h => Nat.not_succ_le_zero _ (L.permittedIV _ h.1).1]; simp [Gcm.decryptWith]

/-- The outside test of tag lengths, in bytes, accepts those of 5.2.1.2 and six more. -/
theorem tagLenOk (t : Nat) : Gcm.tagLenOk t ↔ TagLength (8 * t) ∨ t ∈ [5, 6, 7, 9, 10, 11] := by
  have : TagLength (8 * t) ↔ 8 * t ∈ [128, 120, 112, 104, 96, 64, 32] := ⟨(·.mem), (⟨·⟩)⟩
  simp [this, Gcm.tagLenOk]; omega

open Fips197 in
/-- The outside AES on blocks, for every key of 16, 24 or 32 bytes. -/
theorem aes {Nk Nr : Nat} [Combination Nk Nr] (key : Vector Byte (4 * Nk)) (x : Gcm.Block) :
    bitsMsb (Gcm.aes key.toList x) =
      first 128 (bitsOfBytesMsb (CIPHER (bytesOfBitsMsb (n := 16) (bitsMsb x)) Nr (KEYEXPANSION Nk key))) := by
  have : (Vector.ofFn fun i : Fin 16 => (Gcm.toBytes x).getD i 0) = bytesOfBitsMsb (n := 16) (bitsMsb x) := by
    apply Vector.toList_inj.1; apply bitsOfBytesMsb_inj
    rw [bitsOfBytesMsb_bytesOfBitsMsb, ← toBytes]; rfl
  apply Vector.toList_inj.1
  rw [Gcm.aes, Gcm.aesWith, ofBytes _ (by simp), this, Vector.length_toList, show 4 * Nk / 4 = Nk by omega,
    (Agree.Fips197.aes _ key).1, toList_first, List.take_of_length_le (by simp)]

open Fips197 in
/-- AES-GCM, on the inputs of `encrypt` and `aes`. -/
theorem aesGcmEncrypt {Nk Nr : Nat} [Combination Nk Nr] (key : Vector Byte (4 * Nk)) (IV P A : Bytes) (h) :
    (Gcm.aesGcmEncrypt key.toList t IV P A).map bitsOfBytesMsb bitsOfBytesMsb =
      (GCM_AE (fun X => first 128 (bitsOfBytesMsb (CIPHER (bytesOfBitsMsb (n := 16) X) Nr (KEYEXPANSION Nk key))))
        L (8 * t) (bitsOfBytesMsb IV) (bitsOfBytesMsb P) (bitsOfBytesMsb A) h).map (·.toList) (·.toList) :=
  encrypt (aes key) ..

end Agree.Sp80038d
