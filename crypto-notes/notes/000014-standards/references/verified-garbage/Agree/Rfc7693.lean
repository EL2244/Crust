import Standards.Rfc7693.Lemmas
import VerifiedGarbage.Spec.Blake2

/-! RFC 7693. Both sides define BLAKE2 once for both word sizes, so the theorems hold for every column of the table in
2.1 that `Flavor` admits. -/
namespace Agree.Rfc7693
open Standards Standards.Rfc7693
open VG.Spec

/-! ## Constants and words -/

/-- A column of the table, in the outside form, which has one bound for keys and digests. -/
def params (V : Flavor) : Blake2.Params V.w := ⟨V.r, V.R1, V.R2, V.R3, V.R4, V.hashBytes, V.IV⟩

theorem b : Blake2.b = params BLAKE2b ∧ Blake2.b.maxBytes = BLAKE2b.keyBytes := ⟨rfl, rfl⟩
theorem s : Blake2.s = params BLAKE2s ∧ Blake2.s.maxBytes = BLAKE2s.keyBytes := ⟨rfl, rfl⟩

theorem sigma : Blake2.sigma = SIGMA.toList.map (·.toList) := rfl

/-- Every round and every place. -/
theorem sigmaAt (i : Nat) (j : Fin 16) : Blake2.sigmaAt i j = SIGMA[i mod 10][j] := by
  have : ∀ (k : Fin 10) (j : Fin 16), (Blake2.sigma.getD k []).getD j 0 = SIGMA[k][j] := by decide +kernel
  exact this (i mod 10) j

/-- Every number of bytes. -/
theorem leBytes (n : Nat) (byte : Nat → Byte) :
    (Blake2.leBytes n byte).toNat = natOfBytesLE (Vector.ofFn fun i : Fin n => byte i) := by
  induction n generalizing byte with
  | zero => rfl
  | succ n ih =>
    rw [Blake2.leBytes, BitVec.toNat_append, ih, Vector.toList_ofFn, Vector.toList_ofFn, List.ofFn_succ,
      ← Nat.shiftLeft_add_eq_or_of_lt (byte 0).isLt, Nat.shiftLeft_eq]
    simp [natOfBytesLE]; omega

variable [V : Flavor]

theorem blockBytes : Blake2.blockBytes w = bb := by have := sizes; simp only [Blake2.blockBytes]; omega

/-- Every string of the length of a word. -/
theorem leWord (byte : Nat → Byte) : Blake2.leWord w byte = word (.ofFn fun i => byte i) :=
  BitVec.eq_of_toNat_eq (by rw [Blake2.leWord, BitVec.toNat_setWidth, leBytes]; rfl)

/-- Every block. -/
theorem parseBlock (byte : Nat → Byte) : Blake2.parseBlock byte = ((words (.ofFn fun i => byte i))[·]) := by
  funext j
  rw [Blake2.parseBlock, leWord, words, Fin.getElem_fin, Vector.getElem_ofFn]
  congr 1; ext1; simp [block]

/-- Every sequence of words. -/
theorem wordBytes {n : Nat} (v : Vector Word n) : v.toList.flatMap Blake2.wordBytes = (bytes v).toList := by
  have (x : Word) (h) : Blake2.wordBytes x = (bytesLE (n := w / 8) (x.cast h)).toList :=
    List.ext_getElem (by simp [Blake2.wordBytes]) fun i _ _ => by ext; simp [Blake2.wordBytes, bytesLE]
  rcases v with ⟨⟨v⟩, rfl⟩
  simp [bytes, Vector.flatten, Vector.toList, List.flatMap_def, Function.comp_def,
    funext fun x => this x (by have := sizes; omega)]

/-! ## The compression function -/

/-- All arguments. -/
theorem G (v : Vector Word 16) (a b c d : Fin 16) (x y : Word) : Blake2.G (params V) v a b c d x y =
    Standards.Rfc7693.G v a b c d x y := by
  simp only [Standards.Rfc7693.G, rotr_eq_rotateRight]; rfl

/-- All arguments. -/
theorem round (v m : Vector Word 16) (i : Nat) : Blake2.round (params V) (m[·]) v i = Standards.Rfc7693.round v m i := by
  have (j : Nat) (h : j < 16) : Blake2.sigmaAt i j = SIGMA[i mod 10][j] := sigmaAt i ⟨j, h⟩
  simp only [Blake2.round, G, Standards.Rfc7693.round, Nat.reduceLT, this, Id.run_pure]

/-- All arguments. The outside function takes the offset as a number and reduces it. -/
theorem F (h : Vector Word 8) (m : Vector Word 16) (t : Nat) (f : Bool) :
    Blake2.F (params V) h (m[·]) t f = Standards.Rfc7693.F h m (.ofNat _ t) f := by
  have low : BitVec.ofNat w t = (BitVec.ofNat (2 * w) t).setWidth w := (BitVec.setWidth_ofNat_of_le (by omega) t).symm
  have high : BitVec.ofNat w (t / 2 ^ w) = (BitVec.ofNat (2 * w) t >>> w).setWidth w := BitVec.eq_of_toNat_eq (by
    rw [(offset_words _).2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.two_mul, Nat.pow_add, Nat.mod_mul_right_div_self])
  rw [F_eq, Blake2.F, low, high, funext fun v => funext (round v m)]; rfl

/-! ## Padding and the digest -/

/-- Every string. -/
theorem padZeros (X : Bytes) : Blake2.padZeros w X = pad X := by
  have := sizes
  rw [Blake2.padZeros, blockBytes, pad, val_mod]; congr 2
  rcases this.1 with ⟨-, e⟩ | ⟨-, e⟩ <;> simp only [e] <;> omega

private theorem padded (key data : Bytes) : Blake2.paddedData w key data =
    if key.length = 0 ∧ data.length = 0 then .replicate bb 0 else pad key ++ pad data := by
  have := sizes
  have : (if key.length > 0 then pad key else []) = pad key := by cases key <;> simp [pad]
  simp only [Blake2.paddedData, padZeros, blockBytes, this]
  congr 1; simp [pad]; grind

private theorem length_padded (key data : Bytes) :
    (Blake2.paddedData w key data).length = dd key.length data.length * bb := by
  rw [padded, dd]; split <;> simp [length_pad, Nat.add_mul]

private theorem block_padded (key data : Bytes) (i : Nat) :
    (Vector.ofFn fun k : Fin bb => (Blake2.paddedData w key data).getD (bb * i + k) 0) = blockAt (pad key ++ data) i := by
  ext1
  rw [padded, blockAt, Vector.getElem_ofFn, Vector.getElem_ofFn, ← getElem?_pad, List.getD_eq_getElem?_getD]
  split
  · next e =>
    simp [List.length_eq_zero_iff.1 e.1, List.length_eq_zero_iff.1 e.2, pad, List.getElem?_replicate]; split <;> rfl
  · rfl

/-- Every key and message. The outside function gives the bytes of all blocks in one string. -/
theorem paddedData (key data : Bytes) : Blake2.paddedData w key data = (blocks key data).flatten.toList := by
  refine List.ext_getElem (by simp [length_padded]) fun i h _ => ?_
  have := Nat.mod_lt i (Nat.pos_of_neZero bb)
  rw [Vector.getElem_toList, Vector.getElem_flatten, getElem_blocks, ← block_padded]
  simp [Nat.div_add_mod, h]

/-- All lengths, and the parameter block of 2.5 for lengths that fit in a byte. -/
theorem init (kk nn : Nat) : Blake2.init (params V) nn kk = initial kk nn := rfl

theorem init_p (kk nn : Byte) : Blake2.init (params V) nn.toNat kk.toNat = .zipWith (· ^^^ ·) IV (p kk nn) :=
  initial_eq kk nn

private theorem digest_eq (nn : Nat) (key data : Bytes) (h) : (digest nn key data h).toList =
    let d := blockAt (pad key ++ data); let n := dd key.length data.length - 1
    (bytes (Standards.Rfc7693.F (chain (initial key.length nn) d n) (words (d n))
      (.ofNat _ (if key.length = 0 then data.length else data.length + bb)) true)).toList.take nn :=
  BLAKE2_eq _ _ _ _ _ _ (getElem_blocks key data)

/-- All lengths that 2.1 admits. The outside function leaves their check to its caller. -/
theorem blake2 (nn : Nat) (key data : Bytes) (h) :
    Blake2.blake2 (params V) nn key data = (digest nn key data h).toList := by
  simp only [digest_eq, Blake2.blake2, blockBytes, length_padded, Nat.mul_div_cancel _ (Nat.pos_of_neZero bb),
    parseBlock, block_padded, F, wordBytes, init, chain]

/-- The outside form for data that arrive in pieces, which holds the last block back, on the same inputs. -/
theorem finalHash (nn : Nat) (key data : Bytes) (h) :
    (Blake2.finalHash (params V) (Blake2.init (params V) nn key.length) (Blake2.keyBlock w key ++ data)).take nn =
      (digest nn key data h).toList := by
  have := sizes
  have k : Blake2.keyBlock w key = pad key := by cases key <;> simp [Blake2.keyBlock, padZeros, pad]
  have l : (pad key ++ data).length = if key.length = 0 then data.length else data.length + bb := by
    have := h.2.2.1
    rw [List.length_append, length_pad, ceilDiv]
    rcases ‹_ ∧ _ ∧ _›.1 with ⟨-, e⟩ | ⟨-, e⟩ <;> simp only [e] <;> split <;> omega
  have n : Blake2.compressed w (pad key ++ data) = dd key.length data.length - 1 := by
    have := h.2.2.1
    rw [Blake2.compressed, blockBytes, l, dd, ceilDiv, ceilDiv]
    rcases ‹_ ∧ _ ∧ _›.1 with ⟨-, e⟩ | ⟨-, e⟩ <;> simp only [e] <;> split <;> split <;> omega
  simp only [digest_eq, Blake2.finalHash, Blake2.compressList, k, n, l, blockBytes, parseBlock, F, wordBytes, init, chain,
    List.getD_eq_getElem?_getD]
  rfl

omit V

/-- Digests of 1 to 64 bytes, keys of at most 64, and messages of fewer than `2^128`. -/
theorem blake2b (nn : Nat) (key data : Bytes) (h) :
    Blake2.blake2b nn key data = (digest (V := BLAKE2b) nn key data h).toList := blake2 (V := BLAKE2b) ..

/-- Digests of 1 to 32 bytes, keys of at most 32, and messages of fewer than `2^64`. -/
theorem blake2s (nn : Nat) (key data : Bytes) (h) :
    Blake2.blake2s nn key data = (digest (V := BLAKE2s) nn key data h).toList := blake2 (V := BLAKE2s) ..

/-- The functions of the table in 4, on all messages within their limits. The outside file has no identifiers. -/
theorem table (M : Bytes) :
    (∀ h, Blake2.blake2b 20 [] M = (id_blake2b160.2 M h).toList) ∧
    (∀ h, Blake2.blake2b 32 [] M = (id_blake2b256.2 M h).toList) ∧
    (∀ h, Blake2.blake2b 48 [] M = (id_blake2b384.2 M h).toList) ∧
    (∀ h, Blake2.blake2b 64 [] M = (id_blake2b512.2 M h).toList) ∧
    (∀ h, Blake2.blake2s 16 [] M = (id_blake2s128.2 M h).toList) ∧
    (∀ h, Blake2.blake2s 20 [] M = (id_blake2s160.2 M h).toList) ∧
    (∀ h, Blake2.blake2s 28 [] M = (id_blake2s224.2 M h).toList) ∧
    (∀ h, Blake2.blake2s 32 [] M = (id_blake2s256.2 M h).toList) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  iterate 4 exact blake2b _ _ _ ⟨by decide, by decide, by decide, h⟩
  iterate 4 exact blake2s _ _ _ ⟨by decide, by decide, by decide, h⟩

end Agree.Rfc7693
