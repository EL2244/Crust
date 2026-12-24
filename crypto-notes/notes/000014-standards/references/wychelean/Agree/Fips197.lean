import Agree.Bytes
import Agree.Loops
import Standards.Fips197.Lemmas
import Wychelean.BlockCiphers.Rijndael.Basic

/-! FIPS 197. Theirs is Rijndael, taken here with blocks of 128 bits. Their state is the array of the four columns. -/
namespace Agree.Fips197
open Standards Standards.Fips197 Wychelean.BlockCiphers Wychelean.Utils.PolyRing
open Rijndael (GF.toPoly GF.ofPoly GF.mulPoly GF.mul GF.xtimes GF.inv)

/-! ## Bytes -/

/-- Equation 4.4 by polynomials, on every pair of bytes. Both sides are additive in each factor. -/
theorem mulPoly (b c : UInt8) : (GF.mulPoly b c).toBitVec = b.toBitVec • c.toBitVec := by
  have into (a b : Byte) : GF.toPoly ⟨a ^^^ b⟩ = GF.toPoly ⟨a⟩ + GF.toPoly ⟨b⟩ := by
    ext i hi; simp only [Rijndael.GF.toPoly, Poly.getElem_add, Poly.getElem_ofFn, Fin.getElem_fin, BitVec.getElem_xor]
    cases a[i] <;> cases b[i] <;> rfl
  have of (p q) : (GF.ofPoly (p + q)).toBitVec = (GF.ofPoly p).toBitVec ^^^ (GF.ofPoly q).toBitVec := by
    ext i hi; simpa [Rijndael.GF.ofPoly] using (by decide : ∀ x y : ZMod 2,
      decide (x + y = 1) = (decide (x = 1) ^^ decide (y = 1))) p[i] q[i]
  have left {n} (p q r : Poly (ZMod 2) n) : (p + q).conv r = p.conv r + q.conv r := by
    ext i hi; simp [← Finset.sum_add_distrib, add_mul, dite_add_dite]
  have right {n} (p q r : Poly (ZMod 2) n) : p.conv (q + r) = p.conv q + p.conv r := by
    ext i hi; simp [← Finset.sum_add_distrib, mul_add, dite_add_dite]
  refine Additive.ext₂ (fun b c => (GF.mulPoly ⟨b⟩ ⟨c⟩).toBitVec) mul (fun _ _ _ => ?_) (fun _ _ _ => xor_mul ..)
    (fun _ _ _ => ?_) mul_xor (by decide +kernel) b.toBitVec c.toBitVec <;>
    simp only [Rijndael.GF.mulPoly, Poly.mulMonic, into, left, right, Poly.modMonicAux_add, of]

/-- Equation 4.4 as their table holds it, on every pair of bytes. -/
theorem mul (b c : UInt8) : (GF.mul b c).toBitVec = b.toBitVec • c.toBitVec := by
  simp [Rijndael.GF.mul, Rijndael.GF.mulTable, mulPoly]

/-- Equation 4.5, on every byte. -/
theorem xtimes (b : UInt8) : (GF.xtimes b).toBitVec = XTIMES b.toBitVec :=
  forall_byte (P := fun b => (GF.xtimes ⟨b⟩).toBitVec = XTIMES b) (by decide +kernel) b.toBitVec

/-- Equation 4.11, on every byte but `{00}`. -/
theorem inv (b : UInt8) (h) : (GF.inv b).toBitVec = inverse b.toBitVec h := by
  suffices ∀ n, (Nat.repeat (GF.mul b) n 1).toBitVec = pow b.toBitVec n from this 254
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.repeat, mul, ih, pow, Fips197.mul_comm]

/-- Equation 5.2, on every byte. -/
theorem tilde (b : UInt8) :
    (Rijndael.tilde b).toBitVec = if h : b.toBitVec = 0x00 then 0x00 else inverse b.toBitVec := by
  rw [Rijndael.tilde]; split
  next h => subst h; rfl
  next h => exact (inv ..).trans (dif_no (fun e => h (UInt8.toBitVec_inj.1 e)) ..).symm

/-- 5.1.1, on every byte. -/
theorem sbox (b : UInt8) : (Rijndael.sbox b).toBitVec = SBOX b.toBitVec := by
  rw [SBOX_eq_affine, ← tilde]; simp [Rijndael.sbox, Rijndael.sboxTable, affine, UInt8.rotr]

/-- 5.3.2, on every byte. -/
theorem invSbox (b : UInt8) : (Rijndael.invSbox b).toBitVec = INVSBOX b.toBitVec := by
  have : bytes Rijndael.invSboxTable = switched := by
    simp only [Rijndael.invSboxTable, switched, Fin.foldl_eq_finRange_foldl, List.forIn_pure_yield_eq_foldl, pure_bind,
      Id.run_pure]
    rw [← List.foldl_hom bytes]
    · congr 1; ext1; simp
    · intro t i
      have : SBOX (.ofFin i) = Rijndael.sboxTable[i].toBitVec := by simpa [Rijndael.sbox] using (sbox ⟨.ofFin i⟩).symm
      simp [bytes, this]
  rw [INVSBOX, ← this]; exact (getElem_bytes ..).symm

/-! ## Words and states -/

open scoped Rijndael in
private theorem xor (a b : Rijndael.Word) : bytes (a ^^^ b) = bytes a ^^^ bytes b := by
  ext i hi : 1; simp only [get_xor, getElem_bytes]; exact congrArg _ (Vector.getElem_zipWith ..)

private theorem bytes_mk (a b c d : UInt8) :
    bytes #v[a, b, c, d] = #v[a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec] := by simp [bytes]

/-- Equation 4.8, on every pair of words. -/
theorem mulWord (a b) : bytes (Rijndael.mulWord a b) = Standards.Fips197.mulWord (bytes a) (bytes b) := by
  apply Word.ext <;> simp [Rijndael.mulWord, Standards.Fips197.mulWord, Fin.foldl_succ, mul]; rfl

/-- Their state, as ours. -/
def state (s : Rijndael.State .b128) : State := ofColumns (s.map bytes)

@[simp] private theorem get_state (s : Rijndael.State .b128) (r c : Nat) (hr : r < 4) (hc : c < 4) :
    (state s)[r][c] = s[c][r].toBitVec := by simp [state]

/-- Equation 3.6, on every block. -/
theorem ofBytes (x : Vector UInt8 16) : state (.ofBytes x) = toState (bytes x) :=
  State.ext fun r c => by simp [Rijndael.State.ofBytes, Rijndael.State.ofFn, toState]

variable (s : Rijndael.State .b128)

/-- Equation 3.7, on every state. -/
theorem toBytes : bytes s.toBytes = toBlock (state s) := by
  ext i (hi : i < 16) : 1
  simp [Rijndael.State.toBytes, toBlock, List.range'_succ, Vector.getElem_set]
  interval_cases i <;> rfl

/-- 5.1.1, on every state. -/
theorem subBytes : state (Rijndael.subBytes s) = SUBBYTES (state s) :=
  State.ext fun r c => by simp [Rijndael.subBytes, SUBBYTES, sbox]

/-- 5.3.2, on every state. -/
theorem invSubBytes : state (Rijndael.invSubBytes s) = INVSUBBYTES (state s) :=
  State.ext fun r c => by simp [Rijndael.invSubBytes, INVSUBBYTES, invSbox]

/-- Equation 5.5, on every state. -/
theorem shiftRows : state (Rijndael.shiftRows s) = SHIFTROWS (state s) := State.ext fun r c => by
  have : ∀ r c : Fin 4, (c + r) mod 4 = c + (Rijndael.BlockLength.C .b128)[r] := by decide
  simp [Rijndael.shiftRows, Rijndael.State.ofFn, SHIFTROWS, this]

/-- Equation 5.12, on every state. -/
theorem invShiftRows : state (Rijndael.invShiftRows s) = INVSHIFTROWS (state s) := State.ext fun r c => by
  have : ∀ r c : Fin 4, (c - r) mod 4 = c - (Rijndael.BlockLength.C .b128)[r] := by decide
  simp [Rijndael.invShiftRows, Rijndael.State.ofFn, INVSHIFTROWS, this]

/-- Equation 5.6, on every state. -/
theorem mixColumns : state (Rijndael.mixColumns s) = MIXCOLUMNS (state s) := by
  simp [Rijndael.mixColumns, MIXCOLUMNS, state, Function.comp_def, mulWord, bytes_mk]

/-- Equation 5.13, on every state. -/
theorem invMixColumns : state (Rijndael.invMixColumns s) = INVMIXCOLUMNS (state s) := by
  simp [Rijndael.invMixColumns, INVMIXCOLUMNS, state, Function.comp_def, mulWord, bytes_mk]

/-- Equation 5.9, on every state and round key. -/
theorem addRoundKey (k) : state (Rijndael.addRoundKey s k) = ADDROUNDKEY (state s) (k.map bytes) := by
  simp [Rijndael.addRoundKey, ADDROUNDKEY, state, Vector.map_ofFn, Function.comp_def, xor]

variable {Nr : Nat}

/-- Equation 5.9: every round key of every schedule. -/
theorem roundKey (w : Vector Rijndael.Word (4 * (Nr + 1))) (j h) :
    (Rijndael.roundKey (b := .b128) w j h).map bytes = four (w.map bytes) (4 * j) := by
  ext c hc : 1; simp [Rijndael.roundKey, Wychelean.slice]

/-! ## The key expansion -/

/-- Equation 5.10, on every word. -/
theorem rotWord (a) : bytes (Rijndael.rotWord a) = ROTWORD (bytes a) := by
  apply Word.ext <;> simp [Rijndael.rotWord, ROTWORD]

/-- Equation 5.11, on every word. -/
theorem subWord (a) : bytes (Rijndael.subWord a) = SUBWORD (bytes a) := by
  apply Word.ext <;> simp [Rijndael.subWord, SUBWORD, sbox]

/-- The ten constants of Table 5. -/
theorem rcon (j h) : bytes (Rijndael.rcon j) = Rcon j h := by
  have (n : Nat) : (Nat.repeat GF.xtimes n 1).toBitVec = Nat.repeat XTIMES n 1 := by
    induction n <;> simp_all [Nat.repeat, xtimes]
  rw [(Rcon_eq j h).1, (Rcon_eq j h).2, ← this]; exact bytes_mk ..

-- Of their five key lengths, the three in Table 3.
variable {k : Rijndael.KeyLength} [Combination k.Nk (Rijndael.rounds k .b128)]

/-- Algorithm 2, on every key of 16, 24 or 32 bytes. -/
theorem keyExpansion (key : Vector UInt8 (4 * k.Nk)) :
    (Rijndael.keyExpansion k .b128 key).map bytes = KEYEXPANSION k.Nk (bytes key) := by
  simp only [Rijndael.keyExpansion, KEYEXPANSION_eq, ite_pure_yield, forIn'_finRange, List.forIn_pure_yield_eq_foldl,
    forIn'_between (e := 4 * (Rijndael.rounds k .b128 + 1)) (4 * Rijndael.rounds k .b128 + 3) rfl, pure_bind,
    Id.run_pure]
  rw [← List.foldl_hom (Vector.map bytes), ← List.foldl_hom (Vector.map bytes)]
  · congr; exact Vector.map_replicate.trans (congrArg _ Vector.map_replicate)
  · intro w i; simp [four, bytes_mk]
  · intro w i
    simp only [Vector.map_set, Vector.getElem_map, xor, temp, ← subWord, ← rotWord, ← rcon,
      show (i.val mod k.Nk).val = i % k.Nk by rw [val_mod]; norm_cast, apply_ite (Vector.map bytes)]
    split
    · rfl
    · split <;> rfl

/-! ## The cipher and its inverse -/

/-- Algorithm 1, on every block, number of rounds and schedule. -/
theorem cipher (x : Vector UInt8 16) (w : Vector Rijndael.Word (4 * (Nr + 1))) :
    bytes (Rijndael.cipher (b := .b128) x Nr w) = CIPHER (bytes x) Nr (w.map bytes) := by
  have : (List.range' 1 [1:Nr].size).attach =
      (between 1 (Nr - 1)).map fun i => ⟨i, by have := i.2; simp [Std.Legacy.Range.size]; omega⟩ :=
    (List.map_inj_right fun _ _ => Subtype.ext).1
      (List.ext_getElem (by simp [between, Std.Legacy.Range.size]) (by simp [between]))
  simp only [Rijndael.cipher, CIPHER, Std.Legacy.Range.forIn'_eq_forIn'_range', List.forIn_pure_yield_eq_foldl,
    List.forIn'_pure_yield_eq_foldl, pure_bind, Id.run_pure, toBytes, addRoundKey, shiftRows, subBytes, roundKey, this,
    List.foldl_map]
  rw [← List.foldl_hom state, addRoundKey, roundKey, ofBytes]
  intro s r; rw [addRoundKey, roundKey, mixColumns, shiftRows, subBytes]

/-- Algorithm 3, on every block, number of rounds and schedule. -/
theorem invCipher (x : Vector UInt8 16) (w : Vector Rijndael.Word (4 * (Nr + 1))) :
    bytes (Rijndael.invCipher (b := .b128) x Nr w) = INVCIPHER (bytes x) Nr (w.map bytes) := by
  have : (1...Nr).toList.reverse.attach = (between 1 (Nr - 1)).reverse.map
      fun i => ⟨i, by have := i.2; simp [Std.Rco.mem_toList_iff_mem, Std.Rco.mem_iff]; omega⟩ :=
    (List.map_inj_right fun _ _ => Subtype.ext).1 (List.ext_getElem (by simp [between]) (by simp [between]))
  simp only [Rijndael.invCipher, INVCIPHER, List.forIn_pure_yield_eq_foldl, List.forIn'_pure_yield_eq_foldl, pure_bind,
    Id.run_pure, toBytes, addRoundKey, invShiftRows, invSubBytes, roundKey, this, List.foldl_map]
  rw [← List.foldl_hom state, addRoundKey, roundKey, ofBytes]
  intro s r; rw [invMixColumns, addRoundKey, roundKey, invSubBytes, invShiftRows]

/-- Equation 5.1 and its inverse, on every block and every key of 16, 24 or 32 bytes. -/
theorem rijndael (x : Vector UInt8 16) (key : Vector UInt8 (4 * k.Nk)) :
    bytes (Rijndael.rijndael k .b128 x key) = CIPHER (bytes x) _ (KEYEXPANSION k.Nk (bytes key)) ∧
    bytes (Rijndael.rijndaelInv k .b128 x key) = INVCIPHER (bytes x) _ (KEYEXPANSION k.Nk (bytes key)) := by
  rw [← keyExpansion]; exact ⟨cipher .., invCipher ..⟩

/-- AES-128 and its inverse, on every block and key. -/
theorem aes128 (x key) : bytes (Rijndael.aes128 x key) = AES_128 (bytes x) (bytes key) ∧
    bytes (Rijndael.aes128Inv x key) = INVAES_128 (bytes x) (bytes key) := @rijndael .k128 ⟨by decide⟩ x key

/-- AES-192 and its inverse, on every block and key. -/
theorem aes192 (x key) : bytes (Rijndael.aes192 x key) = AES_192 (bytes x) (bytes key) ∧
    bytes (Rijndael.aes192Inv x key) = INVAES_192 (bytes x) (bytes key) := @rijndael .k192 ⟨by decide⟩ x key

/-- AES-256 and its inverse, on every block and key. -/
theorem aes256 (x key) : bytes (Rijndael.aes256 x key) = AES_256 (bytes x) (bytes key) ∧
    bytes (Rijndael.aes256Inv x key) = INVAES_256 (bytes x) (bytes key) := @rijndael .k256 ⟨by decide⟩ x key

end Agree.Fips197
