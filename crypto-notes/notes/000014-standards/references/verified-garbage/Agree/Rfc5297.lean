import Agree.Sp80038b
import Standards.Rfc5297.Lemmas
import VerifiedGarbage.Spec.Siv

/-! RFC 5297, in the reading of Agree/Sp80038a.lean, so that all strings are whole bytes. -/
namespace Agree.Rfc5297
open Standards Standards.Rfc5297 Figures Agree.Sp80038a
open Standards.Sp80038a (Block)
open Standards.Fips197 (Combination)
open VG.Spec
variable {Nk Nr n : Nat} [Combination Nk Nr]

/-! ## Notation -/

theorem zero : Same Siv.zero zero := by decide +kernel

theorem one : Same Siv.one one := by decide +kernel

/-- Every pair of strings of one length. -/
theorem xor {x y : Bytes} {X Y : Vector Bool n} (ex : Same x X) (ey : Same y Y) : Same (Siv.xor x y) (X ^^^ Y) :=
  Sp80038a.xor ex ey

/-- Every block. -/
theorem dbl {x : Bytes} {X : Block 128} (e : Same x X) : Same (Siv.dbl x) (dbl X) := by
  have := (Sp80038b.subkeys (k := 16) (ciph := fun _ => x) (CIPH_K := fun _ => X) fun _ _ _ => e).1
  rwa [SUBK_eq] at this

/-- Every string of fewer than 16 bytes. -/
theorem pad (x : Bytes) (h) : Same (Siv.pad x) (pad (bitsOfBytesMsb x) h) := by
  simp at h
  rw [Same, Siv.pad, bitsOfBytesMsb_append, bitsOfBytesMsb_append,
    show bitsOfBytesMsb (Siv.zeros _) = _ from Sp80038b.zeros _,
    show bitsOfBytesMsb [0x80] = true :: .replicate 7 false by decide +kernel, Standards.Rfc5297.pad, Vector.toList_cast]
  simp [-List.reduceReplicate, zeros, Vector.toList_push, List.take_of_length_le, show 127 - 8 * x.length = 7 + 8 * (15 - x.length) by omega]

/-- Every pair of strings of which the first is at least as long as the second. -/
theorem xorend (x : Bytes) {y : Bytes} {Y : Vector Bool n} (e : Same y Y) (h) :
    Same (Siv.xorend x y) (xorend (bitsOfBytesMsb x) Y h) := by
  obtain rfl := e.length
  simp at h
  rw [Same, Siv.xorend, bitsOfBytesMsb_append, Standards.Rfc5297.xorend, Vector.toList_cast, Vector.toList_append,
    xor (X := rightmost (bitsOfBytesMsb x) (8 * y.length)) _ e, bitsOfBytesMsb_take]
  · simp [leftmost, MSB, Nat.mul_sub]
  · simp [Same, rightmost, LSB, bitsOfBytesMsb_drop, Nat.mul_sub]
    rw [List.take_of_length_le (by simp; omega)]

/-! ## The counter -/

/-- Every string. -/
theorem beNat (x : Bytes) : Siv.beNat x = int (bitsOfBytesMsb x) := by
  rw [int, natOfBitsMsb_bitsOfBytesMsb, natOfBytesBE, natOfBytesLE, List.foldr_reverse, Siv.beNat]
  simp only [Nat.add_comm]

/-- Every block and every summand. -/
theorem add {x : Bytes} {X : Block 128} (e : Same x X) (i : Nat) : Same (Siv.be128 (Siv.beNat x + i)) (add X i) := by
  rw [beNat, e, Same, Standards.Rfc5297.add, binary, ← bitsOfBytesMsb_bytesBE (n := 16)]
  refine congrArg _ (List.ext_getElem (by simp [Siv.be128]) fun j _ hj => BitVec.eq_of_getLsbD_eq fun b hb => ?_)
  simp at hj
  have (y : Nat) : ((y : Int) % ((2 ^ 128 : Nat) : Int)).toNat = y % 2 ^ 128 := by omega
  simp only [Siv.be128, List.getElem_map, List.getElem_range, BitVec.getLsbD_ofNat, show 256 = 2 ^ 8 from rfl,
    ← Nat.pow_mul, Nat.testBit_div_two_pow, bytesBE, bytesLE, Vector.getElem_toList, Vector.getElem_reverse,
    Vector.getElem_ofFn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNatLT, val_mod, ← Int.natCast_add, this,
    Nat.testBit_mod_two_pow]
  simp [hb, show 8 * (15 - j) + b < 128 by omega, Nat.add_comm b]

/-- Every block, in the words of 2.5 and of 2.6. -/
theorem counter {x : Bytes} {X : Block 128} (e : Same x X) :
    Same (Siv.counter x) (clear X) ∧ Same (Siv.counter x) (bitand X mask) := by
  rw [bitand_mask, and_self]
  have := e.length
  refine List.ext_getElem (by simp [Siv.counter]) fun i _ hi => ?_
  simp at hi
  have bit : ∀ j : Fin 8, (0x7f : Byte).getLsbD (7 - j.val) = decide (j.val ≠ 0) := by decide
  have bit := bit ⟨i % 8, by omega⟩
  have get : X[i] = x[i / 8][7 - i % 8] := by
    rw [← getElem_bitsOfBytesMsb _ _ (by simp; omega), List.getElem_of_eq e, Vector.getElem_toList]
  simp only [getElem_bitsOfBytesMsb, Siv.counter, List.getElem_map, List.getElem_range, clear, Vector.getElem_toList,
    Vector.getElem_set, get, ← BitVec.getLsbD_eq_getElem, bit_zero]
  grind

/-! ## AES, CMAC, S2V and the counter mode, for every key of 16, 24 or 32 bytes -/

section
variable {k : Bytes} {K : HalfKey Nk} (ek : Same k K)
include ek

theorem aes : SameFunction (Cmac.aes k) (E K) := by
  obtain rfl : (bytesOfBitsMsb K).toList = k := (Rfc5116.bytesOfBitsMsb_eq_iff ..).2 ek.symm
  exact (Sp80038a.aes _).1

/-- Every string. -/
theorem cmac (m : Bytes) : Same (Siv.cmac k m) (AES_CMAC K (bitsOfBytesMsb m)) := Sp80038b.macFull (k := 16) (aes ek) m

/-- The first step and the loop, on every sequence of strings. -/
theorem s2vAcc (S : List Bytes) :
    Same (Siv.s2vAcc (Siv.cmac k) S) (chain K (S.map bitsOfBytesMsb)) := by
  suffices ∀ d D, Same d D → Same (S.foldl (Siv.s2vStep (Siv.cmac k)) d)
      ((S.map bitsOfBytesMsb).foldl (fun D Si => Standards.Rfc5297.dbl D ^^^ AES_CMAC K Si) D) from
    this _ _ (zero ▸ cmac ek Siv.zero)
  induction S with
  | nil => exact fun _ _ e => e
  | cons s S ih => exact fun _ _ e => ih _ _ (xor (dbl e) (cmac ek s))

/-- Every vector of at most 127 strings, the empty one among them. The outside function takes any number. -/
theorem s2v (S : Vector Bytes n) (h) : Same (Siv.s2v (Siv.cmac k) S.toList) (S2V K (S.map bitsOfBytesMsb) h) := by
  cases n with
  | zero => rw [Vector.eq_empty (xs := S)]; exact (cmac ek Siv.one).trans (by rw [one]; rfl)
  | succ n =>
    obtain ⟨S, s, rfl⟩ := Vector.exists_push (xs := S)
    have := s2vAcc ek S.toList
    simp only [Vector.map_push, S2V_push, Siv.s2v, Vector.toList_push, List.getLast?_concat, List.dropLast_concat,
      Siv.s2vFinish, Vector.toList_map]
    split
    · rw [dif_yes (by simp; omega), S2V_long, ← xorend s this]; exact cmac ek _
    · rw [dif_no (by simp; omega), S2V_short, ← xor (dbl this) (pad s _)]; exact cmac ek _

/-- Every block and every string. -/
theorem ctr {v : Bytes} {V : Block 128} (e : Same v V) (x : Bytes) :
    Same (Siv.ctr (Cmac.aes k) (Siv.counter v) x) (CTR (bitsOfBytesMsb x) K V) := by
  have stream : SameSequence
      ((List.range ((x.length + 15) / 16)).map fun i => Cmac.aes k (Siv.be128 (Siv.beNat (Siv.counter v) + i)))
      (Vector.ofFn fun i : Fin ((x.length + 15) / 16) => E K (Standards.Rfc5297.add (bitand V mask) i)) :=
    .ext (by simp) fun i _ _ => by simpa using aes ek (add (counter e).2 i)
  have all : Same x (first len(bitsOfBytesMsb x) (bitsOfBytesMsb x)) := List.take_length.symm
  rw [Same, all]
  exact (xor_MSB all stream.flatten (by simp; omega)).trans (xor_stream ..)

end

/-! ## Encryption and decryption, for every key of 32, 48 or 64 bytes

The outside functions take CMAC and the cipher as arguments, here those of `Siv.ctxMac_eq` and `Siv.ctxCiph_eq`. -/

section
variable {k : Bytes} {K : Key Nk} (ek : Same k K)
include ek

private theorem halves : Same (k.take (k.length / 2)) (K1 K) ∧ Same (k.drop (k.length / 2)) (K2 K) := by
  have := ek.length
  simp only [Same, bitsOfBytesMsb_take, bitsOfBytesMsb_drop, ek, K1, K2, leftmost, rightmost, MSB, LSB, Vector.toList_cast,
    toList_first, Vector.length_toList]
  rw [List.take_of_length_le (l := List.drop ..) (by simp; omega)]
  constructor <;> congr 1 <;> omega

/-- Every plaintext and every vector of at most 126 strings of associated data. The outside function leaves the
check of that number to its caller. -/
theorem encryptWith (P : Bytes) (AD : Vector Bytes n) (h) :
    let Z := Siv.encryptWith (Siv.cmac (k.take (k.length / 2))) (Cmac.aes (k.drop (k.length / 2))) AD.toList P
    Same (Z.1 ++ Z.2) (SIV_ENCRYPT K (bitsOfBytesMsb P) (AD.map bitsOfBytesMsb) h) := by
  have := s2v (halves ek).1 (AD.push P) (by omega)
  simp only [Vector.toList_push, Vector.map_push] at this
  simp only [SIV_ENCRYPT_eq, SIV_encrypt, Siv.encryptWith, Same, bitsOfBytesMsb_append, Vector.toList_append, this,
    ctr (halves ek).2 this]

/-- Every synthetic IV of 16 bytes, every ciphertext, and the same associated data. -/
theorem decryptWith (V C : Bytes) (hV : V.length = 16) (AD : Vector Bytes n) (h) :
    (Siv.decryptWith (Siv.cmac (k.take (k.length / 2))) (Cmac.aes (k.drop (k.length / 2))) AD.toList V C).map
      bitsOfBytesMsb = (SIV_DECRYPT K (bitsOfBytesMsb (V ++ C)) (AD.map bitsOfBytesMsb) h).map (·.toList) := by
  have front (h) : Same V (leftmost (bitsOfBytesMsb (V ++ C)) 128 h) := by simp [Same, leftmost, MSB, hV]
  have back (h) :
      (rightmost (bitsOfBytesMsb (V ++ C)) (len(bitsOfBytesMsb (V ++ C)) - 128) h).toList = bitsOfBytesMsb C := by
    simp [rightmost, LSB, hV, List.take_of_length_le]
  simp only [SIV_DECRYPT_eq, SIV_decrypt, ne_eq, ite_not, Siv.decryptWith, apply_ite (Option.map _), Option.map_some,
    Option.map_none, Vector.toList_cast]
  rw [back, ← ctr (halves ek).2 (front _), ← Vector.map_push]
  simp only [← Vector.toList_inj, ← s2v (halves ek).1, ← front, Vector.toList_push]
  exact ite_congr (propext ⟨congrArg _, bitsOfBytesMsb_inj⟩) (fun _ => rfl) fun _ => rfl

end

/-- The outside function takes the synthetic IV apart from the rest, and refuses every one of another length. -/
theorem otherIV (k₁ : Bytes) (ciph : Cmac.Cipher) (AD : List Bytes) (V C : Bytes) (h : V.length ≠ 16) :
    Siv.decryptWith (Siv.cmac k₁) ciph AD V C = none := by
  have (m : Bytes) : (Siv.cmac k₁ m).length = 16 := by
    simp [Siv.cmac, Cmac.macFull_eq, Cmac.macWith, Cmac.chain, Cmac.aes, Cmac.aesWith]
  rw [Siv.decryptWith_eq]
  refine if_no (fun e => h ?_) ..
  rw [← e, Siv.s2vFinish]; split <;> exact this _

/-- Nonce-based encryption, on every nonce, plaintext and associated data. The outside specification leaves it to its
caller to put the nonce last, which the statement does. -/
theorem encrypt (K : Vector Byte (8 * Nk)) (N P A : Bytes) :
    let Z := Siv.encryptWith (Siv.cmac (K.toList.take (4 * Nk))) (Cmac.aes (K.toList.drop (4 * Nk))) [A, N] P
    Z.1 ++ Z.2 = (encrypt Nk K N P A).toList := by
  have := encryptWith (whole K) P #v[A, N] (by omega)
  rw [show K.toList.length / 2 = 4 * Nk by simp; omega] at this
  refine bitsOfBytesMsb_inj (this.trans ?_)
  rw [Standards.Rfc5297.encrypt, bitsOfBytesMsb_bytesOfBitsMsb, Vector.toList_cast]; simp

/-- Nonce-based decryption, on every synthetic IV of 16 bytes, ciphertext, nonce and associated data. -/
theorem decrypt (K : Vector Byte (8 * Nk)) (N A V C : Bytes) (hV : V.length = 16) :
    Siv.decryptWith (Siv.cmac (K.toList.take (4 * Nk))) (Cmac.aes (K.toList.drop (4 * Nk))) [A, N] V C =
      decrypt Nk K N A (V ++ C) := by
  have := decryptWith (whole K) V C hV #v[A, N] (by simp; omega)
  simp only [show K.toList.length / 2 = 4 * Nk by simp; omega, Vector.map_mk, List.map_toArray, List.map_cons,
    List.map_nil] at this
  refine Option.ext fun P => ?_
  rw [Standards.Rfc5297.decrypt, dif_no (by simp; omega), bytes_eq_some, ← this]
  exact (Option.map_inj_right (o' := some P) fun _ _ => bitsOfBytesMsb_inj).symm

end Agree.Rfc5297
