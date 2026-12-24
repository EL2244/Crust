import Agree.Sp80038a
import Standards.Sp80038c.Lemmas
import VerifiedGarbage.Spec.Ccm

/-! SP 800-38C with the functions of Appendix A, in the reading of Agree/Sp80038a.lean. The outside functions count
in bytes, take `q` to be `15 - n` and check no lengths, so that the theorems are about the inputs that A.1 admits. -/
namespace Agree.Sp80038c
open Standards Standards.Sp80038c Agree.Sp80038a
open VG.Spec

/-! ## Strings -/

/-- Every pair of strings, both sides cutting the longer. -/
theorem xor (x y : Bytes) : bitsOfBytesMsb (Ccm.xor x y) = add (bitsOfBytesMsb x) (bitsOfBytesMsb y) :=
  List.ext_getElem (by simp [Ccm.xor, Nat.mul_min_mul_left]) fun i _ _ => by simp [Ccm.xor, getElem_bitsOfBytesMsb]

/-- Every number below `2^(8k)`. The outside function reduces larger ones. -/
theorem be (k x : Nat) (h) : Same (Ccm.be k x) (binary x (8 * k) h) := by
  rw [Same, binary, ← bitsOfBytesMsb_bytesBE]; congr 1
  refine List.ext_getElem (by simp [Ccm.be]) fun i _ hi => BitVec.eq_of_toNat_eq ?_
  simp [Ccm.be, bytesBE, bytesLE, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- Every string. -/
theorem pad16 (x : Bytes) : Same (Ccm.pad16 x) (padded (bitsOfBytesMsb x)).flatten := by
  have (k : Nat) : bitsOfBytesMsb (Ccm.zeros k) = List.replicate (8 * k) false :=
    List.ext_getElem (by simp [Ccm.zeros]) fun i _ _ => by simp [Ccm.zeros, getElem_bitsOfBytesMsb]
  rw [Same, flatten_padded, Ccm.pad16, bitsOfBytesMsb_append, this, Vector.toList_replicate]
  congr 2; simp only [ceilDiv, length_bitsOfBytesMsb]; omega

/-- Every string of whole blocks. -/
theorem blocks {r : Nat} {x : Bytes} {B : Vector Block r} (e : Same x B.flatten) : SameSequence (Ccm.blocks x) B := by
  have := e.length
  refine .ext (by simp [Ccm.blocks]; omega) fun i _ hi => List.ext_getElem ?_ fun j _ hj => ?_
  · simp [Ccm.blocks]; omega
  · simp at hj
    simp [Ccm.blocks, bitsOfBytesMsb_take, bitsOfBytesMsb_drop, e, ← Nat.mul_assoc, Nat.mul_add_div,
      Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

/-! ## Appendix A -/

/-- Every `t`. -/
theorem tagLenOk (t : Nat) : Ccm.tagLenOk t ↔ ∃ q, Parameters t q :=
  ⟨fun h => ⟨2, by simp [Ccm.tagLenOk] at *; omega, by decide⟩,
    fun ⟨_, h, _⟩ => by simp [Ccm.tagLenOk] at *; omega⟩

/-- Every `n`. -/
theorem nonceLenOk (n : Nat) : Ccm.nonceLenOk n ↔ ∃ q, validNlen q (8 * n) :=
  ⟨fun h => ⟨15 - n, by simp [Ccm.nonceLenOk, validNlen] at *; omega⟩,
    fun ⟨_, h⟩ => by simp [Ccm.nonceLenOk, validNlen] at *; omega⟩

/-- All lengths in bytes. -/
theorem valid (t n a p : Nat) : Ccm.valid t n a p ↔
    ∃ q, Parameters t q ∧ validNlen q (8 * n) ∧ validAlen (8 * a) ∧ validPlen q (8 * p) := by
  simp only [Ccm.valid, Bool.and_eq_true, tagLenOk, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨_, h⟩, hn⟩, hp⟩, ha⟩
    simp [Ccm.nonceLenOk] at hn
    exact ⟨15 - n, ⟨h.t_mem, by simp; omega⟩, by simp [validNlen]; omega,
      by simp [validAlen]; omega, by simp [validPlen, hp]; omega⟩
  · rintro ⟨q, h, hn, ha, hp⟩
    obtain rfl : q = 15 - n := by have := validNlen.sizes hn; omega
    exact ⟨⟨⟨⟨_, h⟩, (nonceLenOk n).2 ⟨_, hn⟩⟩, by simpa using (validPlen.sizes hp).2⟩,
      by simpa using (validAlen.sizes ha).2⟩

private theorem byte {x : Nat} {X : Vector Bool 8} (e : int X = x) : Same [.ofNat 8 x] X := by
  rw [← e, Same, bitsOfBytesMsb_cons, int, bitsMsb_ofNat_natOfBitsMsb]; simp

private theorem q_eq {q : Nat} {N : Bytes} (h : validNlen q len(bitsOfBytesMsb N)) : 15 - N.length = q := by
  have := validNlen.sizes h; simp at this; omega

/-- Every `a` from 1 to `2^64 - 1`. -/
theorem encodeLen (a : Nat) (h) : bitsOfBytesMsb (Ccm.encodeLen a) = encoding a h := by
  unfold Ccm.encodeLen encoding
  split
  · exact be 2 ..
  · split <;> rw [bitsOfBytesMsb_append]
    · rw [be 4 a ‹_›]; congr 1; decide +kernel
    · rw [be 8 a h.2]; congr 1; decide +kernel

/-- Every valid nonce, and every `i` below `2^(8q)`. The outside function reduces larger ones. -/
theorem ctrBlock {q : Nat} (N : Bytes) (i : Nat) (h) : Same (Ccm.ctrBlock N i) (Ctr q (bitsOfBytesMsb N) i h) := by
  rw [Same, toList_Ctr, ← byte (int_flagsCtr ..), ← be, Ccm.ctrBlock, q_eq h.1]
  simp only [← bitsOfBytesMsb_append]; rfl

variable (t q : Nat) [Parameters t q]

/-- The same, in the form in which the two processes ask it. -/
theorem inputs (N A : Bytes) {P : Bits} {p : Nat} (l : len(P) = 8 * p) :
    (appendixA t q).validN (bitsOfBytesMsb N) ∧ (appendixA t q).validA (bitsOfBytesMsb A) ∧ (appendixA t q).validP P ↔
      N.length + q = 15 ∧ Ccm.valid t N.length A.length p := by
  simp only [appendixA, valid, l, length_bitsOfBytesMsb]
  refine ⟨fun h => ⟨by have := validNlen.sizes h.1; omega, q, ‹_›, h⟩, fun ⟨_, q', _, h⟩ => ?_⟩
  rwa [show q = q' by have := validNlen.sizes h.1; omega]

/-- Every `a`. -/
theorem flags (a : Nat) : Same [Ccm.flags t q a] (flagsB t q a) :=
  byte (by rw [int_flagsB]; split <;> split <;> omega)

/-- Every valid nonce and payload. -/
theorem b0 (N A P : Bytes) (h) : Same (Ccm.b0 t N A.length P.length)
    (B₀ t q (bitsOfBytesMsb N) (bitsOfBytesMsb A) (bitsOfBytesMsb P) h) := by
  rw [Same, toList_B₀, ← flags, Q, ← be, Ccm.b0, q_eq h.1]
  simp only [← bitsOfBytesMsb_append, length_bitsOfBytesMsb, Nat.mul_div_cancel_left _ (Nat.zero_lt_succ 7)]; rfl

/-- Every valid nonce, associated data and payload. -/
theorem format (N A P : Bytes) (h) : SameSequence (Ccm.format t N A P)
    (format t q (bitsOfBytesMsb N) (bitsOfBytesMsb A) (bitsOfBytesMsb P) h).2 := by
  refine blocks ?_
  rw [Same, flatten_format, flatten_blocksA, ← b0, ← pad16, bitsOfBytesMsb_append, bitsOfBytesMsb_append]
  congr 2
  have a : len(bitsOfBytesMsb A) / 8 = A.length := by simp
  split
  · rw [dif_yes (by omega)]; rfl
  · rw [dif_no (by omega), pad16, bitsOfBytesMsb_append, encodeLen _ ⟨by omega, a ▸ (validAlen.sizes h.2.1).2⟩]
    congr <;> simp

/-! ## The two processes -/

variable {ciph : Ccm.Cipher} {CIPH_K : Block → Block} (hc : SameFunction ciph CIPH_K)
include hc

/-- Steps 1 to 4 of 6.1, on every valid nonce, associated data and payload. -/
theorem mac (N A P : Bytes) (h) : bitsOfBytesMsb (Ccm.mac ciph t N A P) =
    mac CIPH_K (appendixA t q) (bitsOfBytesMsb N) (bitsOfBytesMsb A) (bitsOfBytesMsb P) h := by
  have chain (bs : List Bytes) (B : List Block) (y Y) (e : bs.map bitsOfBytesMsb = B.map (·.toList)) (ey : Same y Y) :
      Same (bs.foldl (fun y b => ciph (Ccm.xor b y)) y) (B.foldl (fun Y B => CIPH_K (B ^^^ Y)) Y) := by
    induction bs generalizing B y Y with
    | nil => rwa [List.map_eq_nil_iff.1 e.symm]
    | cons b bs ih =>
      obtain ⟨B₁, B, rfl, e₁, e⟩ := List.map_eq_cons_iff.1 e.symm
      exact ih B _ _ e.symm (hc (Sp80038a.xor e₁.symm ey))
  have e := format t q N A P h
  have := e.length
  rw [Ccm.mac]
  split
  next nil => simp [nil] at this
  next b bs cons =>
    rw [cons] at e
    obtain ⟨B₀, B, eB, e₀, e⟩ := List.map_eq_cons_iff.1 e.symm
    rw [bitsOfBytesMsb_take, chain bs B _ _ e.symm (hc e₀.symm), Standards.Sp80038c.mac, cbcMac]
    erw [eB]
    rw [List.foldl_cons, show B₀ ^^^ zeros 128 = B₀ by ext; simp]

omit [Parameters t q] in
/-- Steps 5 to 7 of 6.1, wherever A.3 gives counter blocks. -/
theorem keystream {N : Bytes} {m Ctr} (e : counters q (bitsOfBytesMsb N) m = some Ctr) :
    Same (Ccm.keystream ciph N m) (Vector.ofFn fun j : Fin m => CIPH_K Ctr[j.val + 1]).flatten := by
  obtain ⟨_, e⟩ := counters_eq_some e
  rw [Ccm.keystream, List.flatMap_def]
  exact SameSequence.flatten (.ext (by simp) fun i _ _ => by simpa [e] using hc (ctrBlock ..))

/-- The two sums in step 8 of 6.1 and steps 5 and 6 of 6.2, wherever A.3 gives counter blocks, for every string
`T`. -/
theorem crypt {N X : Bytes} {S S₀} (e : masks CIPH_K (appendixA t q) (bitsOfBytesMsb N) (8 * X.length) = some (S, S₀))
    (T : Bytes) : bitsOfBytesMsb (Ccm.crypt ciph N X) = add (bitsOfBytesMsb X) S ∧
      bitsOfBytesMsb (Ccm.cryptTag ciph t N T) = add (bitsOfBytesMsb T) S₀ := by
  obtain ⟨Ctr, some, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨_, each⟩ := counters_eq_some some
  have m : (X.length + 15) / 16 = ceilDiv (8 * X.length) 128 := by simp [ceilDiv]; omega
  rw [Ccm.crypt, Ccm.cryptTag, xor, xor, m, keystream q hc some, toList_stream, bitsOfBytesMsb_take, each,
    ← hc (ctrBlock N 0 _)]
  exact ⟨List.ext_getElem (by simp) (by simp), rfl⟩

/-- 6.1, on every valid nonce, payload and associated data. The outside function gives `C` in two parts. -/
theorem encryptWith (N P A : Bytes) (h) :
    Same ((Ccm.encryptWith ciph t N P A).1 ++ (Ccm.encryptWith ciph t N P A).2) (generationEncryption CIPH_K
      (appendixA t q) (bitsOfBytesMsb N) (bitsOfBytesMsb P) (bitsOfBytesMsb A) h) := by
  obtain ⟨S, S₀, hS, e⟩ := generationEncryption_eq CIPH_K (appendixA t q) _ _ _ h
  rw [length_bitsOfBytesMsb] at hS
  rw [Same, e, ← mac t q hc, ← (crypt t q hc hS []).1, ← (crypt t q hc hS _).2, bitsOfBytesMsb_append]; rfl

/-- 6.2, on all strings of bytes. The outside function takes `C` in two parts, and leaves steps 1 and 7 to its
caller. Both sides accept `Clen = Tlen`, which step 1 refuses as printed. -/
theorem decryptWith (N A C : Bytes) : (decryptionVerification CIPH_K (appendixA t q)
      (bitsOfBytesMsb N) (bitsOfBytesMsb A) (bitsOfBytesMsb C)).map (·.toList) =
    if t ≤ C.length ∧ N.length + q = 15 ∧ Ccm.valid t N.length A.length (C.length - t) then
      (Ccm.decryptWith ciph t N (C.take (C.length - t)) A (C.drop (C.length - t))).map bitsOfBytesMsb
    else none := by
  rw [decryptionVerification_eq, show len(bitsOfBytesMsb C) - 8 * t = 8 * (C.length - t) by simp; omega]
  by_cases short : C.length < t
  · rw [if_yes (by simp; omega), if_no (by omega)]
  have l : (C.take (C.length - t)).length = C.length - t := by simp
  rw [if_no (by simp; omega), ← bitsOfBytesMsb_take, ← bitsOfBytesMsb_drop]
  generalize C.take (C.length - t) = X, C.drop (C.length - t) = T at l
  rw [← l]
  cases hS : masks CIPH_K (appendixA t q) (bitsOfBytesMsb N) (8 * X.length) with
  | none =>
    refine (if_no (fun h => ?_) ..).symm
    have := (inputs t q N A (length_bitsOfBytesMsb X)).2 h.2
    exact not_valid_of_counters _ (by rw [length_bitsOfBytesMsb]; exact Option.map_eq_none_iff.1 hS) ⟨this.1, this.2.2⟩
  | some S =>
    have := inputs t q N A (P := add (bitsOfBytesMsb X) S.1) (p := X.length) (by simp [(length_masks _ _ hS).1])
    simp only [Option.bind_some, ← (crypt t q hc hS []).1, ← (crypt t q hc hS _).2] at this ⊢
    split
    next h =>
      rw [if_yes (c := _ ∧ _) ⟨by omega, this.1 h⟩, ← mac t q hc, Ccm.decryptWith]
      split
      next e => rw [if_yes (bitsOfBytesMsb_inj e)]; rfl
      next e => rw [if_no fun e' => e (congrArg _ e')]; rfl
    next h => rw [if_no fun h' => h (this.2 h'.2)]

omit hc [Parameters t q]

/-- An example of what the outside function does beyond these inputs: it passes over what follows `t` bytes of tag. -/
theorem longTag (N C A T X : Bytes) (h : T.length = t) :
    Ccm.decryptWith ciph t N C A (T ++ X) = Ccm.decryptWith ciph t N C A T := by
  have : Ccm.cryptTag ciph t N (T ++ X) = Ccm.cryptTag ciph t N T :=
    List.ext_getElem (by simp [Ccm.cryptTag, Ccm.xor]; omega) fun i hi _ => by
      simp [Ccm.cryptTag, Ccm.xor] at hi ⊢; rw [List.getElem_append_left (by omega)]
  simp only [Ccm.decryptWith, this]

open Fips197 in
/-- The outside AES, for every key of 16, 24 or 32 bytes. -/
theorem aes {Nk Nr : Nat} [Combination Nk Nr] (key : Vector Byte (4 * Nk)) :
    SameFunction (Ccm.aes key.toList) (onBits (n := 16) (CIPHER · Nr (KEYEXPANSION Nk key))) := (Sp80038a.aes key).1

end Agree.Sp80038c
