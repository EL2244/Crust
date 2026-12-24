import Agree.Sp80038d
import Standards.Rfc7253.Lemmas
import VerifiedGarbage.Spec.Ocb

/-! RFC 7253, in the reading of Agree/Sp80038d.lean: an outside block `x` is the block `bitsMsb x`, and an outside string
`X` of bytes is the string `bitsOfBytesMsb X`. Nonces, messages and tags are thus whole bytes. -/
namespace Agree.Rfc7253
open Standards Standards.Rfc7253
open Standards.Sp80038a (Block segments term)
open VG.Spec

private theorem xor (x y : Ocb.Block) : bitsMsb (x ^^^ y) = bitsMsb x ^^^ bitsMsb y := by ext i hi; simp

private theorem zero : bitsMsb (0 : Ocb.Block) = zeros 128 := by ext i hi; simp

/-! ## Notation -/

/-- Every string of 16 bytes. -/
theorem ofBytes (X : Bytes) (h : X.length = 16) : (bitsMsb (Ocb.ofBytes X)).toList = bitsOfBytesMsb X :=
  Sp80038d.ofBytes X h

/-- Every block. -/
theorem toBytes (x : Ocb.Block) : bitsOfBytesMsb (Ocb.toBytes x) = (bitsMsb x).toList := Sp80038d.toBytes x

/-- Every block. -/
theorem double (x : Ocb.Block) : bitsMsb (Ocb.double x) = double (bitsMsb x) := by
  rw [double_eq, Rfc5297.dbl_bitsMsb]; rfl

/-- The outside function halves at most `k` times, and every `k ≥ n` suffices. -/
theorem ntzAux (k n : Nat) (h : 0 < n) (hk : n ≤ k) : Ocb.ntzAux k n = ntz n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [Ocb.ntzAux, ntz]
    split
    · rw [dif_no (by omega)]
    · rw [dif_yes (by omega), ih _ (by omega) (by omega)]

/-- Every positive number. -/
theorem ntz (n : Nat) (h : 0 < n) : Ocb.ntz n = ntz n := ntzAux n n h (Nat.le_refl n)

/-- Every string of fewer than 16 bytes. -/
theorem pad (X : Bytes) (h : X.length < 16) : bitsMsb (Ocb.pad X) = pad (bitsOfBytesMsb X) := by
  have (k : Nat) : bitsOfBytesMsb (Ocb.zeros k) = .replicate (8 * k) false :=
    List.ext_getElem (by simp [Ocb.zeros]) fun i _ _ => by simp [Ocb.zeros, getElem_bitsOfBytesMsb]
  apply Vector.toList_inj.1
  rw [Ocb.pad, ofBytes _ (by simp [Ocb.zeros]; omega), bitsOfBytesMsb_append, bitsOfBytesMsb_append, this,
    show bitsOfBytesMsb [0x80] = true :: .replicate 7 false by decide +kernel, Standards.Rfc7253.pad, toList_first,
    List.take_append, List.take_of_length_le (by simp; omega), length_bitsOfBytesMsb,
    show 128 - 8 * X.length = 7 + 8 * (15 - X.length) + 1 by omega]
  simp [-List.reduceReplicate]; omega

private theorem blockAt (X : Bytes) :
    (List.range (X.length / 16)).map (fun i => bitsMsb (Ocb.blockAt X i)) = blocks (bitsOfBytesMsb X) := by
  refine List.ext_getElem (by simp [blocks]; omega) fun i hi _ => Vector.toList_inj.1 ?_
  simp at hi
  simp [blocks, Ocb.blockAt, ofBytes _ (show ((X.drop (16 * i)).take 16).length = 16 by simp; omega),
    bitsOfBytesMsb_take, bitsOfBytesMsb_drop, ← Nat.mul_assoc]

private theorem drop (X : Bytes) : bitsOfBytesMsb (X.drop (16 * (X.length / 16))) = rest (bitsOfBytesMsb X) := by
  rw [bitsOfBytesMsb_drop, rest, length_bitsOfBytesMsb]; congr 1; omega

/-! ## The algorithms, for any pair of ciphers that agree -/

variable {G : Parameters} {K : Vector Bool G.KEYLEN} {ciph inv : Ocb.Cipher}
  (hc : ∀ x, bitsMsb (ciph x) = G.ENCIPHER K (bitsMsb x)) (hi : ∀ x, bitsMsb (inv x) = G.DECIPHER K (bitsMsb x))
include hc

/-- `L_*`, `L_$` and every `L_i`. -/
theorem keyDependent : bitsMsb (ciph 0) = (keyDependent G K).1 ∧
    bitsMsb (Ocb.lDollar (ciph 0)) = (keyDependent G K).2.1 ∧
    ∀ i, bitsMsb (Ocb.lAt (ciph 0) i) = (keyDependent G K).2.2 i := by
  simp only [Standards.Rfc7253.keyDependent, ← zero, ← hc, ← double]
  refine ⟨trivial, rfl, fun i => ?_⟩
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.repeat, ← ih, ← double]; rfl

/-- Every string. -/
theorem hash (A : Bytes) : bitsMsb (Ocb.hash ciph (ciph 0) A) = HASH G K (bitsOfBytesMsb A) := by
  obtain ⟨star, -, L⟩ := keyDependent hc
  have range : List.range (A.length / 16) = (between 1 (len(bitsOfBytesMsb A) / 128)).map (·.val - 1) :=
    List.ext_getElem (by simp [between]; omega) (by simp [between])
  simp only [HASH, List.forIn_pure_yield_eq_foldl, pure_bind, Ocb.hash, range, List.foldl_map, pad_eq]
  generalize hs : List.foldl _ ((0 : Ocb.Block), (0 : Ocb.Block)) _ = s
  rw [show (zeros 128, zeros 128) = Prod.map bitsMsb bitsMsb ((0 : Ocb.Block), (0 : Ocb.Block)) by rw [← zero]; rfl,
    List.foldl_hom (Prod.map bitsMsb bitsMsb), hs]
  · simp only [toList_substring, Nat.add_sub_cancel, List.take_of_length_le (Nat.le_of_eq (List.length_drop ..))]
    rw [← rest, ← drop, ← pad _ (by simp; omega), apply_ite bitsMsb, xor, hc, xor, xor, star]
    split
    next h => rw [dif_yes (by simp at *; omega)]; rfl
    next h => rw [dif_no (by simp at *; omega)]; rfl
  · rintro s ⟨i, h⟩
    have := toList_segments (bitsOfBytesMsb A) _ (Nat.le_refl _) (by bound) (by bound)
    rw [List.take_length, ← blockAt] at this
    replace := congrArg (·[i - 1]?) this
    simp [show i - 1 < A.length / 16 by simp at h; omega, show i - 1 < 8 * A.length / 128 by simp at h; omega] at this
    simp only [Prod.map, xor, hc, L, Nat.sub_add_cancel h.1, ntz _ h.1, term, ← this, toList_substring,
      length_bitsOfBytesMsb]; rfl

omit hc in
/-- The formatted nonce, which the outside function builds as a number. -/
private theorem nonce {t : Nat} (ht : G.TAGLEN = 8 * t) (N : Bytes) (h) :
    bitsMsb ((BitVec.ofNat 128 (8 * t % 128) <<< 121) ||| ((1 : Ocb.Block) <<< (8 * N.length)) |||
      BitVec.ofNat 128 (N.foldl (fun acc b => 256 * acc + b.toNat) 0)) = Nonce G (bitsOfBytesMsb N) h := by
  have : N.foldl (fun a b => 256 * a + b.toNat) 0 = natOfBitsMsb (bitsOfBytesMsb N) := by
    rw [natOfBitsMsb_bitsOfBytesMsb, natOfBytesBE, natOfBytesLE, List.foldr_reverse]
    simp only [Nat.add_comm]
  rw [this, ← ht, ← length_bitsOfBytesMsb]
  generalize bitsOfBytesMsb N = N at *
  ext i hi
  simp only [Nonce, num2str, binary, getElem_first, getElem_bitsMsb, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, natOfBitsMsb, testBit_natOfBitsLsb, List.getElem_append]
  have : ((G.TAGLEN : Int) % 128).toNat = G.TAGLEN % 128 := by omega
  have last : N.reverse[127 - i]?.getD false = if h : 127 - i < len(N) then N[len(N) - 1 - (127 - i)] else false := by
    split <;> simp [*]
  repeat' split
  all_goals simp only [List.length_append, Vector.length_toList, List.length_singleton] at *
  · simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_one, show 127 - i - 121 = 6 - i by omega, *]; grind
  · simp [BitVec.getLsbD_one, last]; grind
  · simp [BitVec.getLsbD_one, last]; grind
  · simp [BitVec.getLsbD_one, last]; grind

/-- Every nonce of at most 15 bytes, the empty one among them, and every tag length of whole bytes. -/
theorem offset0 {t : Nat} (ht : G.TAGLEN = 8 * t) (N : Bytes) (h) :
    bitsMsb (Ocb.offset0 ciph t N) = Offset_0 G K (bitsOfBytesMsb N) h := by
  have low (n : Ocb.Block) : bottom (bitsMsb n) = (n.extractLsb' 0 6).toNat := by
    rw [bottom, str2num, int, natOfBitsMsb, ← natOfBitsLsb_bitsLsb]
    refine congrArg _ (List.ext_getElem (by simp) fun i hi _ => ?_)
    simp at hi
    simp [← BitVec.getLsbD_eq_getElem, hi]; congr 1; omega
  have top (n : Ocb.Block) : Ktop G K (bitsMsb n) = bitsMsb (ciph (n &&& ~~~63)) := by
    rw [hc, Ktop]; refine congrArg _ (Vector.ext fun i hi => ?_)
    have : ∀ j : Fin 128, (~~~63 : Ocb.Block).getLsbD (127 - j.val) = decide (j.val < 122) := by decide +kernel
    have := this ⟨i, hi⟩
    rw [Vector.getElem_append, getElem_bitsMsb, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, this]
    split <;> simp [← BitVec.getLsbD_eq_getElem, *]
  have stretch (k : Ocb.Block) : Stretch (bitsMsb k) = bitsMsb (k ++ (k.extractLsb' 64 64 ^^^ k.extractLsb' 56 64)) := by
    rw [bitsMsb_append, Stretch]; refine congrArg _ (Vector.ext fun i hi => ?_)
    simp [← BitVec.getLsbD_eq_getElem, show 63 - i < 64 by omega]; congr 2 <;> omega
  have window (s : BitVec 192) (b : Nat) (h) :
      substring (bitsMsb s) (1 + b) (128 + b) h = bitsMsb (s.extractLsb' (64 - b) 128) := by
    ext i hi
    simp at h
    simp [← BitVec.getLsbD_eq_getElem, show 127 - i < 128 by omega]; congr 1; omega
  simp only [Offset_0, ← nonce ht, low, top, stretch, window]; rfl

private theorem loop {f : Ocb.Cipher} {F : Block 128 → Block 128} (hf : ∀ x, bitsMsb (f x) = F (bitsMsb x))
    (c : Ocb.Block → Ocb.Block → Ocb.Block) (C : Block 128 → Block 128 → Block 128)
    (hC : ∀ x y, bitsMsb (c x y) = C (bitsMsb x) (bitsMsb y)) (o : Ocb.Block) (x : Nat → Ocb.Block) (k : Nat) :
    let s := (List.range k).foldl (fun (s : Ocb.Block × Ocb.Block × Bytes) i =>
      let o := s.1 ^^^ Ocb.lAt (ciph 0) (Ocb.ntz (i + 1))
      (o, s.2.1 ^^^ c (x i) (o ^^^ f (x i ^^^ o)), s.2.2 ++ Ocb.toBytes (o ^^^ f (x i ^^^ o)))) (o, 0, [])
    let V := (List.range k).map fun i => bitsMsb (x i)
    bitsMsb s.1 = offset G K (bitsMsb o) k ∧
      bitsMsb s.2.1 = (List.zipWith C V (whole G K F (bitsMsb o) V)).foldl (· ^^^ ·) (zeros 128) ∧
      bitsOfBytesMsb s.2.2 = join (whole G K F (bitsMsb o) V) [] := by
  induction k with
  | zero => exact ⟨rfl, zero, rfl⟩
  | succ k ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append] at *
    simp only [xor, hC, hf, ih, bitsOfBytesMsb_append, toBytes, ntz _ k.succ_pos, (keyDependent hc).2.2]
    simp [offset, whole, join, List.mapIdx_append, List.zipWith_append]

private theorem tag (O : Block 128) (A R : Bytes) (V : List (Block 128)) {o s : Ocb.Block} (h : R.length < 16)
    (ho : bitsMsb o = offset G K O V.length) (hs : bitsMsb s = V.foldl (· ^^^ ·) (zeros 128)) :
    tag G K O (bitsOfBytesMsb A) V (bitsOfBytesMsb R) = bitsMsb (if R.length > 0 then
      ciph (s ^^^ Ocb.pad R ^^^ (o ^^^ ciph 0) ^^^ Ocb.lDollar (ciph 0)) ^^^ Ocb.hash ciph (ciph 0) A
    else ciph (s ^^^ o ^^^ Ocb.lDollar (ciph 0)) ^^^ Ocb.hash ciph (ciph 0) A) := by
  obtain ⟨star, dollar, -⟩ := keyDependent hc
  simp only [Standards.Rfc7253.tag, ← ho, ← hs, ← star, ← dollar, ← hash hc, ← pad R h, ← xor, ← hc,
    length_bitsOfBytesMsb, apply_ite bitsMsb, show 8 * R.length > 0 ↔ R.length > 0 by omega]

private theorem final (O : Block 128) (R : Bytes) (m : Nat) {o : Ocb.Block} (ho : bitsMsb o = offset G K O m) :
    final G K O m (bitsOfBytesMsb R) = bitsOfBytesMsb (Ocb.xor R (Ocb.toBytes (ciph (o ^^^ ciph 0)))) := by
  rw [Standards.Rfc7253.final, ← ho, ← (keyDependent hc).1, ← xor, ← hc, ← toBytes]
  exact List.ext_getElem (by simp [Ocb.xor, Nat.mul_min_mul_left]) fun i _ _ => by simp [Ocb.xor, getElem_bitsOfBytesMsb]

variable {t : Nat} (ht : G.TAGLEN = 8 * t)
include ht

/-- Every nonce of at most 15 bytes, all associated data and plaintexts, and tags of 0 to 16 bytes. -/
theorem encryptWith (N A P : Bytes) (h) :
    let C := Ocb.encryptWith ciph (ciph 0) t N A P
    bitsOfBytesMsb (C.1 ++ C.2) =
      (OCB_ENCRYPT G K (bitsOfBytesMsb N) (bitsOfBytesMsb A) (bitsOfBytesMsb P) h).toList := by
  obtain ⟨h1, h2, h3⟩ := loop hc hc (fun x _ => x) (fun x _ => x) (fun _ _ => rfl)
    (Ocb.offset0 ciph t N) (Ocb.blockAt P) (P.length / 16)
  have l : (blocks (bitsOfBytesMsb P)).length = P.length / 16 := by simp [← blockAt]
  simp only [blockAt, (zipWith_whole ..).1] at h2 h3
  simp only [OCB_ENCRYPT_eq, ← offset0 hc ht, core, ← drop, l, final hc _ _ _ h1,
    tag hc _ A _ _ (show (P.drop (16 * (P.length / 16))).length < 16 by simp; omega) (l ▸ h1) h2]
  rw [join, ← List.append_nil (List.flatten _), ← join, ← h3, ht, ← toBytes, ← bitsOfBytesMsb_take,
    ← bitsOfBytesMsb_append, ← bitsOfBytesMsb_append, Ocb.encryptWith]
  dsimp only
  split
  · rfl
  · simp [List.length_eq_zero_iff.1 (show (P.drop (16 * (P.length / 16))).length = 0 by omega), Ocb.xor]

include hi

/-- The same nonces and associated data, all encrypted plaintexts, and every tag of the given length. -/
theorem decryptWith (N A C T : Bytes) (hT : T.length = t) (h) :
    (Ocb.decryptWith ciph inv (ciph 0) t N A C T).map bitsOfBytesMsb =
      (OCB_DECRYPT G K (bitsOfBytesMsb N) (bitsOfBytesMsb A) (bitsOfBytesMsb (C ++ T)) h).map (·.toList) := by
  obtain ⟨h1, h2, h3⟩ := loop hc hi (fun _ y => y) (fun _ y => y) (fun _ _ => rfl)
    (Ocb.offset0 ciph t N) (Ocb.blockAt C) (C.length / 16)
  have l : (blocks (bitsOfBytesMsb C)).length = C.length / 16 := by simp [← blockAt]
  have cut : len(bitsOfBytesMsb (C ++ T)) - G.TAGLEN = len(bitsOfBytesMsb C) := by simp [*]
  simp only [blockAt, (zipWith_whole ..).2] at h2 h3
  simp only [OCB_DECRYPT_eq, cut]
  simp only [bitsOfBytesMsb_append, List.take_left, List.drop_left, ← offset0 hc ht, core, ← drop C, l,
    final hc _ _ _ h1]
  generalize hR : Ocb.xor (C.drop _) _ = R
  have short : R.length = (C.drop (16 * (C.length / 16))).length := by simp [← hR, Ocb.xor, Ocb.toBytes]; omega
  have parts := blocks_rest_join (whole G K (G.DECIPHER K) (bitsMsb (Ocb.offset0 ciph t N)) (blocks (bitsOfBytesMsb C)))
    (R := bitsOfBytesMsb R) (by simp [short]; omega)
  rw [parts.1, parts.2, tag hc _ A R _ (by simp [short]; omega) (by rw [length_whole, l]; exact h1) h2, join,
    ← List.append_nil (List.flatten _), ← join, ← h3, ht, ← toBytes, ← bitsOfBytesMsb_take, ← bitsOfBytesMsb_append,
    Ocb.decryptWith, short]
  simp only [apply_ite (Option.map _), Option.map_some, Option.map_none]
  split
  · exact ite_congr (propext ⟨fun e => hR ▸ congrArg _ e, fun e => hR ▸ bitsOfBytesMsb_inj e⟩)
      (fun _ => hR ▸ rfl) fun _ => rfl
  · obtain rfl : R = [] := List.length_eq_zero_iff.1 (by omega)
    exact ite_congr (propext ⟨congrArg _, bitsOfBytesMsb_inj⟩) (fun _ => by rw [List.append_nil]) fun _ => rfl

omit hc hi ht

/-- The outside function takes the tag apart from the rest, and refuses every tag of another length. -/
theorem otherTag (L : Ocb.Block) (N A C T : Bytes) (h : t ≤ 16) (hT : T.length ≠ t) :
    Ocb.decryptWith ciph inv L t N A C T = none :=
  if_no (fun e => hT (by rw [← e]; simp [Ocb.toBytes, h])) ..

/-! ## OCB with AES -/

open Fips197 (Combination)
variable {Nk Nr : Nat} [Combination Nk Nr] (key : Vector Byte (4 * Nk))

/-- AES and its inverse, for every key of 16, 24 or 32 bytes, here and below. -/
theorem aes (TAGLEN h) (x : Ocb.Block) :
    bitsMsb (Ocb.aes key.toList x) = (AES Nk TAGLEN h).ENCIPHER (first _ (bitsOfBytesMsb key)) (bitsMsb x) ∧
    bitsMsb (Ocb.aesInv key.toList x) = (AES Nk TAGLEN h).DECIPHER (first _ (bitsOfBytesMsb key)) (bitsMsb x) := by
  have : (Vector.ofFn fun i : Fin 16 => (Ocb.toBytes x).getD i 0) = bytesOfBitsMsb (n := 16) (bitsMsb x) := by
    apply Vector.toList_inj.1; apply bitsOfBytesMsb_inj
    rw [bitsOfBytesMsb_bytesOfBitsMsb, ← toBytes]; rfl
  have hk (h) : bytesOfBitsMsb (first (8 * (4 * Nk)) (bitsOfBytesMsb key) h) = key :=
    Vector.toList_inj.1 ((Rfc5116.bytesOfBitsMsb_eq_iff ..).2 (List.take_of_length_le (by simp)))
  simp only [← Vector.toList_inj, Ocb.aes, Ocb.aesWith, Ocb.aesInv, Ocb.aesInvWith, ofBytes _ Vector.length_toList, this,
    Vector.length_toList, show 4 * Nk / 4 = Nk by omega, Agree.Fips197.aes, hk, onBits, toList_first]
  simp [List.take_of_length_le]

/-- The inputs of `encryptWith`. -/
theorem encrypt (N P A : Bytes) (h hN) :
    let C := Ocb.encryptWith (Ocb.aes key.toList) (Ocb.aes key.toList 0) t N A P
    C.1 ++ C.2 = (encrypt Nk (8 * t) h key N P A hN).toList := by
  have := encryptWith (G := AES Nk (8 * t) h.2) (fun x => (aes key _ h.2 x).1) rfl N A P (by bound)
  refine bitsOfBytesMsb_inj (this.trans ?_)
  rw [Standards.Rfc7253.encrypt, bitsOfBytesMsb_bytesOfBitsMsb, Vector.toList_cast]

/-- The inputs of `decryptWith`. -/
theorem decrypt (N A C T : Bytes) (hT : T.length = t) (h hN) :
    Ocb.decryptWith (Ocb.aes key.toList) (Ocb.aesInv key.toList) (Ocb.aes key.toList 0) t N A C T =
      decrypt Nk (8 * t) h key N A (C ++ T) hN := by
  refine Option.ext fun P => ?_
  rw [Standards.Rfc7253.decrypt, dif_no (by simp; omega), Rfc5297.bytes_eq_some,
    ← decryptWith (fun x => (aes key _ h.2 x).1) (fun x => (aes key _ h.2 x).2) rfl N A C T hT]
  exact (Option.map_inj_right (o' := some P) fun _ _ => bitsOfBytesMsb_inj).symm

/-- The outside test of lengths admits the nonces of 3.1, and all tags of whole bytes that 3 admits but the empty one. -/
theorem lengthsOk (P_MAX A_MAX n : Nat) [NeZero P_MAX] [NeZero A_MAX] (TAGLEN h) :
    Ocb.lengthsOk t n ↔ (0 < t ∧ 8 * t ≤ 128) ∧
      (named P_MAX A_MAX Nk TAGLEN h).N_MIN ≤ n ∧ n ≤ (named P_MAX A_MAX Nk TAGLEN h).N_MAX := by
  simp [Ocb.lengthsOk]; omega

end Agree.Rfc7253
