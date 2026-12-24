import Agree.Fips197
import Standards.Basic.Lsb
import Standards.Pseudocode.Lemmas
import Standards.Rfc8452.Lemmas
import VerifiedGarbage.Spec.GcmSiv

/-! RFC 8452. Both sides work on bytes, and on elements of the field as numbers of 128 bits. -/
namespace Agree.Rfc8452
open Standards Standards.Rfc8452
open Pseudocode hiding encrypt decrypt
open Standards.Fips197 (Block)
open VG.Spec

/-! ## Encodings -/

private theorem le (k x : Nat) : ((List.range k).map fun i => BitVec.ofNat 8 (x / 256 ^ i)) =
    (bytesLE (.ofNat (8 * k) x)).toList := by
  refine List.ext_getElem (by simp) fun i hi _ => BitVec.eq_of_getLsbD_eq fun j hj => ?_
  simp at hi
  rw [List.getElem_map, List.getElem_range, BitVec.getLsbD_ofNat, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul,
    Nat.testBit_div_two_pow]
  simp only [bytesLE, Vector.getElem_toList, Vector.getElem_ofFn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
  simp [hj, show 8 * i + j < 8 * k by omega, Nat.add_comm j]

/-- Every number below `2^32`. The outside function reduces larger ones. -/
theorem le32 (i : Fin (2 ^ 32)) : GcmSiv.le32 i = (little_endian_uint32 i).toList := by
  rw [GcmSiv.le32, le, little_endian_uint32]; congr 2; exact BitVec.eq_of_toNat_eq (by simp)

/-- Every number below `2^64`. The outside function reduces larger ones. -/
theorem le64 (i h) : GcmSiv.le64 i = (little_endian_uint64 i h).toList := by
  rw [GcmSiv.le64, le, little_endian_uint64]; congr 2; exact BitVec.eq_of_toNat_eq (by simp; omega)

/-- Every string of 4 bytes. -/
theorem leNat (s : Vector Byte 4) : GcmSiv.leNat s.toList = read_little_endian_uint32 s := rfl

/-- Every string. -/
theorem pad16 (X : Bytes) : GcmSiv.pad16 X = padded X := by
  rw [padded, GcmSiv.pad16, GcmSiv.zeros, val_mod]; congr 2; omega

/-! ## POLYVAL -/

private theorem testBit_leNat (X : Bytes) (i : Nat) :
    (GcmSiv.leNat X).testBit i = (natOfBitsLsb (bitsOfBytesLsb X)).testBit i := by
  congr 1
  induction X with
  | nil => rfl
  | cons b X ih => rw [bitsOfBytesLsb_cons, natOfBitsLsb_append, natOfBitsLsb_bitsLsb, ← ih, Vector.length_toList]; rfl

/-- Every string of 16 bytes. -/
theorem ofBytes (s : Block) : GcmSiv.ofBytes s.toList = element s :=
  congrArg _ (Nat.eq_of_testBit_eq (testBit_leNat _))

/-- Every element. -/
theorem toBytes (a : Element) : GcmSiv.toBytes a = (string a).toList := by
  apply bitsOfBytesLsb_inj
  rw [string, bitsOfBytesLsb_bytesOfBitsLsb]
  refine List.ext_getElem (by simp [GcmSiv.toBytes]) fun i _ hi => ?_
  simp [getElem_bitsOfBytesLsb, GcmSiv.toBytes, ← BitVec.getLsbD_eq_getElem, show i % 8 < 8 by omega, Nat.div_add_mod]

/-- The irreducible polynomial, which the outside constant gives without its leading term. -/
theorem poly : poly GcmSiv.poly ^^^ x 128 = irreducible := by decide +kernel

theorem xInv128 : GcmSiv.xInv128 = x_128 := by decide +kernel

private theorem mulX_eq (a : Element) : GcmSiv.mulX a = double r a := by
  rw [GcmSiv.mulX, double, BitVec.msb_eq_getLsbD_last, show GcmSiv.poly = r by decide +kernel]

/-- Every pair of elements. The product with `b` takes each step of Horner's rule for `a * 1` to that for
`a * b`. -/
theorem mul (a b : Element) : GcmSiv.mul a b = a • b := by
  have shift (k c) (a : Element) : multiple r (double r a) c k = double r (multiple r a c k) := by
    induction k generalizing a c with
    | zero => simp [multiple, double]
    | succ k ih => simp only [multiple, double_xor, ih]; split <;> simp [double]
  have add (k c d) (a : Element) : multiple r a (c ^^^ d) k = multiple r a c k ^^^ multiple r a d k := by
    induction k generalizing a c d with
    | zero => simp [multiple]
    | succ k ih =>
      have : (if (c ^^^ d) % 2 = 1 then a else 0) = (if c % 2 = 1 then a else 0) ^^^ if d % 2 = 1 then a else 0 := by
        by_cases c % 2 = 1 <;> by_cases d % 2 = 1 <;> simp [Nat.xor_mod_two_eq_one, *]
      simp only [multiple, Nat.xor_div_two, ih, this]; ac_rfl
  have left : ∀ b : Element, multiple r 1 b.toNat 128 = b := additive_ext (g := id)
    (fun _ _ => by rw [BitVec.toNat_xor, add]) (fun _ _ => rfl) (by decide +kernel)
  have right : ∀ a : Element, GcmSiv.mul a 1 = a := by
    refine additive_ext (g := id) (fun a a' => ?_) (fun _ _ => rfl) (by decide +kernel)
    let step (a z : Element) (i : Nat) := if a.getLsbD (127 - i) then GcmSiv.mulX z ^^^ 1 else GcmSiv.mulX z
    have (l : List Nat) (z z') : l.foldl (step (a ^^^ a')) (z ^^^ z') = l.foldl (step a) z ^^^ l.foldl (step a') z' := by
      induction l generalizing z z' with
      | nil => rfl
      | cons i l ih =>
        rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, ← ih]
        simp only [step, mulX_eq, BitVec.getLsbD_xor, double_xor, ite_xor]
    exact this _ 0 0
  rw [mul_eq_multiple, ← congrArg (multiple r · b.toNat 128) (right a), GcmSiv.mul, GcmSiv.mul]
  rw [← List.foldl_hom (multiple r · b.toNat 128),
    show multiple r 0 b.toNat 128 = 0 by simpa using multiple_xor r 0 0 ..]
  intro z i
  simp only [mulX_eq]; split <;> simp only [multiple_xor, shift, left]

/-- Every element. -/
theorem mulX (a : Element) : GcmSiv.mulX a = a • x 1 := by
  rw [mulX_eq, mul_eq_multiple]
  exact additive_ext (g := (multiple r · (x 1 : Element).toNat 128)) (double_xor r) (fun _ _ => multiple_xor ..) (by decide +kernel) a

/-- Every pair of elements. -/
theorem dot (a b : Element) : GcmSiv.dot a b = dot a b := by rw [GcmSiv.dot, mul, mul, xInv128]; rfl

/-- Every key and every sequence of elements. -/
theorem polyval (H : Element) (X : List Element) : GcmSiv.polyval H X = POLYVAL H X := by
  simp only [GcmSiv.polyval, GcmSiv.polyvalFrom, dot, POLYVAL_eq]

/-- Every key and every string of whole blocks. -/
theorem polyvalBytes (H : Block) (X : Bytes) (h) :
    GcmSiv.toBytes (GcmSiv.polyval (GcmSiv.ofBytes H.toList) (GcmSiv.elems X)) = (POLYVAL_bytes H X h).toList := by
  rw [toBytes, polyval, ofBytes, POLYVAL_bytes, POLYVAL_strings]
  congr 3
  exact List.ext_getElem (by simp [GcmSiv.elems]) fun i _ _ => by simp [GcmSiv.elems, ← ofBytes]

/-! ## Keys and the counter mode -/

variable {n : Nat} [KeyLength n]

/-- Every key of 16 or 32 bytes, here and below, and every block. -/
theorem aes (K : Vector Byte n) (X : Block) : GcmSiv.aes K.toList X.toList = (AES K X).toList := by
  have : (Vector.ofFn fun i : Fin 16 => X.toList.getD i 0) = X := by ext1; simp [*]
  rw [GcmSiv.aes, GcmSiv.aesWith, this, Vector.length_toList, AES]
  obtain rfl | rfl := KeyLength.mem (n := n)
  · exact congrArg _ (Fips197.aes128 X K).1
  · exact congrArg _ (Fips197.aes256 X K).1

/-- Every nonce of 12 bytes, here and below. -/
theorem deriveKeys (K : Vector Byte n) (N : Vector Byte 12) :
    GcmSiv.deriveKeys (GcmSiv.aes K.toList) n N.toList = (messageKeys K N).map (·.toList) (·.toList) := by
  rw [← derive_keys_eq]
  have half (i : Fin (2 ^ 32)) : GcmSiv.aes K.toList (GcmSiv.le32 i ++ N.toList) =
      (AES K (little_endian_uint32 i ++ N)).toList := by rw [le32, ← Vector.toList_append]; exact aes ..
  obtain rfl | rfl := KeyLength.mem (n := n) <;>
    simp only [derive_keys, Nat.reduceEqDiff, ↓reduceDIte, Prod.map, Vector.cast_rfl] <;>
    repeat rw [Vector.toList_append]
  all_goals simp [GcmSiv.deriveKeys, ← half, List.range_succ]; rfl

/-- Every block and every number of steps. -/
theorem counterBlock (T : Block) (i : Nat) : GcmSiv.counterBlock T.toList i = (counter T i).toList := by
  have read (s : Vector Byte 4) : GcmSiv.le32 (GcmSiv.leNat s.toList % 2 ^ 32) = s.toList := by
    apply bitsOfBytesLsb_inj
    refine List.ext_getElem (by simp [GcmSiv.le32]) fun i _ hi => ?_
    simp at hi
    rw [getElem_bitsOfBytesLsb]
    simp only [GcmSiv.le32, List.getElem_map, List.getElem_range, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat,
      show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, testBit_leNat,
      testBit_natOfBitsLsb, Nat.mod_add_div]
    simp [hi, show i % 8 < 8 by omega]
  have write (x : Nat) : GcmSiv.leNat (GcmSiv.le32 x) = x % 2 ^ 32 := by
    simp [GcmSiv.le32, GcmSiv.leNat, List.range_succ]; omega
  have parts (T : Block) : T.toList.take 4 = (slice T 0 4 : Vector Byte 4).toList ∧
      T.toList.drop 4 = (slice T 4 16 : Vector Byte 12).toList := by simp [toList_slice, List.take_of_length_le]
  induction i generalizing T with
  | zero => rw [GcmSiv.counterBlock, Nat.add_zero, (parts T).1, read, ← (parts T).1, List.take_append_drop, counter]
  | succ i ih =>
    rw [counter, ← ih, advance, Vector.toList_append, ← little_endian_uint32, ← read_little_endian_uint32, ← le32, GcmSiv.counterBlock, GcmSiv.counterBlock,
      List.take_left' (by simp [GcmSiv.le32]), List.drop_left' (by simp [GcmSiv.le32]), write, (parts T).1, (parts T).2,
      leNat, val_mod]
    congr 2; omega

/-- Every block and every string. -/
theorem ctr (K : Vector Byte n) (T : Block) (X : Bytes) :
    GcmSiv.ctr (GcmSiv.aes K.toList) T.toList X = (counterMode K T X).toList := by
  have stream (f : Nat → Block) (m k : Nat) : (List.range' k m).flatMap (fun i => (f i).toList) =
      (List.range (16 * m)).map fun i => (f (k + i / 16))[i % 16]'(Nat.mod_lt _ (by decide)) := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [List.range'_succ, List.flatMap_cons, ih]
      refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
      simp only [List.getElem_append, Vector.length_toList, List.getElem_map, List.getElem_range, Vector.getElem_toList]
      split
      · simp only [show k + i / 16 = k by omega, show i % 16 = i by omega]
      · simp only [show k + 1 + (i - 16) / 16 = k + i / 16 by omega, show (i - 16) % 16 = i % 16 by omega]
  simp only [GcmSiv.ctr, counterBlock, aes, List.range_eq_range', ← AES_CTR_eq, toList_AES_CTR]
  rw [stream fun i => AES K (counter T i)]
  exact List.ext_getElem (by simp; omega) fun i _ _ => by
    rw [List.getElem_zipWith, List.getElem_mapIdx, BitVec.xor_comm]; simp

/-- Every tag. -/
theorem initialCounter (T : Block) : GcmSiv.initialCounter T.toList = (initialCounter T).toList :=
  List.ext_getElem (by simp [GcmSiv.initialCounter]) fun i _ hi => by
    simp at hi
    by_cases h : i = 15 <;> simp [GcmSiv.initialCounter, Standards.Rfc8452.initialCounter, h, hi, Ne.symm]

/-! ## Encryption and decryption -/

/-- The tag, for strings of at most `2^36` bytes. -/
theorem tagInput (E : Vector Byte n) (H : Block) (N : Vector Byte 12) (P A : Bytes) (h) :
    GcmSiv.aes E.toList (GcmSiv.tagInput H.toList N.toList P A) =
      (tag E N (POLYVAL_bytes H (series A P h) (dvd_length_series ..))).toList := by
  simp only [tag]
  rw [← aes, GcmSiv.tagInput, pad16, pad16, Nat.mul_comm 8, Nat.mul_comm 8, le64 _ h.1, le64 _ h.2,
    ← Vector.toList_append, show padded A ++ padded P ++ (little_endian_uint64 _ h.1 ++ little_endian_uint64 _ h.2).toList =
      series A P h from rfl,
    polyvalBytes _ _ (dvd_length_series A P h)]
  generalize POLYVAL_bytes _ _ _ = S
  refine congrArg _ (List.ext_getElem (by simp) fun i _ hi => ?_)
  simp at hi
  have nonce (j : Nat) (hj : j < 16) (h₁ h₂) : ((slice S 0 12 h₁ ^^^ N) ++ (slice S 12 16 h₂ : Vector Byte 4))[j] =
      S[j] ^^^ N.toList.getD j 0 := by
    rw [Vector.getElem_append]; split <;> simp_all [getElem_slice]
    congr 1; omega
  simp only [Vector.getElem_toList, Vector.getElem_set, nonce]
  by_cases h : i < 12 <;> by_cases h' : i = 15 <;> simp [Ne.symm, *]

/-- Every plaintext and additional data of at most `2^36` bytes. The outside function leaves the check of lengths to its
caller. -/
theorem encryptWith (K : Vector Byte n) (N : Vector Byte 12) (P A : Bytes) (h : P.length ≤ 2 ^ 36 ∧ A.length ≤ 2 ^ 36) :
    let C := GcmSiv.encryptWith (GcmSiv.aes K.toList) n N.toList P A
    C.1 ++ C.2 = (encrypt K N P A h).toList := by
  simp only [GcmSiv.encryptWith, deriveKeys, Prod.map, tagInput _ _ N P A (by omega), initialCounter, ctr]
  rw [encrypt, Vector.toList_append]

/-- Every encrypted plaintext and additional data of at most `2^36` bytes, and every tag of 16 bytes. -/
theorem decryptWith (K : Vector Byte n) (N : Vector Byte 12) (C A : Bytes) (T : Block)
    (h : C.length ≤ 2 ^ 36 ∧ A.length ≤ 2 ^ 36) :
    GcmSiv.decryptWith (GcmSiv.aes K.toList) n N.toList C A T.toList = (decrypt K N (C ++ T) A h.2).map (·.toList) := by
  have front (h) : (first ((C ++ T.toList).length - 16) (C ++ T.toList) h).toList = C := by simp
  have back (h) : first 16 ((C ++ T.toList).drop ((C ++ T.toList).length - 16)) h = T :=
    Vector.toList_inj.1 (by simp [List.take_of_length_le])
  simp only [decrypt]
  rw [dif_no (by simp; omega)]
  simp only [GcmSiv.decryptWith, deriveKeys, Prod.map, initialCounter, back, ← ctr, front, ne_eq, ite_not,
    apply_ite (Option.map _), Option.map_some, Option.map_none, Vector.toList_cast]
  rw [tagInput _ _ _ _ _ (by simp [ctr]; omega)]
  simp only [Vector.toList_inj, eq_comm (a := T)]

omit [KeyLength n] in
/-- The outside function takes the tag apart from the rest. It refuses every tag of another length, as `decrypt`
refuses a ciphertext that is shorter than a tag. -/
theorem otherTag (K : Vector Byte n) (N : Vector Byte 12) (C A T : Bytes) (h : T.length ≠ 16) :
    GcmSiv.decryptWith (GcmSiv.aes K.toList) n N.toList C A T = none :=
  if_no (fun e => h (by rw [← e]; simp [GcmSiv.aes, GcmSiv.aesWith])) ..

/-- Beyond the limits the text fails, and the outside functions go on: additional data of more than `2^36` bytes. -/
theorem tooLong (K : Vector Byte n) (N : Vector Byte 12) (A : Bytes) (h : 2 ^ 36 < A.length) :
    let C := GcmSiv.encryptWith (GcmSiv.aes K.toList) n N.toList [] A
    GcmSiv.decryptWith (GcmSiv.aes K.toList) n N.toList C.1 A C.2 = some [] ∧
      Pseudocode.encrypt K N [] A = none ∧ (Pseudocode.decrypt K N (C.1 ++ C.2) A).map (·.toList) = none := by
  rw [encrypt_eq, dif_no (by omega)]
  simp only [decrypt_eq]
  rw [dif_no (by omega)]
  simp [GcmSiv.encryptWith, GcmSiv.decryptWith, GcmSiv.ctr]

/-- The two AEAD algorithms, on all inputs within their limits. -/
theorem aeadEncrypt (N P A : Bytes) (h) :
    (∀ K, let C := GcmSiv.encryptWith (GcmSiv.aes K.toList) 16 N P A
      C.1 ++ C.2 = (AEAD_AES_128_GCM_SIV.encrypt K N P A h).toList) ∧
    (∀ K, let C := GcmSiv.encryptWith (GcmSiv.aes K.toList) 32 N P A
      C.1 ++ C.2 = (AEAD_AES_256_GCM_SIV.encrypt K N P A h).toList) := by
  constructor <;> intro K <;> have := encryptWith K (first 12 N) P A h.2.2
  all_goals rwa [toList_first, List.take_of_length_le h.2.1] at this

theorem aeadDecrypt (N A C : Bytes) (T : Block) (h) :
    (∀ K, GcmSiv.decryptWith (GcmSiv.aes K.toList) 16 N C A T.toList = AEAD_AES_128_GCM_SIV.decrypt K N A (C ++ T) h) ∧
    (∀ K, GcmSiv.decryptWith (GcmSiv.aes K.toList) 32 N C A T.toList = AEAD_AES_256_GCM_SIV.decrypt K N A (C ++ T) h) := by
  constructor <;> intro K <;> have := decryptWith K (first 12 N) C A T (by simp at h; omega)
  all_goals rwa [toList_first, List.take_of_length_le h.2.1] at this

end Agree.Rfc8452
