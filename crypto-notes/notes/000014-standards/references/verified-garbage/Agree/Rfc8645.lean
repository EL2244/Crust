import Agree.Rfc5869
import Agree.Sp80038b
import Agree.Sp80038d
import Standards.Rfc8645.Lemmas

/-! RFC 8645, in the reading of Agree/Sp80038a.lean. The outside specification has no re-keying. It has HKDF and the
base modes, which make the keys and process each section under its key. Which key, counter block or constant goes
where is written in the statements, so that these theorems do not test it. A hypothesis `h` on a mode is the list of
conditions in the text, `m_max` among them, none of which the outside functions check. `keys`, `masterKeys` and
`counter` are the section keys and counter blocks of the library's lemmas. -/
namespace Agree.Rfc8645
open Standards Standards.Rfc8645 Agree.Sp80038a
open Standards.Sp80038a (Blocks)
open VG.Spec
variable {α : Type} {n k b r : Nat}

/-- Section `s + 1` of `X`, if a section has `N` terms. -/
def part (N s : Nat) (X : List α) : List α := (X.drop (N * s)).take N

/-! ## HKDF -/

section
variable {G : Hmac.HashFunction} {H : Hash} (same : Rfc2104.Same G H) {x : Bytes} {K : V k} (e : Same x K)
include same e

/-- Keys and outputs of whole bytes that RFC 5869 admits, as in the next two. The outside function also takes keys
shorter than a digest. -/
theorem expand (label : Bytes) (L : Nat) (h) :
    (Hkdf.expand G H.L x label (L / 8)).map bitsOfBytesMsb = some (HKDF_Expand H K label L h).toList := by
  obtain rfl : x = (bytesOfBitsMsb (n := k / 8) (K.cast (by omega))).toList :=
    bitsOfBytesMsb_inj (e.trans (bitsOfBytesMsb_bytesOfBitsMsb (n := k / 8) (K.cast (by omega))).symm)
  rw [Rfc5869.expand same _ _ _ (by bound) (by bound), HKDF_Expand, toList_first,
    List.take_of_length_le (by simp; omega)]; rfl

/-- 5.2.2 and 5.4. -/
theorem parallelH (label : Bytes) (t : Nat) :
    (∀ h, (Hkdf.expand G H.L x label (t * k / 8)).map bitsOfBytesMsb = some (ExtParallelH H label K t h).toList) ∧
    ∀ h, (Hkdf.expand G H.L x label (k / 8)).map bitsOfBytesMsb = some (withEntropy H K label h).toList :=
  ⟨expand same e _ _, expand same e _ _⟩

/-- Every `i ≥ 1` and two different labels. -/
theorem serialH (label1 label2 : Bytes) (i : Nat) (h) :
    let expand label x := Hkdf.expand G H.L x label (k / 8)
    ((Nat.repeat (·.bind (expand label2)) (i - 1) (some x)).bind (expand label1)).map bitsOfBytesMsb =
      some (ExtSerialH H label1 label2 K i h).toList := by
  have (j : Nat) : ∃ y, Nat.repeat (·.bind (Hkdf.expand G H.L · label2 (k / 8))) j (some x) = some y ∧
      Same y (Nat.repeat (HKDF_Expand H · label2 k h.2.2.2) j K) := by
    induction j with
    | zero => exact ⟨x, rfl, e⟩
    | succ j ih =>
      obtain ⟨y, e₁, e₂⟩ := ih
      rw [Nat.repeat, e₁]
      exact Option.map_eq_some_iff.1 (expand same e₂ _ _ h.2.2.2)
  obtain ⟨y, e₁, e₂⟩ := this (i - 1)
  simp only [e₁, ExtSerialH, Sp80038a.term, getElem_chain]
  exact expand same e₂ ..

end

/-! ## Counter blocks -/

private theorem int_inj {X Y : V n} (e : int X = int Y) : X = Y := by
  have (X : V n) : bitsMsb (.ofNat n (int X)) = X := bitsMsb_ofNat_natOfBitsMsb X
  rw [← this X, e, this]

private theorem int_eq (c : Nat) (X : V n) (h : c ≤ n) : int X = int (LSB c X) + 2 ^ c * int (MSB (n - c) X) := by
  have : X.toList = (MSB (n - c) X).toList ++ (LSB c X).toList := by
    simp only [MSB, LSB, toList_first, Vector.length_toList]
    rw [List.take_of_length_le (i := c) (by simp; omega), List.take_append_drop]
  rw [congrArg int this, int, natOfBitsMsb, List.reverse_append, natOfBitsLsb_append]; simp [int, natOfBitsMsb]

private theorem int_counter {c : Nat} (X : V n) (h : c ≤ n) {i : Nat} (fits : int (LSB c X) + i < 2 ^ c) :
    int (counter c X i) = int X + i := by
  have : MSB (n - c) (counter c X i) = MSB (n - c) X := by
    clear fits; induction i with
    | zero => rfl
    | succ i ih => exact (Sp80038d.MSB_inc _ _ h).trans ih
  rw [int_eq c _ h, int_eq c X h, this, int_LSB_counter, Nat.mod_eq_of_lt fits]; omega

/-- A counter that does not wrap might as well fill the block. -/
private theorem counter_eq {c : Nat} (X : V n) (h : c ≤ n) {i : Nat} (fits : int (LSB c X) + i < 2 ^ c) :
    counter c X i = counter n X i := by
  have := int_lt (counter c X i)
  rw [int_counter X h fits, Vector.length_toList] at this
  refine int_inj ((int_counter X h fits).trans (int_counter X (Nat.le_refl _) ?_).symm)
  rwa [show LSB n X = X by ext; simp]

private theorem counter_add {c : Nat} (X : V n) (h : c ≤ n) (i j : Nat) :
    counter c (counter c X i) j = counter c X (i + j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (Inc c ·) ih

private theorem next_whole {t : Bytes} {X : V 128} (e : Same t X) (i : Nat) :
    Same (Ctr.next t i) (counter 128 X i (Nat.le_refl _)) := by
  induction i with
  | zero => exact e
  | succ i ih => exact inc ih

/-- Every block of 128 bits, and every number of steps in which the counter of `c` bits does not wrap. The outside
function carries into the bits before the counter. -/
theorem next {c : Nat} {t : Bytes} {X : V 128} (e : Same t X) (h : c ≤ 128) (i : Nat)
    (fits : int (LSB c X) + i < 2 ^ c) : Same (Ctr.next t i) (counter c X i) := by
  rw [counter_eq X h fits]; exact next_whole e i

private theorem narrow {c : Nat} (X : V n) (h : 32 ≤ c ∧ c ≤ n) (one : int (LSB c X) = 1) (i : Nat)
    (hi : 1 + i < 2 ^ 32 - 1) : counter 32 (counter 32 X 1) i = counter c (counter c X 1) i := by
  have := int_eq 32 (LSB c X) h.1
  rw [show LSB 32 (LSB c X) = LSB 32 X by ext; simp; congr 1; omega] at this
  have := Nat.pow_le_pow_right (n := 2) (by omega) h.1
  rw [counter_add, counter_add, counter_eq _ _ (by omega), counter_eq _ h.2 (by omega)]

/-! ## Modes with counters, for `n = 128` -/

section
variable {ciph : Cbc.Cipher} {F : V 128 → V 128} (hc : SameFunction ciph F)
include hc

private theorem getElem_ctr {t : Bytes} {X : V 128} (e : Same t X) (x : Bytes) (i : Nat) (h h') :
    (bitsOfBytesMsb (Ctr.cryptFinal ciph t x))[i]'h =
      ((bitsOfBytesMsb x)[i]'h' ^^ (F (counter 128 X (i / 128)))[i % 128]) := by
  have l : 1 ≤ len(bitsOfBytesMsb x) := by omega
  have := Sp80038a.count_rest 128 l
  have lt : i / 128 < Sp80038a.count len(bitsOfBytesMsb x) 128 := by simp only [ceilDiv]; omega
  rw [List.getElem_of_eq (ctrFinal hc e (ofBits x l)).1, Vector.getElem_toList,
    Sp80038a.getElem_CTR_Encryption _ _ _ _ _ lt, List.getElem_of_eq (ofBits (b := 128) x l)]
  exact congrArg (fun X => _ ^^ (F X)[i % 128]) (Sp80038a.term_counters _ _ _ (i / 128 + 1) (by omega))

private theorem length_ctr (t x : Bytes) {X : V 128} (e : Same t X) :
    len(bitsOfBytesMsb (Ctr.cryptFinal ciph t x)) = len(bitsOfBytesMsb x) := by
  by_cases l : 1 ≤ len(bitsOfBytesMsb x)
  · exact (congrArg _ (ctrFinal hc e (ofBits x l)).1).trans
      (Vector.length_toList.trans (Vector.length_toList.symm.trans (congrArg _ (ofBits x l)).symm))
  · cases x with
    | nil => rfl
    | cons => simp at l

private theorem keystream (a R L : Nat) (h : a + R ≤ 2 ^ 128) (hL : 8 ∣ L) (h') :
    Same (Ctr.cryptFinal ciph (Ctr.next (Cmac.zeros 16) a) (Cmac.zeros (L / 8)))
      (MSB L (Vector.ofFn fun j : Fin R => F (binary (a + j) 128)).flatten h') := by
  rcases Nat.eq_zero_or_pos L with rfl | pos
  · rfl
  have le : L ≤ R * 128 := by simpa using h'
  have start := next_whole (Sp80038b.zeros 16) a
  have zero := Sp80038b.zeros (L / 8)
  have l := congrArg List.length zero
  refine List.ext_getElem (by rw [length_ctr hc _ _ start, l]; simp; omega) fun i _ hi => ?_
  simp only [Vector.length_toList] at hi l
  have none : int (zeros 128) = 0 ∧ int (LSB 128 (zeros 128)) = 0 := by decide +kernel
  rw [getElem_ctr hc start _ _ _ (by omega), List.getElem_of_eq zero, counter_add,
    show counter 128 (zeros 128) (a + i / 128) = binary (a + i / 128) 128 from int_inj (by
      rw [int_counter _ _ (by omega), int_binary, none.1, Nat.zero_add])]
  simp

/-- Every key and number of frames, if the result is whole bytes. It is the keystream from the counter block 0. -/
theorem parallelC {E : Cipher 128 k} {K : V k} (e : F = E K) (t : Nat) (h) (whole : 8 ∣ t * k) :
    Same (Ctr.cryptFinal ciph (Cmac.zeros 16) (Cmac.zeros (t * k / 8))) (ExtParallelC E K t h) := by
  have := keystream hc 0 (ceilDiv (t * k) 128) _ (by omega) whole (by simpa using le_ceilDiv_mul ..)
  simp only [Nat.zero_add, e] at this; exact this

end

/-- Every key of whole bytes and every `i ≥ 1`. `K^i` and `K*_{i+1}` are the keystreams under `K*_i` from the counter
blocks 0 and `J`. -/
theorem serialC {ciph : Bytes → Cbc.Cipher} {E : Cipher 128 k} (hc : ∀ ⦃x K⦄, Same x K → SameFunction (ciph x) (E K))
    {x : Bytes} {K : V k} (e : Same x K) (i : Nat) (h) :
    let stream a x := Ctr.cryptFinal (ciph x) (Ctr.next (Cmac.zeros 16) a) (Cmac.zeros (k / 8))
    Same (stream 0 (Nat.repeat (stream (J 128 k)) (i - 1) x)) (ExtSerialC E K i h) := by
  intro stream
  have whole : 8 ∣ k := ⟨_, e.length⟩
  have state (j : Nat) : Same (Nat.repeat (stream (J 128 k)) j x) (Nat.repeat (ExtSerialC.next E · h.2) j K) := by
    induction j with
    | zero => exact e
    | succ j ih => exact keystream (hc ih) _ (J 128 k) _ (by omega) whole (by simpa using le_ceilDiv_mul ..)
  have := keystream (hc (state (i - 1))) 0 (J 128 k) _ (by omega) whole (by simpa using le_ceilDiv_mul ..)
  simp only [Nat.zero_add] at this
  simp only [ExtSerialC, Sp80038a.term, getElem_chain]; exact this

private theorem getElem_part {E : Cipher 128 k} {keys : Nat → V k} {c N s : Nat} (hN : 128 ∣ N) (ICB : V 128) (X : Bits)
    (h) (i : Nat) (hi hi') : (part N s (stream E keys c N ICB X h).toList)[i]'hi =
      ((part N s X)[i]'hi' ^^ (E (keys s) (counter c ICB (N / 128 * s + i / 128)))[i % 128]) := by
  obtain ⟨m, rfl⟩ := hN
  simp only [part, List.length_take] at hi'
  have index : (128 * m * s + i) / 128 = m * s + i / 128 ∧ (128 * m * s + i) % 128 = i % 128 := by
    rw [Nat.mul_assoc]; omega
  have key : (m * s + i / 128) * 128 / (128 * m) = s := by
    rw [Nat.mul_comm _ 128, Nat.mul_div_mul_left _ _ (by omega), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega)]; rfl
  simp [part, stream, index, key]

section
variable [KeySize k] {E : Cipher 128 k} {c N : Nat} [NeZero N] {K : V k} {T : Nat} [NeZero T] {s : Nat}
  {ciph : Cbc.Cipher} {t x : Bytes}

omit [KeySize k] [NeZero N] in
private theorem stream {keys : Nat → V k} (hc : SameFunction ciph (E (keys s))) (hN : 128 ∣ N) {ICB : V 128}
    (ht : Same t ICB) {X : Bits} (e : bitsOfBytesMsb x = part N s X) (h)
    (fits : int (LSB c ICB) + ceilDiv len(X) 128 ≤ 2 ^ c) :
    bitsOfBytesMsb (Ctr.cryptFinal ciph (Ctr.next t (N / 128 * s)) x) =
      part N s (stream E keys c N ICB X h).toList := by
  have start := next_whole ht (N / 128 * s)
  refine List.ext_getElem (by rw [length_ctr hc _ _ start, e]; simp [part]) fun i _ hi => ?_
  have lt : i < (part N s X).length := by simpa [part] using hi
  rw [getElem_part hN _ _ _ _ _ lt, getElem_ctr hc start _ _ _ (e ▸ lt), counter_add, List.getElem_of_eq e,
    counter_eq ICB h]
  obtain ⟨m, rfl⟩ := hN
  simp only [part, List.length_take, List.length_drop, Nat.mul_assoc, ceilDiv] at lt fits
  rw [Nat.mul_div_cancel_left _ (by omega)]; omega

omit [NeZero N] in
/-- Every key. The next key is the beginning of the bytes from 0x80 to 0xff, enciphered block by block. -/
theorem acpkm (hc : SameFunction ciph (E K)) :
    Same (((Cbc.blocks ((List.range' 128 128).map (.ofNat 8))).map ciph).flatten.take (k / 8)) (ACPKM E K) := by
  have := KeySize.range (k := k)
  have e : bitsOfBytesMsb ((List.range' 128 128).map (.ofNat 8)) = D.toList := by decide +kernel
  rw [Same, bitsOfBytesMsb_take, ((blocks (n := 8) _ (by simp)).map hc).flatten]
  refine List.ext_getElem (by simp; omega) fun i _ hi => ?_
  simp only [Vector.length_toList] at hi
  simp only [ACPKM, Sp80038a.sequence, Sp80038a.term, List.getElem_take, Vector.getElem_toList, Vector.getElem_flatten,
    Vector.getElem_map, getElem_MSB, Vector.getElem_ofFn, Nat.add_sub_cancel, e]
  congr 2; ext; simp [Ds]

/-- Every section of whole bytes of every message. The outside function goes on from the counter block at which the
section begins. -/
theorem ctr (hc : SameFunction ciph (E (keys E K s))) {ICN : V (128 - c)} {P : Bits} (h)
    (ht : bitsOfBytesMsb t = ICN ++ zeros c) (e : bitsOfBytesMsb x = part N s P) :
    let y := bitsOfBytesMsb (Ctr.cryptFinal ciph (Ctr.next t (N / 128 * s)) x)
    y = part N s (CTR_ACPKM_Encrypt E c N K ICN P h).toList ∧ y = part N s (CTR_ACPKM_Decrypt E c N K ICN P h).toList := by
  refine and_self_iff.2 (CTR_ACPKM_Encrypt_eq E c N K ICN P h ▸
    stream hc h.1 (ht.trans (Vector.toList_append ..).symm) e _ ?_)
  have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.sub_le c 1)
  rw [(int_LSB_first c ICN (by omega)).1, Nat.zero_add]; exact ceilDiv_le (by bound)

/-- The same with a master key. -/
theorem ctrMaster (hc : SameFunction ciph (E (masterKeys E K T k s))) {ICN : V (128 - c)} {P : Bits} (h)
    (ht : bitsOfBytesMsb t = ICN ++ zeros c) (e : bitsOfBytesMsb x = part N s P) :
    let y := bitsOfBytesMsb (Ctr.cryptFinal ciph (Ctr.next t (N / 128 * s)) x)
    y = part N s (CTR_ACPKM_Master_Encrypt E c N K T ICN P h).toList ∧
    y = part N s (CTR_ACPKM_Master_Decrypt E c N K T ICN P h).toList := by
  refine and_self_iff.2 (CTR_ACPKM_Master_Encrypt_eq E c N K T ICN P h ▸
    stream hc h.1 (ht.trans (Vector.toList_append ..).symm) e _ ?_)
  rw [(int_LSB_first c ICN (by omega)).1, Nat.zero_add]; exact ceilDiv_le (by bound)

/-- Every section of whole bytes of the key material. -/
theorem master (hc : SameFunction ciph (E (keys E K s))) {d l : Nat} (h)
    (e : bitsOfBytesMsb x = part T s (zeros (d * l)).toList) :
    bitsOfBytesMsb (Ctr.cryptFinal ciph (Ctr.next (.replicate 8 0xff ++ .replicate 8 0) (T / 128 * s)) x) =
      part T s (ACPKM_Master E T K d l h).toList :=
  (ctr (c := 64) hc (by bound) (show _ = (ones 64).toList ++ (zeros 64).toList by decide +kernel) e).1

/-- The key material consists of the keys `masterKeys`. -/
theorem master_keys {d l : Nat} (h) (hs : s < l) :
    part d s (ACPKM_Master E T K d l h).toList = (masterKeys E K T d s).toList := by
  have := Nat.mul_le_mul_left d hs
  rw [Nat.mul_succ] at this
  exact List.ext_getElem (by simp [part]; omega) fun i _ _ => by simp [part, masterKeys, getElem_ACPKM_Master]

open Fips197 in
/-- An instance, on strings of bytes: CTR-ACPKM with AES, for every key of 16, 24 or 32 bytes and every message. -/
theorem aesCtr {Nk Nr : Nat} [Combination Nk Nr] [KeySize (8 * (4 * Nk))] (key : Vector Byte (4 * Nk)) (p : Bytes)
    {ICN : V (128 - c)} (ht : bitsOfBytesMsb t = ICN ++ zeros c) (h) :
    let next κ := ((Cbc.blocks ((List.range' 128 128).map (.ofNat 8))).map (Cbc.aes κ)).flatten.take (4 * Nk)
    let AES : Cipher 128 (8 * (4 * Nk)) := fun K => onBits (n := 16) (CIPHER · Nr (KEYEXPANSION Nk (bytesOfBitsMsb K)))
    bitsOfBytesMsb (Ctr.cryptFinal (Cbc.aes (Nat.repeat next s key.toList)) (Ctr.next t (N / 128 * s)) (part (N / 8) s p)) =
      part N s (CTR_ACPKM_Encrypt AES c N (first _ (bitsOfBytesMsb key)) ICN (bitsOfBytesMsb p) h).toList := by
  intro next AES
  have cipher {κ K} (e : Same κ K) : SameFunction (Cbc.aes κ) (AES K) := by
    rw [bitsOfBytesMsb_inj (e.trans (bitsOfBytesMsb_bytesOfBitsMsb K).symm)]; exact (Sp80038a.aes _).1
  refine (ctr (cipher ?_) h ht ?_).1
  · induction s with
    | zero => exact whole key
    | succ s ih => have := acpkm (cipher ih); rwa [Nat.mul_div_cancel_left _ (by omega)] at this
  · have := h.1
    rw [part, part, bitsOfBytesMsb_take, bitsOfBytesMsb_drop, ← Nat.mul_assoc, show 8 * (N / 8) = N by omega]

end

/-! ## GCM, for `n = 128` -/

/-- Every pair of blocks. -/
theorem mul (x y : Gcm.Block) : bitsMsb (Gcm.mul x y) = bitsMsb x * bitsMsb y := mul_eq .. ▸ Sp80038d.mul x y

/-- Every string of whole blocks, the empty one among them. -/
theorem ghash (H : Gcm.Block) (x : Bytes) (h) :
    bitsMsb (Gcm.ghash H (Gcm.blocks x)) = GHASH (bitsOfBytesMsb x) (bitsMsb H) h ∧
    bitsMsb (Gcm.ghash H (Gcm.blocks x)) = GCM_ACPKM_Master.GHASH (bitsOfBytesMsb x) (bitsMsb H) h := by
  refine and_self_iff.2 ?_
  cases x with
  | nil => exact show bitsMsb 0 = zeros 128 by decide +kernel
  | cons => exact (Sp80038d.ghash _ _ rfl ⟨by simp, h⟩).trans (GHASH_eq ..).symm

section
variable [KeySize k] {E : Cipher 128 k} {c t N : Nat} [NeZero N] {K : V k} {T : Nat} [NeZero T] {s : Nat}
  {ICN : V (128 - c)} {ciph : Gcm.Block → Gcm.Block} {iv p a : Bytes} (hiv : bitsOfBytesMsb iv = ICN ++ zeros (c - 32))

omit [KeySize k] [NeZero N] in
private theorem stream32 {keys : Nat → V k} (hc : ∀ x, bitsMsb (ciph x) = E (keys s) (bitsMsb x)) (hN : 128 ∣ N)
    (icb : Gcm.Block) {X : Bits} (e : bitsOfBytesMsb p = part N s X) :
    bitsOfBytesMsb (Gcm.gctr ciph (Nat.repeat Gcm.inc32 (N / 128 * s) icb) p) =
      part N s (Standards.Rfc8645.stream E keys 32 N (bitsMsb icb) X (by omega)).toList := by
  have start (j : Nat) : bitsMsb (Nat.repeat Gcm.inc32 j icb) = counter 32 (bitsMsb icb) j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.repeat, Sp80038d.inc32, ih]; rfl
  rw [Sp80038d.gctr hc, start, e]
  refine List.ext_getElem (by simp [part]) fun i hi _ => ?_
  rw [getElem_part hN _ _ _ _ _ (by simpa using hi), ← counter_add, Vector.getElem_toList, Sp80038d.getElem_GCTR]; rfl

/-- For `c = 32`, every first counter block and every section of whole bytes, also if the counter wraps. -/
theorem gctr (icb : Gcm.Block) {X : Bits} (e : bitsOfBytesMsb p = part N s X) :
    let y := bitsOfBytesMsb (Gcm.gctr ciph (Nat.repeat Gcm.inc32 (N / 128 * s) icb) p)
    (∀ h, (∀ x, bitsMsb (ciph x) = E (keys E K s) (bitsMsb x)) →
      y = part N s (GCM_ACPKM.GCTR E 32 N K (bitsMsb icb) X h).toList) ∧
    ∀ h, (∀ x, bitsMsb (ciph x) = E (masterKeys E K T k s) (bitsMsb x)) →
      y = part N s (GCM_ACPKM_Master.GCTR E 32 N K T (bitsMsb icb) X h).toList :=
  ⟨fun h hc => GCM_ACPKM.GCTR_eq E 32 N K _ X h ▸ stream32 hc h.1 icb e,
    fun h hc => GCM_ACPKM_Master.GCTR_eq E 32 N K T _ X h ▸ stream32 hc h.1 icb e⟩

omit [KeySize k] in
include hiv in
/-- The outside IV is `ICN`, filled with zeros to 96 bits, as in the four theorems that follow. -/
theorem j0 (H : Gcm.Block) (h : 32 ≤ c ∧ c ≤ 128) :
    bitsMsb (Gcm.j0 H iv) = (ICN ++ zeros (c - 1) ++ ones 1).cast (by omega) := by
  have := congrArg List.length hiv
  have : iv.length = 12 := by simp at this; omega
  apply Vector.toList_inj.1
  rw [Gcm.j0, if_yes this, Sp80038d.ofBytes _ (by simp [*]), bitsOfBytesMsb_append, hiv,
    show bitsOfBytesMsb [0, 0, 0, 1] = .replicate 31 0 ++ [1] by decide +kernel]
  simp only [Vector.toList_cast, Vector.toList_append, Vector.toList_replicate, List.append_assoc]
  rw [← List.append_assoc (List.replicate ..), List.replicate_append_replicate (a := (0 : Bool)),
    show c - 32 + 31 = c - 1 by omega]; rfl

section
omit [KeySize k] [NeZero N]
variable (hc : ∀ x, bitsMsb (ciph x) = E K (bitsMsb x)) (h : 32 ≤ c ∧ c ≤ 128)
include hiv hc h

private theorem tag {y : Bytes} {C : Bits} (e : bitsOfBytesMsb y = C) (h') :
    bitsOfBytesMsb ((Gcm.fullTag ciph (ciph 0) iv a y).take t) =
      (tag E K (8 * t) ((ICN ++ zeros (c - 1) ++ ones 1).cast (by omega)) (bitsOfBytesMsb a) C h').toList := by
  subst e
  have l := congrArg List.length hiv
  have : Sp80038d.TagLength (8 * 16) := ⟨by decide⟩
  have full := Sp80038d.fullTag hc 16 iv y a ⟨by simp at l ⊢; omega, h'.2⟩
  have zero : bitsMsb (ciph 0) = E K (zeros 128) := (hc 0).trans (congrArg _ (by decide +kernel))
  rw [show (Gcm.fullTag ..).take t = (List.take 16 _).take t by rw [List.take_take, Nat.min_eq_left (by omega)],
    bitsOfBytesMsb_take, full, ← j0 hiv (ciph 0) h]
  refine List.ext_getElem (by simp; omega) fun i _ hi => ?_
  simp only [Vector.length_toList] at hi
  simp only [Standards.Rfc8645.tag, Sp80038d.tag, List.getElem_take, getElem_MSB, Vector.getElem_toList,
    Sp80038d.getElem_GCTR, getElem_xor, show i / 128 = 0 by omega, show i % 128 = i by omega, ← GHASH_eq, ← zero,
    ← Sp80038d.j0]
  exact Bool.xor_comm ..

variable {keys : Nat → V k} (first : keys 0 = K) (l : 8 * p.length ≤ N ∧ 8 * p.length ≤ 2 ^ 39 - 256)
  {C : V len(bitsOfBytesMsb p)} (hC : C = Standards.Rfc8645.stream E keys c N
    (Inc c ((ICN ++ zeros (c - 1) ++ ones 1).cast (by omega))) (bitsOfBytesMsb p) h.2)
include first l hC

private theorem short : bitsOfBytesMsb (Gcm.gctr ciph (Gcm.inc32 (Gcm.j0 (ciph 0) iv)) p) = C.toList := by
  have one := (int_LSB_first c ICN (by omega)).2
  rw [hC, stream_short _ _ _ _ _ _ _ (by simpa using l.1), first, Sp80038d.gctr hc, Sp80038d.inc32, j0 hiv _ h,
    ← stream_eq_GCTR N]
  refine congrArg _ (Vector.ext fun i hi => ?_)
  simp only [Standards.Rfc8645.stream, Vector.getElem_ofFn]
  exact congrArg (fun X => _ ^^ (E _ X)[i % 128]) (narrow _ h one _ (by simp at hi; omega))

private theorem encrypt (h') : let (y, τ) := Gcm.encrypt ciph t iv p a
    Same (y ++ τ) (C ++ Standards.Rfc8645.tag E K (8 * t) ((ICN ++ zeros (c - 1) ++ ones 1).cast (by omega))
      (bitsOfBytesMsb a) C h') := by
  have C := short hiv hc h first l hC
  simp only [Gcm.encrypt_eq, Gcm.encryptWith, Same]
  rw [bitsOfBytesMsb_append, tag hiv hc h C, C, Vector.toList_append]

private theorem decrypt (τ : Bytes) (h') : (Gcm.decryptWith ciph (ciph 0) t iv p a τ).map bitsOfBytesMsb =
    (if bitsOfBytesMsb τ = (Standards.Rfc8645.tag E K (8 * t) ((ICN ++ zeros (c - 1) ++ ones 1).cast (by omega))
      (bitsOfBytesMsb a) (bitsOfBytesMsb p) h').toList then some C else none).map (·.toList) := by
  rw [← tag hiv hc h rfl, Gcm.decryptWith]
  split
  next e => rw [if_yes (congrArg _ e.symm), Option.map_some, Option.map_some, short hiv hc h first l hC]
  next e => rw [if_no fun e' => e (bitsOfBytesMsb_inj e').symm]; rfl

end

include hiv

/-- Every message of one section and of a length that SP 800-38D permits, every tag length `t` in bytes, and in
decryption every string as the tag. -/
theorem gcm (hc : ∀ x, bitsMsb (ciph x) = E K (bitsMsb x)) (l : 8 * p.length ≤ N ∧ 8 * p.length ≤ 2 ^ 39 - 256) (h) :
    (let (y, τ) := Gcm.encrypt ciph t iv p a
     Same (y ++ τ) (GCM_ACPKM_Encrypt E c (8 * t) N K ICN (bitsOfBytesMsb p) (bitsOfBytesMsb a) h)) ∧
    ∀ τ, (Gcm.decryptWith ciph (ciph 0) t iv p a τ).map bitsOfBytesMsb = (GCM_ACPKM_Decrypt E c (8 * t) N K ICN
      (bitsOfBytesMsb a) (bitsOfBytesMsb p) (bitsOfBytesMsb τ) h).map (·.toList) :=
  have C := GCM_ACPKM.GCTR_eq E c N K _ _ (by bound)
  ⟨encrypt hiv hc (by omega) rfl l C (by bound), fun τ => decrypt hiv hc (by omega) rfl l C τ (by bound)⟩

/-- The same with a master key. -/
theorem gcmMaster (hc : ∀ x, bitsMsb (ciph x) = E (masterKeys E K T k 0) (bitsMsb x))
    (l : 8 * p.length ≤ N ∧ 8 * p.length ≤ 2 ^ 39 - 256) (h) :
    (let (y, τ) := Gcm.encrypt ciph t iv p a
     Same (y ++ τ) (GCM_ACPKM_Master_Encrypt E c (8 * t) N K T ICN (bitsOfBytesMsb p) (bitsOfBytesMsb a) h)) ∧
    ∀ τ, (Gcm.decryptWith ciph (ciph 0) t iv p a τ).map bitsOfBytesMsb = (GCM_ACPKM_Master_Decrypt E c (8 * t) N K T ICN
      (bitsOfBytesMsb a) (bitsOfBytesMsb p) (bitsOfBytesMsb τ) h).map (·.toList) :=
  have C := GCM_ACPKM_Master.GCTR_eq E c N K T _ _ ⟨h.1, h.2.2.1, h.2.1, material_le (by bound)⟩
  have one := (ACPKM_Master_one E K T ⟨h.2.1, le_material 128 k⟩).symm
  ⟨encrypt hiv (one ▸ hc) (by omega) one l C (by bound),
    fun τ => decrypt hiv (one ▸ hc) (by omega) one l C τ (by bound)⟩

variable {ciph' : Cbc.Cipher} {x : Bytes} {P : Bits} (e : bitsOfBytesMsb x = part N s P)
include e

omit [KeySize k] [NeZero N] in
private theorem long {keys : Nat → V k} (hc : ∀ x, bitsMsb (ciph x) = E K (bitsMsb x))
    (hc' : SameFunction ciph' (E (keys s))) (h : 32 ≤ c ∧ c ≤ 128) (l : 128 ∣ N ∧ len(P) ≤ 128 * (2 ^ c - 2))
    {C : V len(P)} (hC : C = Standards.Rfc8645.stream E keys c N
      (Inc c ((ICN ++ zeros (c - 1) ++ ones 1).cast (by omega))) P h.2) (h') :
    let Y := (C ++ Standards.Rfc8645.tag E K (8 * t) ((ICN ++ zeros (c - 1) ++ ones 1).cast (by omega))
      (bitsOfBytesMsb a) C h').toList
    bitsOfBytesMsb (Ctr.cryptFinal ciph' (Ctr.next (Ctr.inc (Gcm.toBytes (Gcm.j0 (ciph 0) iv))) (N / 128 * s)) x) =
      part N s (Y.take len(P)) ∧
    ∀ y, bitsOfBytesMsb y = Y.take len(P) →
      bitsOfBytesMsb ((Gcm.fullTag ciph (ciph 0) iv a y).take t) = Y.drop len(P) := by
  have one := (int_LSB_first c ICN (by omega)).2
  have := Nat.pow_le_pow_right (n := 2) (by omega) h.1
  have start := (Sp80038d.toBytes _).trans (congrArg _ (j0 hiv (ciph 0) h))
  have two := int_LSB_counter c ((ICN ++ zeros (c - 1) ++ ones 1).cast (by omega)) h.2 1
  rw [one, Nat.mod_eq_of_lt (by omega)] at two
  simp only [Vector.toList_append, List.take_left' Vector.length_toList, List.drop_left' Vector.length_toList]
  refine ⟨hC ▸ stream hc' l.1 (next start h.2 1 (by omega)) e _ ?_, fun y e => tag hiv hc h e _⟩
  rw [two, ceilDiv]; omega

/-- Every message. A section of whole bytes is encrypted under its key as in the outside CTR, whose counter can pass
32 bits, and a ciphertext of whole bytes has the outside tag under the first key. `GCM_ACPKM_Decrypt_eq_some` and
`GCM_ACPKM_Decrypt_eq_none` reduce decryption to encryption. -/
theorem gcmSections (hc : ∀ x, bitsMsb (ciph x) = E K (bitsMsb x)) (hc' : SameFunction ciph' (E (keys E K s))) (h) :
    let Y := (GCM_ACPKM_Encrypt E c (8 * t) N K ICN P (bitsOfBytesMsb a) h).toList
    bitsOfBytesMsb (Ctr.cryptFinal ciph' (Ctr.next (Ctr.inc (Gcm.toBytes (Gcm.j0 (ciph 0) iv))) (N / 128 * s)) x) =
      part N s (Y.take len(P)) ∧
    ∀ y, bitsOfBytesMsb y = Y.take len(P) →
      bitsOfBytesMsb ((Gcm.fullTag ciph (ciph 0) iv a y).take t) = Y.drop len(P) :=
  have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.sub_le c 1)
  long hiv e hc hc' (by omega) (by bound) (GCM_ACPKM.GCTR_eq E c N K _ _ (by bound)) (by bound)

/-- The same with a master key. -/
theorem gcmMasterSections (hc : ∀ x, bitsMsb (ciph x) = E (masterKeys E K T k 0) (bitsMsb x))
    (hc' : SameFunction ciph' (E (masterKeys E K T k s))) (h) :
    let Y := (GCM_ACPKM_Master_Encrypt E c (8 * t) N K T ICN P (bitsOfBytesMsb a) h).toList
    bitsOfBytesMsb (Ctr.cryptFinal ciph' (Ctr.next (Ctr.inc (Gcm.toBytes (Gcm.j0 (ciph 0) iv))) (N / 128 * s)) x) =
      part N s (Y.take len(P)) ∧
    ∀ y, bitsOfBytesMsb y = Y.take len(P) →
      bitsOfBytesMsb ((Gcm.fullTag ciph (ciph 0) iv a y).take t) = Y.drop len(P) :=
  long hiv e (ACPKM_Master_one E K T ⟨h.2.1, le_material 128 k⟩ ▸ hc) hc' (by omega) (by bound)
    (GCM_ACPKM_Master.GCTR_eq E c N K T _ _ ⟨h.1, h.2.2.1, h.2.1, material_le (by bound)⟩) (by bound)

end

/-! ## CBC, CFB and OMAC

The text has no empty message here, which the outside functions take. CBC and CFB are compared for all block sizes
of the text. -/

/-- The terms of a sequence of blocks. -/
abbrev strings (X : Vector (V n) b) : List Bits := X.toList.map (·.toList)

/-- A recursion that gives `out i x` for the term `x` in the state `i`, and goes on in the state `next i x`. -/
private theorem run {f : Bytes → List Bytes → List Bytes} (out next : Bytes → Bytes → Bytes) (nil : ∀ i, f i [] = [])
    (cons : ∀ i x xs, f i (x :: xs) = out i x :: f (next i x) xs) {X Y : Vector (V n) b} {I : Vector (V n) (1 + b)}
    (m j : Nat) (hj : j ≤ b) (step : ∀ t (h : t < b) i x, j ≤ t ∧ t < j + m → Same i I[t] → Same x X[t] →
      Same (out i x) Y[t] ∧ Same (next i x) I[t + 1]) {i : Bytes} (hi : Same i I[j]) {xs : List Bytes}
    (e : xs.map bitsOfBytesMsb = ((strings X).drop j).take m) :
    (f i xs).map bitsOfBytesMsb = ((strings Y).drop j).take m := by
  induction m generalizing j i xs with
  | zero => cases List.map_eq_nil_iff.1 e; simp [nil]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl | lt
    · rw [List.drop_of_length_le (by simp)] at e ⊢
      cases List.map_eq_nil_iff.1 e; simp [nil]
    · rw [List.drop_eq_getElem_cons (by simpa), List.take_succ_cons] at e ⊢
      obtain ⟨x, xs, rfl, ex, e⟩ := List.map_eq_cons_iff.1 e
      have := step j lt i x (by omega) hi (by simpa using ex)
      rw [cons, List.map_cons, ih (j + 1) lt (fun t h i x ht => step t h i x (by omega)) this.2 e, this.1]
      simp

private theorem index {N s t : Nat} [NeZero n] (hN : n ∣ N) (h : N / n * s ≤ t ∧ t < N / n * s + N / n) :
    t * n / N = s := by
  obtain ⟨m, rfl⟩ := hN
  have := Nat.pos_of_neZero n
  rw [Nat.mul_div_cancel_left _ this] at h
  rw [Nat.mul_comm t, Nat.mul_div_mul_left _ _ this]
  exact Nat.div_eq_of_lt_le (Nat.mul_comm .. ▸ h.1) (by rw [Nat.succ_mul, Nat.mul_comm]; exact h.2)

section
variable [KeySize k] [BlockSize n] {E : Cipher n k} {N : Nat} [NeZero N] {K : V k} {T : Nat} [NeZero T] {s : Nat}
  {ciph : Cbc.Cipher} {IV : V n} {iv : Bytes} {xs : List Bytes}

/-- Every section of every message. The outside function goes on from the block before the section, here and in the
next three. -/
theorem cbcEncrypt (hc : SameFunction ciph (E (masterKeys E K T k s))) {P : Vector (V n) b} (h) (hs : N / n * s ≤ b)
    (e : xs.map bitsOfBytesMsb = part (N / n) s (strings P)) :
    let C := CBC_ACPKM_Master_Encrypt E N K T IV P h
    Same iv (#v[IV] ++ C)[N / n * s] → (Cbc.encrypt ciph iv xs).map bitsOfBytesMsb = part (N / n) s (strings C) :=
  fun hiv => run (fun i x => ciph (Cbc.xor x i)) (fun i x => ciph (Cbc.xor x i)) (fun _ => rfl) (fun _ _ _ => rfl) _ _ hs
    (fun t ht i x hst ei ex => by
      have := CBC_ACPKM_Master_Encrypt_spec E N K T IV P h t ht
      rw [index h.1 hst] at this
      have : Same _ _ := this ▸ hc (xor ex ei)
      exact ⟨this, by simpa [Vector.getElem_append] using this⟩) hiv e

/-- `ciph` stands for the inverse cipher. -/
theorem cbcDecrypt {D : Cipher n k} (hc : SameFunction ciph (D (masterKeys E K T k s))) {C : Vector (V n) b} (h)
    (hs : N / n * s ≤ b) (e : xs.map bitsOfBytesMsb = part (N / n) s (strings C))
    (hiv : Same iv (#v[IV] ++ C)[N / n * s]) : (Cbc.decrypt ciph iv xs).map bitsOfBytesMsb =
      part (N / n) s (strings (CBC_ACPKM_Master_Decrypt E D N K T IV C h)) :=
  run (fun i x => Cbc.xor (ciph x) i) (fun _ x => x) (fun _ => rfl) (fun _ _ _ => rfl) _ _ hs
    (fun t ht i x hst ei ex => by
      refine ⟨?_, by simpa [Vector.getElem_append] using ex⟩
      simp only [CBC_ACPKM_Master_Decrypt, Sp80038a.sequence, Sp80038a.term, Vector.getElem_ofFn, segments_ACPKM_Master,
        section_eq h.1, Nat.add_sub_cancel, index h.1 hst]
      exact xor (hc (by simpa [Vector.getElem_append] using ex)) ei) hiv e

/-- The blocks before the last one, as in the next. -/
theorem cfbEncrypt (hc : SameFunction ciph (E (masterKeys E K T k s))) {P : Blocks n b r} (h) (hs : N / n * s ≤ b - 1)
    (e : xs.map bitsOfBytesMsb = part (N / n) s (strings P.complete)) :
    let C := (CFB_ACPKM_Master_Encrypt E N K T IV P h).complete
    Same iv (#v[IV] ++ C)[N / n * s] → (Cfb.encrypt ciph iv xs).map bitsOfBytesMsb = part (N / n) s (strings C) :=
  fun hiv => run (fun i x => Cbc.xor x (ciph i)) (fun i x => Cbc.xor x (ciph i)) (fun _ => rfl) (fun _ _ _ => rfl) _ _ hs
    (fun t ht i x hst ei ex => by
      have := (CFB_ACPKM_Master_Encrypt_spec E N K T IV P h).1 t ht
      rw [index h.1 hst, Sp80038a.xor_comm] at this
      have : Same _ _ := this ▸ xor ex (hc ei)
      exact ⟨this, by simpa [Vector.getElem_append] using this⟩) hiv e

theorem cfbDecrypt (hc : SameFunction ciph (E (masterKeys E K T k s))) {C : Blocks n b r} (h) (hs : N / n * s ≤ b - 1)
    (e : xs.map bitsOfBytesMsb = part (N / n) s (strings C.complete)) (hiv : Same iv (#v[IV] ++ C.complete)[N / n * s]) :
    (Cfb.decrypt ciph iv xs).map bitsOfBytesMsb =
      part (N / n) s (strings (CFB_ACPKM_Master_Decrypt E N K T IV C h).complete) :=
  run (fun i x => Cbc.xor x (ciph i)) (fun _ x => x) (fun _ => rfl) (fun _ _ _ => rfl) _ _ hs
    (fun t ht i x hst ei ex => by
      refine ⟨?_, by simpa [Vector.getElem_append] using ex⟩
      simp only [CFB_ACPKM_Master_Decrypt, Sp80038a.sequence, Sp80038a.term, Vector.getElem_ofFn, segments_ACPKM_Master,
        section_eq h.1, Nat.add_sub_cancel, index h.1 hst]
      exact Sp80038a.xor_comm .. ▸ xor (by simpa [Vector.getElem_append] using ex) (hc ei)) hiv e

private theorem final {w : Nat} (hw : n = 8 * w) {F : V n → V n} (hc : SameFunction ciph F) {x : Bytes} {X : V r}
    (e : Same x X) (h : r ≤ n) {I : V n} (hiv : Same iv I) :
    Same (Cfb.encryptFinal ciph w iv x) (MSB r (F I) ^^^ X) ∧ Same (Cfb.decryptFinal ciph w iv x) (MSB r (F I) ^^^ X) := by
  have := xor_MSB e (hc hiv) (by simpa)
  rw [Sp80038a.xor_comm] at this
  have l := e.length
  have := BlockSize.range (n := n)
  rcases Nat.eq_or_lt_of_le (show x.length ≤ w by omega) with l | l
  · subst l
    simpa [Cfb.encryptFinal, Cfb.decryptFinal, Cfb.segments, Cfb.tail, Nat.div_self (show 0 < x.length by omega),
      Cfb.encrypt, Cfb.decrypt, Cbc.xor]
  · simpa [Cfb.encryptFinal, Cfb.decryptFinal, Cfb.segments, Cfb.tail, Nat.div_eq_of_lt l, Cfb.encrypt,
      Cfb.decrypt, Cbc.next]

/-- The last block, complete or not, if it is whole bytes. -/
theorem cfbLast {w : Nat} (hw : n = 8 * w) (hc : SameFunction ciph (E (masterKeys E K T k ((b - 1) * n / N))))
    {X : Blocks n b r} (h) {x : Bytes} (e : Same x X.last) :
    (let C := CFB_ACPKM_Master_Encrypt E N K T IV X h
     Same iv (#v[IV] ++ C.complete)[b - 1] → Same (Cfb.encryptFinal ciph w iv x) C.last) ∧
    (Same iv (#v[IV] ++ X.complete)[b - 1] →
      Same (Cfb.decryptFinal ciph w iv x) (CFB_ACPKM_Master_Decrypt E N K T IV X h).last) := by
  have := X.sizes
  refine ⟨fun hiv => (CFB_ACPKM_Master_Encrypt_spec E N K T IV X h).2 ▸ (final hw hc e this.2.2 hiv).1, fun hiv => ?_⟩
  have : ceilDiv ((b - 1) * n + r) N - 1 = (b - 1) * n / N := by
    rw [last_section h.1 this, show b = b - 1 + 1 by omega, section_eq h.1]; rfl
  simp only [CFB_ACPKM_Master_Decrypt, Sp80038a.term, segments_ACPKM_Master, this]
  exact (final hw hc e (by omega) hiv).2

end

section
variable {w : Nat} [OMAC.BlockSize (8 * w)] [Sp80038b.BlockSize (8 * w)]

/-- Blocks of 8 and of 16 bytes, as in the next one. The outside function has no constant for 32 bytes. -/
theorem subkey {x : Bytes} {X : V (8 * w)} (e : Same x X) (h) :
    Same (if r = 8 * w then x else Cmac.dbl w x) (Generate_Subkey X r h) := by
  have : R (8 * w) = Sp80038b.R (8 * w) := by
    generalize 8 * w = n at *; rcases Sp80038b.BlockSize.eq n with rfl | rfl <;> rfl
  rw [Generate_Subkey, this]
  split
  · exact e
  · exact Sp80038b.dbl e _

variable [KeySize k] {E : Cipher (8 * w) k} {N : Nat} [NeZero N] {K : V k} {T : Nat} [NeZero T]

/-- Every message of whole bytes. The outside chain goes through the sections, each under its key, and the last
block is masked by the outside function, with the subkey of the last section and its double. -/
theorem omac {ciph : Nat → Cmac.Cipher} {M : Blocks (8 * w) b r} (h) {xs : List Bytes} {x k₁ : Bytes} :
    let key := masterKeys E K T (k + 8 * w)
    let l := (b - 1) * (8 * w) / N
    (∀ s, SameFunction (ciph s) (E (MSB k (key s)))) → Same k₁ (LSB (8 * w) (key l)) →
    SameSequence xs M.complete → Same x M.last →
    let c := (List.range (l + 1)).foldl (fun c s => Cmac.chain (ciph s) c (part (N / (8 * w)) s xs)) (Cmac.zeros w)
    Same (Cmac.chain (ciph l) c [Cmac.lastBlock w k₁ (Cmac.dbl w k₁) x]) (OMAC_ACPKM_Master E K N T M h) := by
  intro key l hc e₁ e ex
  have := M.sizes
  let step (C : V (8 * w)) (j : Fin (b - 1)) := E (MSB k (key (j * (8 * w) / N))) (C ^^^ M.complete[j])
  have inner (s : Nat) (js : List (Fin (b - 1))) (hs : ∀ j ∈ js, j * (8 * w) / N = s) (c C) (ec : Same c C) :
      Same (Cmac.chain (ciph s) c (js.map fun j => xs[j]'(Nat.lt_of_lt_of_eq j.isLt e.length.symm))) (js.foldl step C) := by
    induction js generalizing c C with
    | nil => exact ec
    | cons j js ih =>
      refine ih (fun j h => hs j (.tail _ h)) _ _ ?_
      simp only [step, hs j (.head _)]
      exact hc s (Sp80038b.xor ec (e.get ..))
  have outer (L : Nat) : Same ((List.range L).foldl (fun c s => Cmac.chain (ciph s) c (part (N / (8 * w)) s xs))
      (Cmac.zeros w)) (((List.finRange (b - 1)).take (N / (8 * w) * L)).foldl step (zeros _)) := by
    induction L with
    | zero => exact Sp80038b.zeros w
    | succ L ih =>
      have := e.length
      rw [List.range_succ, List.foldl_append, Nat.mul_succ, List.take_add, List.foldl_append]
      refine (congrArg (fun xs => bitsOfBytesMsb (Cmac.chain _ _ xs)) ?_).trans (inner L _ (fun j hj => index h.1 ?_) _ _ ih)
      · exact List.ext_getElem (by simp [part, this]) fun i _ _ => by simp [part]
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
        simp at hi ⊢; omega
  have all : b - 1 ≤ N / (8 * w) * (l + 1) := by
    obtain ⟨m, rfl⟩ := h.1
    have pos := Nat.pos_of_neZero (8 * w)
    have := Nat.pos_of_mul_pos_left (Nat.pos_of_neZero (8 * w * m))
    simp only [l]
    rw [Nat.mul_div_cancel_left _ pos, Nat.mul_comm (b - 1), Nat.mul_div_mul_left _ _ pos]
    exact Nat.le_of_lt (Nat.lt_mul_div_succ _ this)
  have chain := outer (l + 1)
  rw [List.take_of_length_le (by simpa using all)] at chain
  have sub := subkey (r := r) e₁ (by omega)
  have := ex.length
  rw [OMAC_ACPKM_Master_eq]
  refine hc l (Sp80038b.xor chain ?_)
  rw [Cmac.lastBlock]
  split
  · rw [if_yes (by omega)] at sub; rw [dif_yes (by omega)]; exact Sp80038b.xor sub ex
  · rw [if_no (by omega)] at sub; rw [dif_no (by omega)]
    refine Sp80038b.xor sub ((Sp80038b.padding ex (by omega)).trans ?_)
    simp only [Vector.toList_cast, Vector.toList_append, Vector.toList_replicate, Nat.sub_right_comm]; rfl

end

end Agree.Rfc8645
