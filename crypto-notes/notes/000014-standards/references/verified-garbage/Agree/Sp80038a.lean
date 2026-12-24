import Agree.Fips197
import Standards.Sp80038a.Lemmas
import VerifiedGarbage.Spec.Cfb.Final
import VerifiedGarbage.Spec.Cfb8
import VerifiedGarbage.Spec.Ctr.Final
import VerifiedGarbage.Spec.Ofb.Final
import VerifiedGarbage.Spec.TripleDes

/-! SP 800-38A. An outside string `x` of bytes is the string `bitsOfBytesMsb x`, so that blocks and messages are whole
bytes. The outside functions also take the empty message, which the text does not, and return it. -/
namespace Agree.Sp80038a
open Standards Standards.Sp80038a
open VG.Spec
variable {b k n s u : Nat}

/-- `x` and `X` are the same string. -/
abbrev Same (x : Bytes) (X : Vector Bool n) : Prop := bitsOfBytesMsb x = X.toList

/-- `xs` and `X` are the same sequence of strings. -/
abbrev SameSequence (xs : List Bytes) (X : Vector (Vector Bool s) n) : Prop :=
  xs.map bitsOfBytesMsb = X.toList.map (·.toList)

/-- `f` and `F` are the same function on blocks. What `f` does on strings of other lengths plays no part. -/
abbrev SameFunction (f : Bytes → Bytes) (F : Block b → Block b) : Prop := ∀ ⦃x X⦄, Same x X → Same (f x) (F X)

/-- `X_1, …, X_(n-1), X*_n` as one sequence, if `X*_n` is a whole block. -/
abbrev terms (X : Blocks b n b) : Vector (Block b) (n - 1 + 1) := X.complete.push X.last

/-! ## Strings and sequences -/

theorem Same.length {x : Bytes} {X : Vector Bool n} (e : Same x X) : n = 8 * x.length := by
  simpa using (congrArg List.length e).symm

theorem SameSequence.length {xs : List Bytes} {X : Vector (Vector Bool s) n} (e : SameSequence xs X) :
    xs.length = n := by simpa using congrArg List.length e

theorem SameSequence.get {xs : List Bytes} {X : Vector (Vector Bool s) n} (e : SameSequence xs X) (i : Nat)
    (h : i < xs.length) (h' : i < n) : Same xs[i] X[i] := by
  have := List.getElem_of_eq e (i := i) (by simpa)
  simpa using this

theorem SameSequence.ext {xs : List Bytes} {X : Vector (Vector Bool s) n} (l : xs.length = n)
    (e : ∀ i (h : i < xs.length) (h' : i < n), Same xs[i] X[i]) : SameSequence xs X :=
  List.ext_getElem (by simpa) fun i h h' => by simpa using e i (by simpa using h) (by simpa using h')

theorem SameSequence.flatten {xs : List Bytes} {X : Vector (Vector Bool s) n} (e : SameSequence xs X) :
    Same xs.flatten X.flatten := by
  have (xs : List Bytes) : bitsOfBytesMsb xs.flatten = (xs.map bitsOfBytesMsb).flatten := by
    induction xs <;> simp [*]
  rw [Same, this, e]; cases X; simp [Vector.flatten_mk]; rfl

theorem SameSequence.map {f : Bytes → Bytes} {F : Block b → Block b} (hf : SameFunction f F) {xs : List Bytes}
    {X : Vector (Block b) n} (e : SameSequence xs X) : SameSequence (xs.map f) (X.map F) :=
  .ext (by simp [e.length]) fun i h h' => by simpa using hf (e.get i (by simpa using h) h')

private theorem zip (x y : Bytes) :
    bitsOfBytesMsb (Cbc.xor x y) = List.zipWith (· ^^ ·) (bitsOfBytesMsb x) (bitsOfBytesMsb y) :=
  List.ext_getElem (by simp [Cbc.xor, Nat.mul_min_mul_left]) fun i _ _ => by simp [Cbc.xor, getElem_bitsOfBytesMsb]

/-- Every pair of strings of one length. -/
theorem xor {x y : Bytes} {X Y : Vector Bool n} (ex : Same x X) (ey : Same y Y) : Same (Cbc.xor x y) (X ^^^ Y) := by
  rw [Same, zip, ex, ey]; exact Vector.toList_zipWith.symm

/-- On strings of two lengths, the outside function cuts the longer. -/
theorem xor_MSB {x y : Bytes} {X : Vector Bool u} {Y : Vector Bool n} (ex : Same x X) (ey : Same y Y) (h) :
    Same (Cbc.xor x y) (X ^^^ MSB u Y h) := by
  rw [Same, zip, ex, ey]
  have : u ≤ n := by simpa using h
  exact List.ext_getElem (by simp; omega) fun i _ _ => by simp

/-- Every string of `n` segments of `k` bytes. -/
theorem segments [NeZero (8 * k)] (x : Bytes) (h) :
    SameSequence (Cfb.segments k x) (segments n (8 * k) (bitsOfBytesMsb x) h) := by
  have pos : 0 < k := by have := NeZero.ne (8 * k); omega
  have l : x.length / k = n := by
    rw [show x.length = n * k by simp [Nat.mul_left_comm n] at h; omega, Nat.mul_div_cancel _ pos]
  refine .ext (by simp [Cfb.segments, l]) fun i _ _ => ?_
  simp [Cfb.segments, Same, Standards.Sp80038a.segments, bitsOfBytesMsb_take, bitsOfBytesMsb_drop, Nat.mul_assoc]

/-- Every string of `n` blocks of 16 bytes. -/
theorem blocks (x : Bytes) (h) : SameSequence (Cbc.blocks x) (Standards.Sp80038a.segments n 128 (bitsOfBytesMsb x) h) :=
  segments (k := 16) x h

/-- Every string of bytes stands in these relations to its bits, whole and in the blocks of 5.2. -/
theorem whole (x : Vector Byte k) : Same x.toList (first (8 * k) (bitsOfBytesMsb x)) :=
  (List.take_of_length_le (by simp)).symm

theorem ofBits [NeZero b] (x : Bytes) (h) : Same x (Blocks.ofBits b (bitsOfBytesMsb x) h).toBits :=
  (toBits_ofBits ..).symm

/-! ## Ciphers -/

/-- A cipher on `k` bytes, in the form in which the outside modes take one. -/
theorem cipher (f : Vector Byte k → Vector Byte k) :
    SameFunction (fun x => (f (.ofFn fun i => x.getD i 0)).toList) (onBits f) := fun x X e => by
  have := e.length
  refine (bitsOfBytesMsb_onBits f _ X (e.symm.trans (congrArg _ ?_))).symm
  exact List.ext_getElem (by simp; omega) fun i h _ => by simp [h]

open Fips197 in
/-- AES and its inverse, for every key of 16, 24 or 32 bytes. -/
theorem aes {Nk Nr : Nat} [Combination Nk Nr] (key : Vector Byte (4 * Nk)) :
    SameFunction (Cbc.aes key.toList) (onBits (n := 16) (CIPHER · Nr (KEYEXPANSION Nk key))) ∧
    SameFunction (Cbc.aesInv key.toList) (onBits (n := 16) (INVCIPHER · Nr (KEYEXPANSION Nk key))) := by
  simp only [← (Agree.Fips197.aes _ key).1, ← (Agree.Fips197.aes _ key).2, Cbc.aes, Cbc.aesInv, Vector.length_toList,
    show 4 * Nk / 4 = Nk by omega]
  exact ⟨cipher _, cipher _⟩

/-! ## ECB -/

/-- The outside ECB is that of TDEA, which the library does not define, so both sides run the outside cipher.
Every schedule and every sequence of one or more blocks. -/
theorem ecb (K : TripleDes.Schedule) {xs : List TripleDes.Block} {X : Vector (Block 64) n}
    (e : SameSequence (xs.map (·.toList)) X) (h) :
    SameSequence ((TripleDes.ecb K .encrypt xs).map (·.toList))
      (ECB_Encryption (onBits (n := 8) (TripleDes.encryptBlock K)) X h) ∧
    SameSequence ((TripleDes.ecb K .decrypt xs).map (·.toList))
      (ECB_Decryption (onBits (n := 8) (TripleDes.decryptBlock K)) X h) := by
  have l : xs.length = n := by simpa using e.length
  have (f : TripleDes.Block → TripleDes.Block) :
      SameSequence ((xs.map f).map (·.toList)) (sequence n fun j _ => onBits (n := 8) f X⟦j⟧) :=
    .ext (by simp [l]) fun i hi _ => by
      have := e.get i (by simp; omega) ‹_›
      have := bitsOfBytesMsb_onBits (n := 8) f (xs[i]'(by omega)) X[i] (by simpa using this.symm)
      simpa [sequence, term] using this.symm
  exact ⟨this _, this _⟩

/-! ## CBC and CFB -/

/-- A recursion that gives `y = out i x` for the term `x` in the state `i`, and goes on in the state `next i x y`. -/
private theorem feedback {α : Type} (bytes : α → Bytes) {f : Bytes → List α → List α} (out : Bytes → α → α)
    (next : Bytes → α → α → Bytes) {X Y : Vector (Vector Bool s) n} (I : (j : Nat) → 1 ≤ j ∧ j ≤ n → Block b)
    {i : Bytes} {xs : List α} (e : SameSequence (xs.map bytes) X) (nil : ∀ i, f i [] = [])
    (cons : ∀ i x xs, f i (x :: xs) = out i x :: f (next i x (out i x)) xs) (first : ∀ h, Same i (I 1 h))
    (hout : ∀ j h i x, Same i (I j h) → Same (bytes x) X⟦j⟧ → Same (bytes (out i x)) Y⟦j⟧)
    (hnext : ∀ j (h : 1 ≤ j ∧ j ≤ n) (h' : 1 ≤ j + 1 ∧ j + 1 ≤ n) (i : Bytes) (x y : α),
      Same i (I j h) → Same (bytes x) X⟦j⟧ → Same (bytes y) Y⟦j⟧ → Same (next i x y) (I (j + 1) h')) :
    SameSequence ((f i xs).map bytes) Y := by
  suffices ∀ (xs : List α) (j : Nat) (i : Bytes), (∀ h, Same i (I (j + 1) h)) →
      (xs.map bytes).map bitsOfBytesMsb = (X.toList.drop j).map (·.toList) →
      ((f i xs).map bytes).map bitsOfBytesMsb = (Y.toList.drop j).map (·.toList) from this xs 0 i first e
  intro xs
  induction xs with
  | nil => intro j i _ e; simpa [nil] using e
  | cons x xs ih =>
    intro j i ei e
    have lt : j < n := by have := congrArg List.length e; simp at this; omega
    rw [List.drop_eq_getElem_cons (by simpa)] at e ⊢
    simp only [cons, List.map_cons, List.cons.injEq] at e ⊢
    have := hout (j + 1) (by omega) i x (ei _) e.1
    exact ⟨this, ih _ _ (fun _ => hnext (j + 1) (by omega) _ i x _ (ei _) e.1 this) e.2⟩

section
variable {ciph : Cbc.Cipher} {CIPH_K : Block b → Block b} (hc : SameFunction ciph CIPH_K)
  {iv : Bytes} {IV : Block b} (hIV : Same iv IV)

private theorem previous_succ (C : Vector (Block b) n) (j : Nat) (h : 1 ≤ j ∧ j ≤ n) (h') :
    previous IV C (j + 1) h' = C⟦j⟧ := dif_no (by omega) ..

private theorem window_whole (C : Vector (Block b) n) (j : Nat) (h : 1 ≤ j ∧ j ≤ n) (h') :
    window IV C (j + 1) h' = C⟦j⟧ := by
  rw [window_succ _ _ (Nat.le_refl _) _ (by omega)]; ext i hi; simp

private theorem window_byte (C : Vector (Vector Bool 8) n) (j : Nat) (h : 1 ≤ j ∧ j ≤ n) (hb : 8 ≤ b) {i : Bytes}
    {c : Byte} (ei : Same i (window IV C j h)) (ec : Same [c] (term C j h)) (h') :
    Same (i.tail ++ [c]) (window IV C (j + 1) h') := by
  rw [window_succ _ _ hb _ (by omega), Same, bitsOfBytesMsb_append, ec, ← List.drop_one, bitsOfBytesMsb_drop, ei]
  rw [Vector.toList_cast, Vector.toList_append, LSB, toList_first, List.take_of_length_le (by simp)]
  simp [show b - (b - 8) = 8 by omega]

private theorem xor_head {p : Byte} {o : Bytes} {P : Vector Bool 8} {O : Block b} (ep : Same [p] P)
    (eo : Same o O) (h) : Same [p ^^^ o.headD 0] (P ^^^ MSB 8 O h) := by
  have := eo.length
  rcases o with _ | ⟨o, _⟩
  · simp at h this; omega
  · exact xor_MSB ep eo h

private theorem bytes (x : Bytes) (h) :
    SameSequence (x.map ([·])) (Standards.Sp80038a.segments n 8 (bitsOfBytesMsb x) h) := by
  have := segments (k := 1) x h
  rwa [show Cfb.segments 1 x = x.map ([·]) from List.ext_getElem (by simp [Cfb.segments]) fun i _ h => by
    simp only [Cfb.segments, List.getElem_map, List.getElem_range, Nat.one_mul]
    rw [List.drop_eq_getElem_cons (by simpa using h)]; rfl] at this

private theorem flatten_bytes (x : Bytes) : (x.map ([·])).flatten = x := by induction x <;> simp [*]

include hc hIV

/-- Every sequence of one or more blocks. -/
theorem cbcEncrypt {ps : List Bytes} {P : Vector (Block b) n} (e : SameSequence ps P) (h) :
    SameSequence (Cbc.encrypt ciph iv ps) (CBC_Encryption CIPH_K IV P h) := by
  rw [← List.map_id ps] at e; rw [← List.map_id (Cbc.encrypt ..)]
  refine feedback id (fun i p => ciph (Cbc.xor p i)) (fun _ _ c => c) (previous IV (CBC_Encryption CIPH_K IV P h) · ·)
    e (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => hIV) (fun j _ _ _ ei ep => ?_) fun j hj _ _ _ _ _ _ ec => ?_
  · rw [term_CBC_Encryption]; exact hc (xor ep ei)
  · rw [previous_succ _ j hj]; exact ec

/-- Every sequence of one or more blocks. `CIPH_K` stands for the inverse cipher. -/
theorem cbcDecrypt {cs : List Bytes} {C : Vector (Block b) n} (e : SameSequence cs C) (h) :
    SameSequence (Cbc.decrypt ciph iv cs) (CBC_Decryption CIPH_K IV C h) := by
  rw [← List.map_id cs] at e; rw [← List.map_id (Cbc.decrypt ..)]
  refine feedback id (fun i c => Cbc.xor (ciph c) i) (fun _ c _ => c) (previous IV C · ·)
    e (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => hIV) (fun j _ _ _ ei ec => ?_) fun j hj _ _ _ _ _ ec _ => ?_
  · rw [term_CBC_Decryption]; exact xor (hc ec) ei
  · rw [previous_succ _ j hj]; exact ec

omit hc hIV in
/-- The block from which the outside CBC and CFB go on is `C_n`. -/
theorem cbcNext {cs : List Bytes} {C : Vector (Block b) n} (e : SameSequence cs C) (h : 1 ≤ n) :
    Same (Cbc.next iv cs) C⟦n⟧ := by
  have := e.length
  rw [Cbc.next, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  simpa [term, this] using e.get (n - 1) (by omega) (by omega)

/-- `s = b`, on every sequence of one or more blocks. -/
theorem cfbEncrypt {ps : List Bytes} {P : Vector (Block b) n} (e : SameSequence ps P) (h) :
    SameSequence (Cfb.encrypt ciph iv ps) (CFB_Encryption CIPH_K IV P h) := by
  rw [← List.map_id ps] at e; rw [← List.map_id (Cfb.encrypt ..)]
  refine feedback id (fun i p => Cbc.xor p (ciph i)) (fun _ _ c => c) (window IV (CFB_Encryption CIPH_K IV P h) · ·)
    e (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => ?_) (fun j _ _ _ ei ep => ?_) fun j hj _ _ _ _ _ _ ec => ?_
  · rw [window_one]; exact hIV
  · rw [term_CFB_Encryption]; exact xor_MSB ep (hc ei) _
  · rw [window_whole _ j hj]; exact ec

/-- `s = b`, on every sequence of one or more blocks. -/
theorem cfbDecrypt {cs : List Bytes} {C : Vector (Block b) n} (e : SameSequence cs C) (h) :
    SameSequence (Cfb.decrypt ciph iv cs) (CFB_Decryption CIPH_K IV C h) := by
  rw [← List.map_id cs] at e; rw [← List.map_id (Cfb.decrypt ..)]
  refine feedback id (fun i c => Cbc.xor c (ciph i)) (fun _ c _ => c) (window IV C · ·)
    e (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => ?_) (fun j _ _ _ ei ec => ?_) fun j hj _ _ _ _ _ ec _ => ?_
  · rw [window_one]; exact hIV
  · rw [term_CFB_Decryption]; exact xor_MSB ec (hc ei) _
  · rw [window_whole _ j hj]; exact ec

/-- `s = 8`, on every string of one or more bytes. -/
theorem cfb8Encrypt (ps : Bytes) (l h) : Same (Cfb8.encrypt ciph iv ps)
    (CFB_Encryption CIPH_K IV (Standards.Sp80038a.segments n 8 (bitsOfBytesMsb ps) l) h).flatten := by
  rw [← flatten_bytes (Cfb8.encrypt ..)]
  refine (feedback ([·]) (fun i p => p ^^^ (ciph i).headD 0) (fun i _ c => i.tail ++ [c])
    (window IV (CFB_Encryption CIPH_K IV _ h) · ·) (bytes ps l) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => ?_)
    (fun j _ _ _ ei ep => ?_) fun j hj _ _ _ _ ei _ ec => window_byte _ j hj h.2.2 ei ec _).flatten
  · rw [window_one]; exact hIV
  · rw [term_CFB_Encryption]; exact xor_head ep (hc ei) _

/-- `s = 8`, on every string of one or more bytes. -/
theorem cfb8Decrypt (cs : Bytes) (l h) : Same (Cfb8.decrypt ciph iv cs)
    (CFB_Decryption CIPH_K IV (Standards.Sp80038a.segments n 8 (bitsOfBytesMsb cs) l) h).flatten := by
  rw [← flatten_bytes (Cfb8.decrypt ..)]
  refine (feedback ([·]) (fun i c => c ^^^ (ciph i).headD 0) (fun i c _ => i.tail ++ [c])
    (window IV _ · ·) (bytes cs l) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => ?_)
    (fun j _ _ _ ei ec => ?_) fun j hj _ _ _ _ ei ec _ => window_byte _ j hj h.2.2 ei ec _).flatten
  · rw [window_one]; exact hIV
  · rw [term_CFB_Decryption]; exact xor_head ec (hc ei) _

/-- The outside functions on strings, with `s = b = 8k`, on every string of one or more whole blocks. They also
take a shorter last segment, which 5.2 does not admit. -/
theorem cfbFinal [NeZero b] (e : b = 8 * k) (x : Bytes) (l h) :
    Same (Cfb.encryptFinal ciph k iv x)
      (CFB_Encryption CIPH_K IV (Standards.Sp80038a.segments n b (bitsOfBytesMsb x) l) h).flatten ∧
    Same (Cfb.decryptFinal ciph k iv x)
      (CFB_Decryption CIPH_K IV (Standards.Sp80038a.segments n b (bitsOfBytesMsb x) l) h).flatten := by
  subst e
  have : Cfb.tail k x = [] := List.drop_eq_nil_of_le (by
    rw [show x.length = k * n by simp [Nat.mul_left_comm n, Nat.mul_comm n] at l; omega,
      Nat.mul_div_cancel_left _ (by omega)]; omega)
  simp only [Cfb.encryptFinal, Cfb.decryptFinal, this, Cbc.xor, List.zipWith_nil_left, List.append_nil]
  exact ⟨(cfbEncrypt hc hIV (segments x l) h).flatten, (cfbDecrypt hc hIV (segments x l) h).flatten⟩

/-! ## OFB and CTR -/

private theorem iterate (j : Nat) : Same (Nat.repeat ciph j iv) (Nat.repeat CIPH_K j IV) := by
  induction j with
  | zero => exact hIV
  | succ j ih => exact hc ih

private theorem iterates (h) :
    SameSequence ((List.range n).map (Nat.repeat ciph · iv)) (counters CIPH_K IV n h) :=
  .ext (by simp) fun i _ hi => by
    have := term_counters CIPH_K IV h (i + 1) (by omega)
    simp only [term, Nat.add_sub_cancel] at this
    simpa [this] using iterate hc hIV i

omit hc hIV

private theorem repeat_succ {α : Type} (f : α → α) (j : Nat) (x : α) : Nat.repeat f j (f x) = f (Nat.repeat f j x) := by
  induction j <;> simp_all [Nat.repeat]

private theorem outputs_eq (ciph : Cbc.Cipher) (iv : Bytes) (n : Nat) :
    Ofb.outputs ciph iv n = ((List.range n).map (Nat.repeat ciph · iv)).map ciph := by
  induction n generalizing iv <;> simp_all [Ofb.outputs, List.range_succ_eq_map, Nat.repeat, repeat_succ]

private theorem counters_eq (t : Bytes) (n : Nat) : Ctr.counters t n = (List.range n).map (Nat.repeat Ctr.inc · t) := by
  induction n generalizing t <;> simp_all [Ctr.counters, List.range_succ_eq_map, Nat.repeat, repeat_succ]

/-- The standard incrementing function on all the bits of a block of 128, the only size that the outside one has. -/
theorem inc : SameFunction Ctr.inc (incrementLSB (b := 128) 128 ·) := fun x X e => by
  have toNat : Ctr.toNat x = int X := by
    rw [int, ← e, natOfBitsMsb_bitsOfBytesMsb, natOfBytesBE, natOfBytesLE, List.foldr_reverse, Ctr.toNat]
    simp only [Nat.add_comm]
  have all (b : Nat) (X : Block b) (h) : incrementLSB b X h = bitsMsb (BitVec.ofNat b (int X + 1)) := by
    have : LSB b X = X := by ext; simp
    rw [incrementLSB, this, increment, binary, ← Vector.toList_inj, Vector.toList_cast, Vector.toList_append, MSB,
      toList_first, Nat.sub_self, List.take_zero, List.nil_append]
    refine congrArg (fun x : BitVec b => (bitsMsb x).toList) (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofNatLT, BitVec.toNat_ofNat, val_mod]; norm_cast
  simp only [Same, all, ← bitsOfBytesMsb_bytesBE (n := 16), Ctr.inc, toNat]
  refine congrArg _ (List.ext_getElem (by simp [Ctr.ofNat]) fun i _ hi => BitVec.eq_of_toNat_eq ?_)
  simp at hi
  simp [Ctr.ofNat, bytesBE, bytesLE, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  rw [show 340282366920938463463374607431768211456 = 256 ^ (15 - i) * (256 * 256 ^ i) by
    rw [← Nat.pow_succ', ← Nat.pow_add, show 15 - i + i.succ = 16 by omega], Nat.mod_mul_right_div_self,
    Nat.mod_mul_right_mod]

/-- Every first block of 128 bits, and every number of blocks but zero. -/
theorem counters {t : Bytes} {T₁ : Block 128} (e : Same t T₁) (h) :
    SameSequence (Ctr.counters t n) (counters (incrementLSB 128 ·) T₁ n h) :=
  counters_eq t n ▸ iterates inc e h

/-- The block from which the outside function goes on is the initial counter block of the first approach of B.2. -/
theorem ctrNext {t : Bytes} {T₁ : Block 128} (e : Same t T₁) (h h') :
    Same (Ctr.next t n) (nextInitial 128 (Standards.Sp80038a.counters (incrementLSB 128 ·) T₁ n h) h') := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [nextInitial, term_counters]; exact inc (iterate inc e _)

/-- The number of blocks, for `b = 8k` and every string of one or more bytes. -/
theorem blockCount (hb : b = 8 * k) {x : Bytes} {X : Blocks b n u} (e : Same x X.toBits) :
    Ofb.blockCount k x.length = n := by
  have := X.sizes; have := e.length
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  subst hb
  refine Nat.div_eq_of_lt_le ?_ ?_ <;> simp [Nat.add_mul, Nat.mul_left_comm n] at * <;> omega

include hc

private theorem stream {ts : List Bytes} {T : Vector (Block b) n} (eT : SameSequence ts T) {x : Bytes}
    {X : Blocks b n u} (e : Same x X.toBits) :
    Same (Cbc.xor x (ts.map ciph).flatten) (CTR_Encryption CIPH_K T X).toBits := by
  have := X.sizes
  have : NeZero b := ⟨by omega⟩
  have le : (n - 1) * b + u ≤ n * b := by rw [show n * b = (n - 1 + 1) * b by congr 1; omega, Nat.succ_mul]; omega
  rw [Same, xor_MSB e (eT.map hc).flatten (by simpa)]
  refine congrArg _ (Vector.ext fun i hi => ?_)
  rw [getElem_CTR_Encryption _ _ _ _ _ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))]
  simp

private theorem blockwise {ts xs : List Bytes} {T : Vector (Block b) n} (eT : SameSequence ts T) {X : Blocks b n b}
    (e : SameSequence xs (terms X)) :
    SameSequence (List.zipWith Cbc.xor xs (ts.map ciph)) (terms (CTR_Encryption CIPH_K T X)) := by
  have := X.sizes; have := e.length; have := eT.length
  refine .ext (by simp; omega) fun i _ hi => ?_
  have := xor (e.get i (by omega) hi) (hc (eT.get i (by omega) (by omega)))
  rw [List.getElem_zipWith, List.getElem_map, Same, this]
  simp only [Vector.getElem_push, CTR_Encryption]
  split
  · simp [sequence, term]
  · congr 2; ext; simp [sequence, term, show i = n - 1 by omega]

include hIV

/-- Every sequence of one or more whole blocks. -/
theorem ofb {xs : List Bytes} {X : Blocks b n b} (e : SameSequence xs (terms X)) :
    SameSequence (Ofb.crypt ciph iv xs) (terms (OFB_Encryption CIPH_K IV X)) ∧
    SameSequence (Ofb.crypt ciph iv xs) (terms (OFB_Decryption CIPH_K IV X)) := by
  have := X.sizes; have := e.length
  rw [Ofb.crypt, show xs.length = n by omega, outputs_eq, OFB_Decryption_eq, OFB_eq_CTR]
  exact and_self_iff.2 (blockwise hc (iterates hc hIV _) e)

/-- With `b = 8k`, on every string of one or more bytes. -/
theorem ofbFinal (hb : b = 8 * k) {x : Bytes} {X : Blocks b n u} (e : Same x X.toBits) :
    Same (Ofb.cryptFinal ciph k iv x) (OFB_Encryption CIPH_K IV X).toBits ∧
    Same (Ofb.cryptFinal ciph k iv x) (OFB_Decryption CIPH_K IV X).toBits := by
  rw [Ofb.cryptFinal, blockCount hb e, outputs_eq, OFB_Decryption_eq, OFB_eq_CTR]
  exact and_self_iff.2 (stream hc (iterates hc hIV _) e)

end
variable {ciph : Cbc.Cipher} {CIPH_K : Block 128 → Block 128} (hc : SameFunction ciph CIPH_K)
  {t : Bytes} {T₁ : Block 128} (ht : Same t T₁)
include hc ht

/-- With the counter blocks of B.1 for `m = b = 128`, on every sequence of one or more whole blocks. -/
theorem ctr {xs : List Bytes} {X : Blocks 128 n 128} (e : SameSequence xs (terms X)) :
    let T := Standards.Sp80038a.counters (incrementLSB 128 ·) T₁ n X.sizes.1
    SameSequence (Ctr.crypt ciph t xs) (terms (CTR_Encryption CIPH_K T X)) ∧
    SameSequence (Ctr.crypt ciph t xs) (terms (CTR_Decryption CIPH_K T X)) := by
  have := X.sizes; have := e.length
  rw [Ctr.crypt, show xs.length = n by omega]
  exact and_self_iff.2 (blockwise hc (counters ht _) e)

/-- With the same counter blocks, on every string of one or more bytes. -/
theorem ctrFinal {x : Bytes} {X : Blocks 128 n u} (e : Same x X.toBits) :
    let T := Standards.Sp80038a.counters (incrementLSB 128 ·) T₁ n X.sizes.1
    Same (Ctr.cryptFinal ciph t x) (CTR_Encryption CIPH_K T X).toBits ∧
    Same (Ctr.cryptFinal ciph t x) (CTR_Decryption CIPH_K T X).toBits := by
  rw [Ctr.cryptFinal, show Ctr.blockCount x.length = n from blockCount (k := 16) rfl e]
  exact and_self_iff.2 (stream hc (counters ht _) e)

omit hc ht
open Fips197
variable {Nk Nr : Nat} [Combination Nk Nr] (key : Vector Byte (4 * Nk)) (iv : Vector Byte 16) (x : Bytes)

/-! ## Two instances, with AES on strings of bytes -/

/-- Every key, IV and string of one or more whole blocks. -/
theorem aesCbc (l h) : bitsOfBytesMsb (Cbc.encrypt (Cbc.aes key.toList) iv.toList (Cbc.blocks x)).flatten =
    (CBC_Encryption (onBits (n := 16) (CIPHER · Nr (KEYEXPANSION Nk key))) (first 128 (bitsOfBytesMsb iv))
      (Standards.Sp80038a.segments n 128 (bitsOfBytesMsb x) l) h).flatten.toList :=
  (cbcEncrypt (aes key).1 (whole iv) (blocks x l) h).flatten

/-- Every key, first counter block and string of one or more bytes. -/
theorem aesCtr (h h') : bitsOfBytesMsb (Ctr.cryptFinal (Cbc.aes key.toList) iv.toList x) =
    (CTR_Encryption (onBits (n := 16) (CIPHER · Nr (KEYEXPANSION Nk key)))
      (Standards.Sp80038a.counters (incrementLSB 128 ·) (first 128 (bitsOfBytesMsb iv)) _ h')
      (.ofBits 128 (bitsOfBytesMsb x) h)).toBits.toList :=
  (ctrFinal (aes key).1 (whole iv) (ofBits x h)).1

end Agree.Sp80038a
