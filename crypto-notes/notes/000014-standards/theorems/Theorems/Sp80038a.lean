import Standards.Fips197.Lemmas
import Standards.Sp80038a.Lemmas
import Standards.Sp80038a.Requirements
import Standards.Sp80038d.Lemmas
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring

/-! What SP 800-38A asserts in its descriptions and appendices, and its relation to FIPS 197 and SP 800-38D. -/
namespace Standards.Sp80038a
variable {b n s u m : ℕ} (CIPH_K CIPH_K_inv : Block b → Block b) (IV : Block b)

theorem concatenation_example : ([0, 0, 1] ++ [1, 0, 1, 1, 1] : Bits) = [0, 0, 1, 1, 0, 1, 1, 1] := rfl

private theorem getElem_counters (inc : Block b → Block b) (T₁ : Block b) (h) (i : ℕ) (hi) :
    (counters inc T₁ n h)[i]'hi = Nat.repeat inc i T₁ := term_counters _ T₁ h (i + 1) (by omega)

private theorem repeat_repeat (f : Block b → Block b) (i k : ℕ) (X : Block b) :
    Nat.repeat f i (Nat.repeat f k X) = Nat.repeat f (i + k) X := by
  induction i with
  | zero => simp [Nat.repeat]
  | succ i ih => rw [Nat.succ_add]; exact congrArg f ih

/-! ## The cipher -/

/-- AES on strings of 128 bits, with any key schedule, meets the hypotheses of the theorems on ECB and CBC. -/
theorem aes_inverse {Nr : ℕ} (w : Fips197.Schedule Nr) (X : Block 128) :
    onBits (n := 16) (Fips197.INVCIPHER · Nr w) (onBits (n := 16) (Fips197.CIPHER · Nr w) X) = X ∧
    onBits (n := 16) (Fips197.CIPHER · Nr w) (onBits (n := 16) (Fips197.INVCIPHER · Nr w) X) = X :=
  ⟨onBits_onBits (n := 16) (f := (Fips197.CIPHER · Nr w)) (g := (Fips197.INVCIPHER · Nr w))
      (Fips197.INVCIPHER_CIPHER · w) X,
    onBits_onBits (n := 16) (f := (Fips197.INVCIPHER · Nr w)) (g := (Fips197.CIPHER · Nr w))
      (Fips197.CIPHER_INVCIPHER · w) X⟩

/-! ## Section 6 -/

/-- Equal plaintext blocks give equal ciphertext blocks, in any messages and positions. -/
theorem ECB_codebook {n' : ℕ} (P : Vector (Block b) n) (P' : Vector (Block b) n') (h h' j hj j' hj')
    (e : term P j hj = term P' j' hj') :
    term (ECB_Encryption CIPH_K P h) j hj = term (ECB_Encryption CIPH_K P' h') j' hj' := by
  simp [ECB_Encryption, e]

/-- The input block after `i_1 … i_b` and the segment `c_1 … c_s` is `i_(s+1) … i_b c_1 … c_s`, which also results from
a circular shift by `s` positions and the replacement of the last `s` bits. -/
theorem window_feedback (C : Vector (Vector Bool s) n) (hs : s ≤ b) (j : ℕ) (h : 1 ≤ j ∧ j + 1 ≤ n) :
    (window IV C (j + 1)).toList = (window IV C j).toList.drop s ++ C⟦j⟧ ∧
    (window IV C (j + 1)).toList = ((window IV C j).toList.rotate s).take (b - s) ++ C⟦j⟧ := by
  have : (window IV C (j + 1)).toList = (window IV C j).toList.drop s ++ C⟦j⟧ := by
    rw [window_succ IV C hs (j + 1) (by omega)]
    rw [Vector.toList_cast, Vector.toList_append]
    simp [LSB, show b - (b - s) = s by omega, List.take_of_length_le]
  exact ⟨this, by rw [this, List.rotate_eq_drop_append_take (by simpa), List.take_left' (by simp)]⟩

theorem index_div_lt [NeZero b] (P : Blocks b n u) {i : ℕ} (hi : i < (n - 1) * b + u) : i / b < n :=
  (Nat.div_lt_iff_lt_mul (NeZero.pos b)).2 (by
    have := P.sizes
    have : n * b = (n - 1) * b + b := by rw [← Nat.succ_mul]; congr 1; omega
    omega)

/-- Where two messages share a counter block, the plaintext and ciphertext of one recover the plaintext of the other. -/
theorem CTR_reuse [NeZero b] {n' u' : ℕ} (T : Vector (Block b) n) (T' : Vector (Block b) n') (P : Blocks b n u)
    (P' : Blocks b n' u') (i i' : ℕ) (hi hi') (position : i % b = i' % b)
    (counter : T[i / b]'(index_div_lt P hi) = T'[i' / b]'(index_div_lt P' hi')) :
    P'.toBits[i']'hi' = ((CTR_Encryption CIPH_K T' P').toBits[i'] ^^
      ((CTR_Encryption CIPH_K T P).toBits[i]'hi ^^ P.toBits[i])) := by
  simp only [getElem_CTR_Encryption _ _ _ _ _ (index_div_lt P hi), getElem_CTR_Encryption _ _ _ _ _ (index_div_lt P' hi'),
    counter, position]
  cases P.toBits[i] <;> simp

/-- The same holds in OFB if the IV of one message is the input block `I_(k+1)` of the other, such as its IV. -/
theorem OFB_reuse [NeZero b] {n' u' : ℕ} (P : Blocks b n u) (P' : Blocks b n' u') (k i : ℕ) (hi hi') :
    P'.toBits[i]'hi' = ((OFB_Encryption CIPH_K (Nat.repeat CIPH_K k IV) P').toBits[i] ^^
      ((OFB_Encryption CIPH_K IV P).toBits[i + k * b]'hi ^^ P.toBits[i + k * b])) := by
  simp only [OFB_eq_CTR]
  refine CTR_reuse _ _ _ _ _ _ _ _ _ (by simp) ?_
  simp only [getElem_counters, Nat.add_mul_div_right _ _ (NeZero.pos b), repeat_repeat]

/-- GCTR of SP 800-38D is CTR with the standard incrementing function on 32 bits. -/
theorem GCTR_eq_CTR (CIPH_K : Block 128 → Block 128) (ICB : Block 128) (X : Bits) (h : 1 ≤ len(X)) :
    (Sp80038d.GCTR CIPH_K ICB X).toList = (CTR_Encryption CIPH_K
      (counters (incrementLSB 32 ·) ICB _ (count_rest 128 h).2.1) (.ofBits 128 X h)).toBits.toList := by
  have := count_rest 128 h
  refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
  have hi : i < len(X) := by simpa using hi
  have hT : i / 128 < count len(X) 128 := by simp only [count, ceilDiv]; omega
  have := term_counters (incrementLSB 32 ·) ICB this.2.1 (i / 128 + 1) (by omega)
  simp only [term, Nat.add_sub_cancel] at this
  simp only [Vector.getElem_toList, Sp80038d.getElem_GCTR _ _ _ _ hi, getElem_CTR_Encryption _ _ _ _ _ hT, this]
  congr 1
  exact (List.getElem_of_eq (toBits_ofBits X h) _).symm

/-! ## Appendix A -/

/-- The padded string has a positive multiple of `s` bits, and it is the shortest such extension. -/
theorem length_pad [NeZero s] (X : Bits) :
    s ∣ len(pad s X) ∧ len(X) < len(pad s X) ∧ len(pad s X) ≤ len(X) + s := by
  have lt := (-(len(X) + 1) mod s).isLt
  have : ((-(len(X) + 1) mod s).val : ℤ) = -(len(X) + 1) % s :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := NeZero.pos s; omega))
  have e : len(pad s X) = len(X) + 1 + (-(len(X) + 1) mod s).val := by simp only [pad, List.length_append]; simp
  refine ⟨Int.natCast_dvd_natCast.1 ?_, by omega, by omega⟩
  rw [e]; push_cast
  rw [this, Int.dvd_iff_emod_eq_zero, Int.add_emod_emod, add_neg_cancel, Int.zero_emod]

/-- A complete message receives a whole block of padding. -/
theorem length_pad_complete [NeZero s] (X : Bits) (h : s ∣ len(X)) : len(pad s X) = len(X) + s := by
  obtain ⟨d, lt, le⟩ := length_pad (s := s) X
  have := Nat.le_of_dvd (by omega) (Nat.dvd_sub d h); omega

/-- The padding can be removed unambiguously. -/
theorem pad_injective [NeZero s] : Function.Injective (pad s) := fun X Y e => by
  have (X : Bits) : ((pad s X).reverse.dropWhile (!·)).tail = X.reverse := by simp [pad]
  exact List.reverse_injective (by rw [← this, e, this])

theorem unpad_pad [NeZero s] (X : Bits) : unpad (pad s X) (by simp [pad]) = X := by simp [unpad, pad]

/-! ## Appendix B -/

theorem int_increment (X : Vector Bool m) : int (increment X) = (int X + 1) % 2 ^ m := by
  rw [increment, int_binary, val_mod]; norm_cast

theorem increment_binary (x : ℕ) (h) :
    increment (binary x m h) = binary ((x + 1) % 2 ^ m) m (Nat.mod_lt _ (Nat.two_pow_pos m)) := by
  simp only [increment, int_binary, val_mod]; norm_cast

theorem MSB_incrementLSB (X : Block b) (h) : MSB (b - m) (incrementLSB m X h) = MSB (b - m) X := by
  ext i hi; simp [incrementLSB, hi]

theorem LSB_incrementLSB (X : Block b) (h) : LSB m (incrementLSB m X h) = increment (LSB m X) := by
  ext i hi; simp [incrementLSB]

/-- The part of the `m` least significant bits exists, and the two definitions agree on it. -/
theorem Part.exists_LSB (h : 1 ≤ m ∧ m ≤ b) : ∃ part : Part b, (∀ p hp, part.mask[p]'hp = decide (b - m ≤ p)) ∧
    part.size = m ∧ (∀ X, part.increment X = incrementLSB m X) ∧
    ∀ (T : Vector (Block b) n) (hn : 1 ≤ n), part.nextInitial T = Sp80038a.nextInitial m T := by
  let part : Part b := ⟨.ofFn fun p => b - m ≤ p, Vector.mem_iff_getElem.2 ⟨b - 1, by omega, by simp; omega⟩⟩
  let position : Vector (Fin b) m := .ofFn fun i => ⟨b - m + i, by omega⟩
  have increasing : position.toList.Pairwise (· < ·) := by simp [position, List.pairwise_iff_getElem, Fin.lt_def]
  have mem (p : Fin b) : p ∈ position ↔ part.mask[p] := by
    simp only [part, position, Vector.mem_ofFn, Fin.ext_iff, Fin.getElem_fin, Vector.getElem_ofFn, decide_eq_true_eq]
    exact ⟨fun ⟨i, e⟩ => by omega, fun le => ⟨⟨p - (b - m), by omega⟩, by simp; omega⟩⟩
  have inc (X : Block b) : part.increment X = incrementLSB m X := by
    have e : position.map (X[·]) = LSB m X := by ext; simp [position]
    refine (part.eq_increment position increasing mem X _ (fun i hi => ?_) fun p hp ne => ?_).symm
    · rw [e]; simp [position, incrementLSB]
    · simp [incrementLSB, show p < b - m by simp [part] at ne; omega]
  exact ⟨part, by simp [part], by simp [size, part.positions_eq position increasing mem], inc, fun T hn => inc _⟩

/-- Blocks in which some part of `m` bits is incremented are distinct within a message of `n ≤ 2^m` blocks. -/
theorem distinct_of_increment (part : Block b → Vector Bool m) (T : Vector (Block b) n) (hn : n ≤ 2 ^ m)
    (step : ∀ j h h', part (term T (j + 1) h') = increment (part (term T j h))) {i j : ℕ} (hi hj)
    (e : term T i hi = term T j hj) : i = j := by
  have value (i k : ℕ) (hi h) : int (part (term T (i + k) h)) = (int (part (term T i hi)) + k) % 2 ^ m := by
    induction k with
    | zero => exact (Nat.mod_eq_of_lt (by simpa using int_lt (part (term T i hi)))).symm
    | succ k ih => erw [step (i + k) (by omega) h, int_increment, ih, Nat.mod_add_mod]; rfl
  wlog le : i ≤ j generalizing i j
  · exact (this hj hi e.symm (by omega)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  have := value i k hi hj
  have lt : int (part (term T i hi)) < 2 ^ m := by simpa using int_lt (part (term T i hi))
  rw [← e, eq_comm, ← Nat.mod_eq_of_lt lt, Nat.mod_add_mod] at this
  have : 2 ^ m ∣ k := by simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right ..)).1 this.symm
  have := Nat.eq_zero_of_dvd_of_lt this (by omega); omega

theorem counters_distinct (T₁ : Block b) (h : 1 ≤ m ∧ m ≤ b) (h₁) (hn : n ≤ 2 ^ m) {i j : ℕ} (hi hj)
    (e : term (counters (incrementLSB m ·) T₁ n h₁) i hi = term (counters (incrementLSB m ·) T₁ n h₁) j hj) : i = j :=
  distinct_of_increment (fun X => LSB m X) _ hn (fun j _ _ => by
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [term_counters, Nat.add_sub_cancel, Nat.repeat, LSB_incrementLSB]) hi hj e

/-- The counter blocks of a message, or of all messages in the first approach, are distinct exactly if there are at
most `2^m`. -/
theorem Part.counters_nodup (part : Part b) (T₁ : Block b) (h) :
    (counters part.increment T₁ n h).toList.Nodup ↔ PermittedBlocks part.size n := by
  have value (k : ℕ) : int (part.bits (Nat.repeat part.increment k T₁)) = (int (part.bits T₁) + k) % 2 ^ part.size := by
    induction k with
    | zero => exact (Nat.mod_eq_of_lt (by simpa [Nat.repeat] using int_lt (part.bits T₁))).symm
    | succ k ih => rw [Nat.repeat, bits_increment, int_increment, ih, Nat.mod_add_mod]; rfl
  have outside (k p : ℕ) (hp) (e : part.mask[p]'hp = 0) : (Nat.repeat part.increment k T₁)[p] = T₁[p] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.repeat, getElem_increment _ _ _ _ e, ih]
  rw [List.nodup_iff_injective_getElem]
  refine ⟨fun inj => not_lt.1 fun lt => ?_, fun hn i j e => Fin.ext ?_⟩
  · have pos := Nat.two_pow_pos part.size
    refine absurd (congrArg Fin.val (@inj ⟨2 ^ part.size, by simpa⟩ ⟨0, by simp; omega⟩ ?_)) pos.ne'
    simp only [Vector.getElem_toList, getElem_counters]
    refine part.ext_bits (int_injective ?_) (outside _)
    rw [value, value, Nat.add_mod_right, Nat.add_zero]
  · have := distinct_of_increment part.bits (counters part.increment T₁ n h) hn (fun j _ _ => by
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [term_counters, Nat.add_sub_cancel, Nat.repeat, bits_increment])
      (i := i + 1) (j := j + 1) (by have := i.2; simp at this; omega) (by have := j.2; simp at this; omega) e
    omega

/-- The standard incrementing function meets the condition on other functions. -/
theorem permittedIncrementing_increment (allowable : List (Vector Bool m)) (h) (hn : n ≤ 2 ^ m) :
    PermittedIncrementing increment allowable n h := fun X _ => List.nodup_iff_injective_getElem.2 fun i j e => by
  have := distinct_of_increment id (counters increment X n h) hn (fun j _ _ => by
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [term_counters, Nat.add_sub_cancel, Nat.repeat, id])
    (i := i + 1) (j := j + 1) (by have := i.2; simp at this; omega) (by have := j.2; simp at this; omega) e
  omega

private theorem append {n' : ℕ} (inc : Block b → Block b) (T₁ : Block b) (h₁ : 1 ≤ n) (h₂ : 1 ≤ n') :
    counters inc T₁ n h₁ ++ counters inc (inc (counters inc T₁ n h₁)⟦n⟧) n' h₂ = counters inc T₁ (n + n') := by
  ext i hi : 1
  simp only [Vector.getElem_append, getElem_counters, term_counters]
  split
  · rfl
  · exact (repeat_repeat _ _ (n - 1 + 1) _).trans (by congr 1; omega)

/-- In the first approach, two messages have the counter blocks of their concatenation. -/
theorem Part.counters_append {n' : ℕ} (part : Part b) (T₁ : Block b) (h₁ h₂) :
    let T := counters part.increment T₁ n h₁
    T ++ counters part.increment (part.nextInitial T) n' h₂ = counters part.increment T₁ (n + n') := append ..

theorem counters_append {n' : ℕ} (T₁ : Block b) (h : 1 ≤ m ∧ m ≤ b) (h₁ h₂) :
    let T := counters (incrementLSB m ·) T₁ n h₁
    T ++ counters (incrementLSB m ·) (nextInitial m T) n' h₂ = counters (incrementLSB m ·) T₁ (n + n') := append ..

/-- In the second approach, the index is incremented by the standard incrementing function. -/
theorem nonceCounters_succ (N : Vector Bool (ceilDiv b 2)) (h) (j : ℕ) (hj hj') : ∃ hm,
    term (nonceCounters N n h) (j + 1) hj' = incrementLSB (b - ceilDiv b 2) (term (nonceCounters N n h) j hj) hm := by
  refine ⟨⟨Nat.pos_of_ne_zero fun e => by rw [e] at h; omega, by omega⟩, ?_⟩
  have le : ceilDiv b 2 ≤ b := by simp only [ceilDiv]; omega
  have lsb (Y : Vector Bool (b - ceilDiv b 2)) (e h) : LSB (b - ceilDiv b 2) ((N ++ Y).cast e : Block b) h = Y := by
    ext i hi; simp [show b - (b - ceilDiv b 2) = ceilDiv b 2 by omega]
  simp only [nonceCounters, term_sequence, incrementLSB, lsb, increment_binary,
    Nat.mod_eq_of_lt (show j + 1 < 2 ^ (b - ceilDiv b 2) by omega)]
  ext i hi
  simp only [Vector.getElem_cast, Vector.getElem_append, show b - (b - ceilDiv b 2) = ceilDiv b 2 by omega]
  split <;> simp [*]

/-- A counter block determines the message nonce and the index. -/
theorem nonceCounters_distinct {n' : ℕ} (N N' : Vector Bool (ceilDiv b 2)) (h h' j hj j' hj')
    (e : term (nonceCounters N n h) j hj = term (nonceCounters N' n' h') j' hj') : N = N' ∧ j = j' := by
  simp only [nonceCounters, term_sequence] at e
  obtain ⟨e₁, e₂⟩ := Vector.append_inj (Vector.toList_inj.1 (congrArg Vector.toList e :))
  exact ⟨e₁, by simpa only [int_binary] using congrArg (fun X : Vector Bool _ => int X) e₂⟩

/-! ## Appendix C -/

/-- The first method gives distinct IVs for distinct nonces. -/
theorem nonceIV_injective (inj : Function.Injective CIPH_K) : Function.Injective (nonceIV CIPH_K) := inj

/-- In OFB, the cipher of an IV is the second input block under that IV, so it is unfit as another IV. -/
theorem OFB_reuse_nonceIV [NeZero b] {n' u' : ℕ} (P : Blocks b n u) (P' : Blocks b n' u') (i : ℕ) (hi hi') :
    P'.toBits[i]'hi' = ((OFB_Encryption CIPH_K (nonceIV CIPH_K IV) P').toBits[i] ^^
      ((OFB_Encryption CIPH_K IV P).toBits[i + 1 * b]'hi ^^ P.toBits[i + 1 * b])) := OFB_reuse _ _ P P' 1 i hi hi'

/-! ## Appendix D

`C'`, `IV'` and `T'` are the received values, and `X ^^^ X'` has its ones at the positions of the errors. -/

section
variable {C C' : Vector (Block b) n} (h : 1 ≤ n) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ n)

/-- A block is decrypted correctly exactly if it has no error, whatever the other blocks are. -/
theorem ECB_error (inj : Function.Injective CIPH_K_inv) :
    (ECB_Decryption CIPH_K_inv C)⟦j⟧ = (ECB_Decryption CIPH_K_inv C')⟦j⟧ ↔ C⟦j⟧ = C'⟦j⟧ := by
  simp [ECB_Decryption, inj.eq_iff]

/-- A block without error inherits exactly the errors of the block before it, or of the IV. -/
theorem CBC_error_previous (IV' : Block b) (e : C⟦j⟧ = C'⟦j⟧) :
    (CBC_Decryption CIPH_K_inv IV C)⟦j⟧ ^^^ (CBC_Decryption CIPH_K_inv IV' C')⟦j⟧ =
      previous IV C j ^^^ previous IV' C' j := by
  simp only [term_CBC_Decryption, e, xor_comm (CIPH_K_inv _), xor_cancel]

/-- A block with an error after one without is decrypted incorrectly. -/
theorem CBC_error (inj : Function.Injective CIPH_K_inv) (e : previous IV C j = previous IV C' j) :
    (CBC_Decryption CIPH_K_inv IV C)⟦j⟧ = (CBC_Decryption CIPH_K_inv IV C')⟦j⟧ ↔ C⟦j⟧ = C'⟦j⟧ := by
  simp only [term_CBC_Decryption, e, ← inj.eq_iff (a := term C ..)]
  exact ⟨fun e => by simpa using congrArg (· ^^^ previous IV C' j) e, fun e => by rw [e]⟩
end

section
variable [NeZero s] {C C' : Vector (Vector Bool s) n} (h : 1 ≤ n ∧ 1 ≤ s ∧ s ≤ b) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ n)

/-- If the `⌈b/s⌉` segments before `C#_j` have no error, the decryption of `C#_j` has exactly the errors of `C#_j`. -/
theorem CFB_error (e : ∀ i hi, j ≤ i + ceilDiv b s → i < j → term C i hi = term C' i hi) :
    (CFB_Decryption CIPH_K IV C)⟦j⟧ ^^^ (CFB_Decryption CIPH_K IV C')⟦j⟧ = C⟦j⟧ ^^^ C'⟦j⟧ := by
  simp only [term_CFB_Decryption, window_congr j hj (fun _ _ _ => rfl) e, xor_cancel]

/-- Errors in the `i` most significant bits of the IV affect no segment after the first `⌈i/s⌉`. -/
theorem CFB_error_IV (IV' : Block b) (i : ℕ) (e : ∀ k (hk : k < b), i ≤ k → IV[k] = IV'[k]) (lt : ceilDiv i s < j) :
    (CFB_Decryption CIPH_K IV C)⟦j⟧ = (CFB_Decryption CIPH_K IV' C)⟦j⟧ := by
  have := le_ceilDiv_mul i s
  have := Nat.mul_le_mul_right s (show ceilDiv i s ≤ j - 1 by omega)
  simp only [term_CFB_Decryption, window_congr (C := C) j hj (fun k hk _ => e k hk (by omega)) fun _ _ _ _ => rfl]

omit h in
/-- An error in the `i`th most significant bit of the IV is in exactly the first `⌈i/s⌉` input blocks. -/
theorem window_error_IV (IV' : Block b) (i : ℕ) (hi : 1 ≤ i ∧ i ≤ b)
    (only : ∀ k (hk : k < b), IV[k] ≠ IV'[k] ↔ k = i - 1) : window IV C j ≠ window IV' C j ↔ j ≤ ceilDiv i s := by
  have pos := NeZero.pos s
  have : j ≤ ceilDiv i s ↔ (j - 1) * s ≤ i - 1 := by
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [ceilDiv, Nat.le_div_iff_mul_le pos, Nat.succ_mul, Nat.add_sub_cancel]; omega
  rw [this]
  refine ⟨fun ne => not_lt.1 fun lt => ne (window_congr j hj (fun k hk le => ?_) fun _ _ _ _ => rfl), fun le e => ?_⟩
  · exact not_not.1 fun ne => by have := (only k hk).1 ne; omega
  · have := congrArg (·[i - 1 - (j - 1) * s]'(by omega)) e
    simp only [window, Vector.getElem_ofFn, show (j - 1) * s + (i - 1 - (j - 1) * s) = i - 1 by omega] at this
    rw [Vector.getElem_append_left (by omega), Vector.getElem_append_left (by omega)] at this
    exact (only _ (by omega)).2 rfl this

omit h in
/-- An error in bit `t` of `C#_k`, counted from 0, is in the next `⌊(b + t) / s⌋` input blocks. These are `⌈b/s⌉`
for the last bit of the segment and `⌊b/s⌋` for the first. -/
theorem window_error (k t : ℕ) (hk : 1 ≤ k ∧ k ≤ n) (ht : t < s)
    (only : ∀ i hi r (hr : r < s), (term C i hi)[r] ≠ (term C' i hi)[r] ↔ i = k ∧ r = t) :
    window IV C j ≠ window IV C' j ↔ k < j ∧ j ≤ k + (b + t) / s := by
  have pos := NeZero.pos s
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have bit (x : ℕ) (hx : x < b + n * s) : (IV ++ C.flatten)[x] ≠ (IV ++ C'.flatten)[x] ↔ x = b + (k * s + t) := by
    simp only [Vector.getElem_append, Vector.getElem_flatten]
    split
    · simp; omega
    · have lt : (x - b) / s < n := (Nat.div_lt_iff_lt_mul pos).2 (by omega)
      refine (only ((x - b) / s + 1) ⟨Nat.succ_pos _, lt⟩ _ (Nat.mod_lt _ pos)).trans ⟨fun ⟨e₁, e₂⟩ => ?_, fun e => ?_⟩
      · have := Nat.div_add_mod' (x - b) s
        rw [show (x - b) / s = k by omega, e₂] at this; omega
      · rw [show x - b = t + k * s by omega]
        simp [Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]
  have : k + 1 < j + 1 ∧ j + 1 ≤ k + 1 + (b + t) / s ↔ ∃ i < b, j * s + i = b + (k * s + t) := by
    have le : j + 1 ≤ k + 1 + (b + t) / s ↔ j * s ≤ b + (k * s + t) := by
      rw [← Nat.le_div_iff_mul_le pos, show b + (k * s + t) = b + t + k * s by omega, Nat.add_mul_div_right _ _ pos]; omega
    have lt : k + 1 < j + 1 ↔ k * s + t < j * s := by
      rw [← Nat.div_lt_iff_lt_mul pos, Nat.add_comm (k * s), Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt ht]; omega
    rw [le, lt]
    exact ⟨fun h => ⟨b + (k * s + t) - j * s, by omega, by omega⟩, fun ⟨i, hi, e⟩ => by omega⟩
  simp only [this, ne_eq, Vector.ext_iff, not_forall, window, Vector.getElem_ofFn, Nat.add_sub_cancel]
  exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, (bit ..).1 e⟩, fun ⟨i, hi, e⟩ => ⟨i, hi, (bit ..).2 e⟩⟩
end

/-- With `s = b`, a block without error is decrypted correctly exactly if the block before it, or the IV, has none. -/
theorem CFB_error_complete (inj : Function.Injective CIPH_K) (IV' : Block b) {C C' : Vector (Block b) n} (h) (j : ℕ)
    (hj : 1 ≤ j ∧ j ≤ n) (e : C⟦j⟧ = C'⟦j⟧) :
    (CFB_Decryption CIPH_K IV C h)⟦j⟧ = (CFB_Decryption CIPH_K IV' C' h)⟦j⟧ ↔ previous IV C j = previous IV' C' j := by
  have whole (X : Block b) (h) : MSB b X h = X := by ext; simp
  have before (IV : Block b) (C : Vector (Block b) n) : window IV C j = previous IV C j := by
    unfold previous; split
    next e => cases e; exact window_one ..
    next => rw [window_succ _ _ le_rfl j (by omega)]; ext; simp
  simp only [term_CFB_Decryption, e, whole, before, xor_comm (term C' ..), ← inj.eq_iff (a := previous ..)]
  exact ⟨fun e => by simpa using congrArg (fun X : Block b => X ^^^ C'⟦j⟧) e, fun e => by rw [e]⟩

/-- In 1-bit CFB, after a bit is inserted at position `k`, the bits from position `k + b + 1` on are decrypted
correctly. Read from `C'` to `C`, this is the deletion of the bit at position `k`. -/
theorem CFB_synchronization {C : Vector (Vector Bool 1) n} {C' : Vector (Vector Bool 1) (n + 1)} (h h') (k : ℕ)
    (hk : 1 ≤ k) (e : ∀ i hi hi', k ≤ i → term C i hi = term C' (i + 1) hi') (j hj hj') (le : k + b + 1 ≤ j + 1) :
    term (CFB_Decryption CIPH_K IV C h) j hj = term (CFB_Decryption CIPH_K IV C' h') (j + 1) hj' := by
  have : window IV C j = window IV C' (j + 1) := by
    ext i hi
    have := e (j + i - b) (by omega) (by omega) (by omega)
    simp only [term, Nat.add_sub_cancel] at this
    simp only [window, Vector.getElem_ofFn, Nat.mul_one, Nat.add_sub_cancel]
    rw [Vector.getElem_append_right _ (by omega), Vector.getElem_append_right _ (by omega)]
    simp only [Vector.getElem_flatten, Nat.div_one, Nat.mod_one, ← this]
    congr 2; omega
  simp only [term_CFB_Decryption, this, e j hj hj' (by omega)]

/-- The decryption has exactly the errors of the ciphertext. -/
theorem CTR_error [NeZero b] (T : Vector (Block b) n) (C C' : Blocks b n u) :
    (CTR_Decryption CIPH_K T C).toBits ^^^ (CTR_Decryption CIPH_K T C').toBits = C.toBits ^^^ C'.toBits := by
  ext i hi
  have hT := index_div_lt C hi
  simp only [CTR_Decryption_eq, getElem_xor, getElem_CTR_Encryption _ _ _ _ _ hT]
  cases (CIPH_K T[i / b])[i % b]'(Nat.mod_lt _ (NeZero.pos b)) <;> simp

theorem OFB_error [NeZero b] (C C' : Blocks b n u) :
    (OFB_Decryption CIPH_K IV C).toBits ^^^ (OFB_Decryption CIPH_K IV C').toBits = C.toBits ^^^ C'.toBits := by
  simpa only [OFB_Decryption_eq, OFB_eq_CTR, CTR_Decryption_eq] using CTR_error CIPH_K (counters CIPH_K IV n C.sizes.1) C C'

/-- An error in a counter block affects no other block. -/
theorem CTR_error_counter [NeZero b] (T T' : Vector (Block b) n) (C : Blocks b n u) (i : ℕ) (hi) (hT : i / b < n)
    (e : T[i / b] = T'[i / b]) :
    (CTR_Decryption CIPH_K T C).toBits[i]'hi = (CTR_Decryption CIPH_K T' C).toBits[i] := by
  simp only [CTR_Decryption_eq, getElem_CTR_Encryption _ _ _ _ _ hT, e]

/-- A complete block is decrypted correctly exactly if its counter block has no error. -/
theorem CTR_error_counter_iff (inj : Function.Injective CIPH_K) (T T' : Vector (Block b) n) (C : Blocks b n u) (j : ℕ)
    (h : 1 ≤ j ∧ j ≤ n - 1) :
    (CTR_Decryption CIPH_K T C).complete⟦j⟧ = (CTR_Decryption CIPH_K T' C).complete⟦j⟧ ↔ T⟦j⟧ = T'⟦j⟧ := by
  simp only [CTR_Decryption, term_sequence, xor_comm (term C.complete ..), ← inj.eq_iff (a := term T j _)]
  exact ⟨fun e => by simpa using congrArg (fun X : Block b => X ^^^ term C.complete j h) e, fun e => by rw [e]⟩

/-- An error in the IV affects every complete block. -/
theorem OFB_error_IV (inj : Function.Injective CIPH_K) (IV' : Block b) (C : Blocks b n u) (j : ℕ)
    (h : 1 ≤ j ∧ j ≤ n - 1) :
    (OFB_Decryption CIPH_K IV C).complete⟦j⟧ = (OFB_Decryption CIPH_K IV' C).complete⟦j⟧ ↔ IV = IV' := by
  simp only [OFB_Decryption_eq, OFB_eq_CTR, ← CTR_Decryption_eq, CTR_error_counter_iff _ inj _ _ _ j h, term_counters]
  induction j - 1 with
  | zero => rfl
  | succ k ih => exact inj.eq_iff.trans ih

end Standards.Sp80038a
