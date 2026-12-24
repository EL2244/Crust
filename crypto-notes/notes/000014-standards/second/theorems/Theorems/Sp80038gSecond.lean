import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.ZMod.Basic
import Standards.Modes.Lemmas
import Standards.Sp80038a.Lemmas
import Standards.Sp80038gSecond

/-! # SP 800-38G, second text: the definitions as mathematics, and in the words of the steps -/
namespace Standards.Sp80038gSecond
variable {radix m n s t : Nat}

/-! ## 4.1 and 4.2 Numbers and strings -/

theorem Order.place_place (o : Order) (j : Fin m) : o.place (o.place j) = j := by cases o <;> simp [place]

/-- Positional notation is Mathlib's, after the numerals are put in increasing order. -/
theorem Order.number_eq (o : Order) (X : Numerals radix m) :
    o.number X = finFunctionFinEquiv fun e => X[o.place e] := by
  ext; simp [number, List.sum_ofFn]

theorem Order.numerals_eq [NeZero radix] (o : Order) (x : Fin (radix ^ m)) :
    o.numerals m x = .ofFn fun j => finFunctionFinEquiv.symm x (o.place j) := by
  ext; simp [numerals, finFunctionFinEquiv_symm_apply_val]

/-- The strings of `m` numerals correspond to the numbers below `radix^m`. -/
def Order.equiv [NeZero radix] (o : Order) (m : Nat) : Numerals radix m ≃ Fin (radix ^ m) where
  toFun := o.number
  invFun := o.numerals m
  left_inv X := by ext1; simp [number_eq, numerals_eq, place_place]
  right_inv x := by simp [number_eq, numerals_eq, place_place]

theorem Order.numerals_number [NeZero radix] (o : Order) (X : Numerals radix m) : o.numerals m (o.number X) = X :=
  (o.equiv m).left_inv X

theorem Order.number_numerals [NeZero radix] (o : Order) (x : Fin (radix ^ m)) : o.number (o.numerals m x) = x :=
  (o.equiv m).right_inv x

theorem card_numerals [NeZero radix] : Nat.card (Numerals radix m) = radix ^ m := by
  simpa using Nat.card_congr (Order.decreasing.equiv (radix := radix) m)

/-- `x mod m` is `x - m⌊x/m⌋`. -/
theorem mod_eq (x : Int) (m : Nat) [NeZero m] : ((x mod m).val : ℝ) = x - m * ⌊(x / m : ℝ)⌋ := by
  have : ((x % m).toNat : Int) = x - m * (x / m) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne m)), Int.emod_def]
  rw [Int.floor_div_natCast, Int.floor_intCast, val_mod]; exact_mod_cast this

/-! ## 4.6 The steps of Algorithms 1 to 6 -/

theorem increasing_number (X : Numerals radix m) : Order.increasing.number X = NUM_radix (REV X) := by
  simp [NUM_radix, REV, Order.number_eq, Order.place, Fin.rev, Nat.sub_sub, Nat.add_comm 1]
  ext e; congr 2; omega

theorem increasing_numerals [NeZero radix] (x : Fin (radix ^ m)) : Order.increasing.numerals m x = REV (STR m x) := by
  ext j hj; simp [STR, REV, Order.numerals, Order.place]; congr 3; omega

theorem increasing_number_eq (X : Numerals radix m) :
    (Order.increasing.number X).val = X.toList.foldr (fun c x => x * radix + c.val) 0 := by
  obtain ⟨⟨X⟩, rfl⟩ := X
  induction X with
  | nil => simp [Order.number]
  | cons c X ih =>
    simp [Order.number, Order.place, pow_succ, ← mul_assoc, List.sum_ofFn] at ih ⊢
    rw [← ih, add_comm, Finset.sum_mul]

/-- Algorithm 1. -/
theorem NUM_radix_eq (X : Numerals radix m) :
    (NUM_radix X).val = X.toList.foldl (fun x c => x * radix + c.val) 0 := by
  have := increasing_number_eq (REV X)
  rwa [increasing_number, REV, REV, Vector.reverse_reverse, Vector.toList_reverse, List.foldr_reverse] at this

theorem NUM_eq_bytes (X : Vector Byte s) : (NUM X).val = natOfBytesBE X := by
  refine (NUM_radix_eq _).trans ?_
  simp [natOfBytesBE, natOfBytesLE, Vector.foldl_map, add_comm, mul_comm]

/-- Algorithm 2. -/
theorem NUM_eq (X : Vector Byte s) :
    (NUM X).val = (bitsOfBytesMsb X).foldl (fun x c => 2 * x + c.toNat) 0 := by
  simp [NUM_eq_bytes, ← natOfBitsMsb_bitsOfBytesMsb, natOfBitsMsb, natOfBitsLsb, add_comm]

/-- Algorithm 3: after `i - 1` turns `x` has been divided by `radix` as many times. -/
theorem STR_eq [NeZero radix] (x : Fin (radix ^ m)) (i : Nat) (h : 1 ≤ i ∧ i ≤ m) :
    ((STR m x)[m + 1 - i - 1]).val = (· / radix)^[i - 1] x.val % radix := by
  have (k x : Nat) : (· / radix)^[k] x = x / radix ^ k := by
    induction k generalizing x <;> simp [*, Nat.div_div_eq_div_mul, pow_succ']
  simp [STR, Order.numerals, Order.place, this]; congr 3; omega

theorem bytes_eq (x : Fin (256 ^ s)) : Order.decreasing.bytes s x = bytesBE (.ofNat (8 * s) x.val) := by
  ext1 j hj
  simp [Order.bytes, Order.numerals, Order.place, bytesBE, bytesLE, BitVec.extractLsb', Nat.shiftRight_eq_div_pow,
    pow_mul, Nat.mod_eq_of_lt x.isLt, Nat.sub_sub, Nat.add_comm 1]
  rfl

/-- `[x]^s` is `STR^(8s)_2(x)`. -/
theorem bits_bytes (x : Fin (256 ^ s)) :
    bitsOfBytesMsb (Order.decreasing.bytes s x) =
      (STR (8 * s) (x.cast (by rw [pow_mul]; rfl))).toList.map fun c : Fin 2 => c == 1 := by
  rw [bytes_eq, bitsOfBytesMsb_bytesBE]
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have : x.val % 2 ^ (8 * s) = x.val := Nat.mod_eq_of_lt (by rw [pow_mul]; exact x.isLt)
  simp [STR, Order.numerals, Order.place, Nat.sub_sub, Nat.add_comm 1, BitVec.getElem_eq_testBit_toNat,
    this, Nat.testBit_eq_decide_div_mod_eq, beq_eq_decide, Fin.ext_iff]

theorem increasing_ofBytes (X : Vector Byte s) : Order.increasing.ofBytes X = NUM (REVB X) := by
  simp [Order.ofBytes, increasing_number, NUM, REVB, REV, NUM_radix]

theorem increasing_bytes (x : Fin (256 ^ s)) : Order.increasing.bytes s x = REVB (Order.decreasing.bytes s x) := by
  simp [Order.bytes, increasing_numerals, REVB, REV, STR]

/-- Algorithm 4, where position `i` of the text is index `i - 1`. -/
theorem REV_eq (X : Numerals radix m) (i : Nat) (h : 1 ≤ i ∧ i ≤ m) : (REV X)[i - 1] = X[m + 1 - i - 1] := by
  simp [REV]; congr 1; omega

/-- Algorithm 5. -/
theorem REVB_eq (X : Vector Byte s) (i j : Nat) (hi : i < s) (hj : 1 ≤ j ∧ j ≤ 8) :
    (bitsOfBytesMsb (REVB X))[8 * i + j - 1]'(by simp; omega) =
      (bitsOfBytesMsb X)[8 * (s - 1 - i) + j - 1]'(by simp; omega) := by
  simp only [getElem_bitsOfBytesMsb, REVB, Vector.getElem_toList, Vector.getElem_reverse]
  congr 1 <;> [congr 1; skip] <;> omega

/-- Algorithm 6: the recurrence of step 3. -/
theorem PRF_eq (CIPH_K : Block → Block) (X : List Block) (X_j : Block) :
    PRF CIPH_K [] = .replicate 16 0 ∧ PRF CIPH_K (X ++ [X_j]) = CIPH_K (PRF CIPH_K X ^^^ X_j) := by
  simp [PRF]

theorem getElem_xor_bytes (X Y : Vector Byte s) (j : Nat) (h : j < s) : (X ^^^ Y)[j] = X[j] ^^^ Y[j] :=
  Vector.getElem_zipWith ..

/-- 4.6: `PRF` gives the last block of CBC encryption with the IV `0^128`. -/
theorem PRF_eq_CBC (CIPH_K : Block → Block) (X : Vector Block m) (h : 1 ≤ m) :
    bitsOfBytesMsb (PRF CIPH_K X) = (Sp80038a.term (Sp80038a.CBC_Encryption (onBits CIPH_K) (zeros 128)
      (X.map fun x : Block => first 128 (bitsOfBytesMsb x)) h) m).toList := by
  have xor (a c : Block) (A : Vector Bool 128) (e : A.toList = bitsOfBytesMsb a) :
      (first 128 (bitsOfBytesMsb c) ^^^ A).toList = bitsOfBytesMsb (a ^^^ c) := by
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    have : A[k]'(by simpa using hk) = _ := List.getElem_of_eq e (by simpa using hk)
    simp [this, getElem_bitsOfBytesMsb, getElem_xor_bytes]
    exact Bool.xor_comm ..
  suffices ∀ j (hj : j + 1 ≤ m), bitsOfBytesMsb (PRF CIPH_K (X.toList.take (j + 1))) = (Sp80038a.term
      (Sp80038a.CBC_Encryption (onBits CIPH_K) (zeros 128)
        (X.map fun x : Block => first 128 (bitsOfBytesMsb x)) h) (j + 1)).toList by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    simpa [List.take_of_length_le] using this j le_rfl
  intro j hj
  induction j with
  | zero =>
    rw [Sp80038a.term_CBC_Encryption, List.take_succ_eq_append_getElem (by simpa), (PRF_eq ..).2]
    simp only [Sp80038a.term, Vector.getElem_map]
    exact (bitsOfBytesMsb_onBits (n := 16) _ _ _ (xor _ _ _ (by simp [Sp80038a.previous, PRF]; decide +kernel))).symm
  | succ j ih =>
    rw [Sp80038a.term_CBC_Encryption, List.take_succ_eq_append_getElem (by simpa), (PRF_eq ..).2]
    simp only [Sp80038a.term, Vector.getElem_map] at ih ⊢
    exact (bitsOfBytesMsb_onBits (n := 16) _ _ _ (xor _ _ _ (by
      simpa [Sp80038a.previous, Sp80038a.term] using (ih (by omega)).symm))).symm

/-! ## 4.4 and 4.5 The Feistel structure -/

namespace Feistel
variable [NeZero radix] (S : Feistel radix n)

/-- One round of Figure 1, in either direction: `A_(i+1) = B_i` and `B_(i+1) = A_i + F(B_i)` as residues. -/
def Round (i : Nat) (h : i < S.rounds) (x : S.State i) (x' : S.State (i + 1)) : Prop :=
  x'.A = x.B ∧ (x'.B.val : ZMod (radix ^ S.len i)) = x.A.val + S.output i h x.B

/-- `X` is the top row and `Y` the bottom row of Figure 1. -/
def Linked (X Y : Numerals radix n) : Prop :=
  ∃ x : (i : Nat) → i ≤ S.rounds → S.State i,
    S.join (x 0 (by omega)) = X ∧ S.join (x _ le_rfl) = Y ∧ ∀ i h, S.Round i h (x i h.le) (x (i + 1) h)

omit [NeZero radix] in
theorem len_add_two (i : Nat) : S.len (i + 2) = S.len i := by simp [len]

theorem join_split (i : Nat) (X : Numerals radix n) : S.join (S.split i X) = X := by
  ext1 j hj; simp [join, split, Order.numerals_number, Vector.getElem_append]
  split <;> congr; omega

theorem split_join {i : Nat} (x : S.State i) : S.split i (S.join x) = x := by
  simp [join, split, Order.number_numerals]

theorem round_iff_forward {i : Nat} (h : i < S.rounds) (x : S.State i) (x' : S.State (i + 1)) :
    S.Round i h x x' ↔ x' = ⟨x.B, (x.A.val + S.output i h x.B) mod radix ^ S.len (i + 2)⟩ := by
  obtain ⟨A', B'⟩ := x'
  have := B'.isLt
  simp only [Round, State.mk.injEq, Fin.ext_iff (a := B'), val_mod, len_add_two] at *
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt this]
  norm_cast

theorem round_iff_backward {i : Nat} (h : i < S.rounds) (x : S.State i) (x' : S.State (i + 1)) :
    S.Round i h x x' ↔ x = ⟨(x'.B.val - S.output i h x'.A) mod radix ^ S.len i, x'.A⟩ := by
  obtain ⟨A, B⟩ := x
  obtain ⟨A', B'⟩ := x'
  have key (y : Nat) : (B'.val : ZMod (radix ^ S.len i)) = A.val + y ↔
      A.val = ((B'.val - y : Int) % (radix ^ S.len i : Nat)).toNat := by
    have : ((B'.val - y : Int) % (radix ^ S.len i : Nat)) ≥ 0 := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne _)
    rw [← sub_eq_iff_eq_add, eq_comm, ← Int.cast_natCast A.val, ← Int.cast_natCast B'.val, ← Int.cast_natCast y,
      ← Int.cast_sub, ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt (by omega) (by exact_mod_cast A.isLt)]
    omega
  simp only [Round, State.mk.injEq, Fin.ext_iff (a := A), val_mod]
  exact ⟨fun ⟨e, r⟩ => ⟨(key _).1 (e ▸ r), e.symm⟩, fun ⟨r, e⟩ => ⟨e.symm, (key _).2 (e ▸ r)⟩⟩

theorem backward_eq {x : (i : Nat) → i ≤ S.rounds → S.State i} (r : ∀ i h, S.Round i h (x i h.le) (x (i + 1) h))
    (i : Nat) (h) : S.backward i h (x i h) = x 0 (by omega) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [backward, ← (S.round_iff_backward ..).1 (r i h), ih]

theorem forward_eq {x : (i : Nat) → i ≤ S.rounds → S.State i} (r : ∀ i h, S.Round i h (x i h.le) (x (i + 1) h))
    (i : Nat) (h) : S.forward (x 0 (by omega)) i h = x i h := by
  induction i with
  | zero => rfl
  | succ i ih => rw [forward, ih, (S.round_iff_forward ..).1 (r i h)]

theorem encrypt_iff (X Y : Numerals radix n) : S.encrypt X = Y ↔ S.Linked X Y := by
  constructor
  · rintro rfl
    exact ⟨S.forward (S.split 0 X), S.join_split .., rfl, fun i h => (S.round_iff_forward ..).2 rfl⟩
  · rintro ⟨x, rfl, rfl, r⟩
    rw [encrypt, split_join, S.forward_eq r]

/-- 4.4. -/
theorem decrypt_encrypt (X : Numerals radix n) : S.decrypt (S.encrypt X) = X := by
  obtain ⟨x, hX, hY, r⟩ := (S.encrypt_iff X _).1 rfl
  rw [← hY, decrypt, split_join, S.backward_eq r, hX]

theorem encrypt_decrypt (X : Numerals radix n) : S.encrypt (S.decrypt X) = X :=
  have := Finite.of_equiv _ (S.order.equiv (radix := radix) n).symm
  Function.rightInverse_of_injective_of_leftInverse
    (Finite.injective_iff_surjective.2 (Function.LeftInverse.surjective S.decrypt_encrypt)) S.decrypt_encrypt X

theorem decrypt_iff (X Y : Numerals radix n) : S.decrypt Y = X ↔ S.Linked X Y := by
  rw [← encrypt_iff]
  exact ⟨fun e => e ▸ S.encrypt_decrypt Y, fun e => e ▸ S.decrypt_encrypt X⟩

end Feistel

/-! ## 5 The fields as strings of bytes -/

/-- `[x]^s`. -/
def octets (x s : Nat) (h : x < 256 ^ s := by omega) : Bytes := Order.decreasing.bytes s ⟨x, h⟩

@[simp] theorem length_octets (x s h) : (octets x s h).length = s := by simp [octets]

@[simp] theorem natOfBytesBE_octets (x s h) : natOfBytesBE (octets x s h) = x := by
  rw [octets, ← NUM_eq_bytes]
  simp [NUM, Order.ofBytes, Order.bytes, Vector.map_map, Function.comp_def, Order.number_numerals]

theorem eq_octets {X : Bytes} {x : Nat} (h) (hs : X.length = s) (e : natOfBytesBE X = x) : X = octets x s h := by
  subst hs e
  have : NUM ⟨X.toArray, rfl⟩ = ⟨natOfBytesBE X, h⟩ := Fin.ext (NUM_eq_bytes _)
  rw [octets, ← this]
  simp [NUM, Order.ofBytes, Order.bytes, Order.numerals_number, Function.comp_def]

theorem natOfBytesBE_append (X Y : Bytes) :
    natOfBytesBE (X ++ Y) = natOfBytesBE X * 256 ^ Y.length + natOfBytesBE Y := by
  induction Y using List.reverseRecOn with
  | nil => simp [natOfBytesBE, natOfBytesLE]
  | append_singleton Y c ih => simp [natOfBytesBE, natOfBytesLE, pow_succ] at ih ⊢; rw [ih]; ring

theorem natOfBytesBE_lt (X : Bytes) : natOfBytesBE X < 256 ^ X.length :=
  NUM_eq_bytes ⟨X.toArray, rfl⟩ ▸ Fin.isLt _

theorem natOfBytesBE_take (X : Bytes) (d : Nat) : natOfBytesBE (X.take d) = natOfBytesBE X / 256 ^ (X.length - d) := by
  have := natOfBytesBE_lt (X.drop d)
  conv_rhs => rw [← List.take_append_drop d X, natOfBytesBE_append]
  simp at this ⊢
  rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt this, zero_add]

theorem natOfBytesBE_blocks (X : Vector (Vector Byte s) m) :
    natOfBytesBE (X.toList.flatMap (·.toList)) = (NUM_radix (X.map NUM)).val := by
  rw [NUM_radix_eq, Vector.toList_map]
  induction X.toList using List.reverseRecOn with
  | nil => rfl
  | append_singleton Y c ih => simp [natOfBytesBE_append, ih, NUM_eq_bytes]

theorem natOfBytesBE_zeros (s : Nat) : natOfBytesBE (List.replicate s 0) = 0 := by
  induction s <;> simp_all [natOfBytesBE, natOfBytesLE, List.replicate_succ]

namespace FF1

/-- Step 3. -/
theorem b_eq {v : Nat} (hr : 2 ≤ radix) (hv : 1 ≤ v) : b radix v = ⌈(⌈v * Real.logb 2 radix⌉₊ / 8 : ℝ)⌉₊ := by
  have two : 2 ≤ radix ^ v := hr.trans (Nat.le_self_pow (by omega) _)
  have bits : ⌈v * Real.logb 2 radix⌉₊ = (radix ^ v - 1).log2 + 1 := by
    rw [← Real.logb_pow, ← Nat.cast_pow, ← Nat.cast_ofNat, Real.natCeil_logb_natCast]
    have := Nat.lt_log2_self (n := radix ^ v - 1)
    have := Nat.log2_self_le (n := radix ^ v - 1) (by omega)
    exact le_antisymm (Nat.clog_le_of_le_pow (by omega)) ((Nat.lt_clog_iff_pow_lt (by decide)).2 (by omega))
  rw [bits, b, eq_comm, Nat.ceil_eq_iff (by omega), lt_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
  norm_cast; omega

/-- Step 4. -/
theorem d_eq (b : Nat) : d b = 4 * ceilDiv b 4 + 4 := by unfold d ceilDiv; omega

/-- Step 5. -/
theorem P_eq (h) : (P radix n t h).toList = octets 1 1 ++ octets 2 1 ++ octets 1 1 ++ octets radix 3 ++ octets 10 1
    ++ octets (n / 2 % 256) 1 ++ octets n 4 ++ octets t 4 :=
  (eq_octets _ (by simp) (by simp [natOfBytesBE_append]; omega)).symm

/-- Step 6i. -/
theorem Q_eq (T : Vector Byte t) (b : Nat) (i : Fin 256) (x : Fin (256 ^ b)) :
    (Q T b i x).toList.flatMap (·.toList) =
      T.toList ++ List.replicate ((-t - b - 1) mod 16) 0 ++ octets i 1 ++ octets x b := by
  have pad : ((-t - b - 1) mod 16).val + (1 + b) = 16 * ceilDiv (t + 1 + b) 16 - t := by
    simp [ceilDiv]; omega
  have := le_ceilDiv_mul (t + 1 + b) 16
  have h := fields_lt this (NUM T).isLt i.isLt x.isLt
  rw [← pow_mul] at h
  refine (eq_octets h (by simp [mul_comm]) ?_).trans (eq_octets h (by simp at pad ⊢; omega) ?_).symm
  · simp [natOfBytesBE_blocks, Q, NUM, NUM_radix, STR, Order.ofBytes, Order.bytes, Function.comp_def,
      Order.number_numerals]
  · simp only [natOfBytesBE_append, ← pad, NUM_eq_bytes, natOfBytesBE_zeros, natOfBytesBE_octets, length_octets,
      List.length_replicate]
    ring

/-- Steps 6iii and 6iv, for `⌈d/16⌉` blocks or more. -/
theorem y_eq (CIPH_K : Block → Block) (R : Block) (d : Nat) (h) (blocks : List Block)
    (enough : ceilDiv d 16 ≤ blocks.length) (each : ∀ j (hj : j < ceilDiv d 16), blocks[j] =
      if j = 0 then R else CIPH_K (R ^^^ Order.decreasing.bytes 16 ⟨j, by omega⟩)) :
    y CIPH_K R d h = natOfBytesBE ((blocks.flatMap (·.toList)).take d) := by
  have := le_ceilDiv_mul d 16
  rw [← List.take_append_drop (ceilDiv d 16) blocks, List.flatMap_append,
    List.take_append_of_le_length (by simp [enough]; omega), natOfBytesBE_take, y, ← natOfBytesBE_blocks]
  congr 3
  · exact List.ext_getElem (by simp [enough]) fun j hj _ => by simp at hj; simp [each j hj, Fin.castLE]
  · simp [enough, mul_comm]

variable (CIPH_K : Block → Block) (p : Parameters) (T : Vector Byte t) (X : Numerals p.radix n) (h : p.Accepts n t)

/-- 4.4. -/
theorem Decrypt_Encrypt : Decrypt CIPH_K p T (Encrypt CIPH_K p T X h) h = X := Feistel.decrypt_encrypt ..
theorem Encrypt_Decrypt : Encrypt CIPH_K p T (Decrypt CIPH_K p T X h) h = X := Feistel.encrypt_decrypt ..

end FF1

namespace FF3

/-- The limit on `maxlen`. -/
theorem short_iff {maxlen : Nat} (hr : 2 ≤ radix) :
    radix ^ ceilDiv maxlen 2 ≤ 2 ^ 96 ↔ maxlen ≤ 2 * ⌊Real.logb radix (2 ^ 96)⌋₊ := by
  rw [show (2 : ℝ) ^ 96 = (2 ^ 96 : Nat) by norm_num, Real.natFloor_logb_natCast,
    ← Nat.le_log_iff_pow_le hr (by decide), ceilDiv]
  omega

/-- Steps 3 and 4i. -/
theorem W_eq (T : Vector Byte 8) (i : Nat) :
    (W T i).val = natOfBytesBE (if i % 2 = 0 then T.toList.drop 4 else T.toList.take 4) := by
  have := natOfBytesBE_append (T.toList.take 4) (T.toList.drop 4)
  have := natOfBytesBE_lt (T.toList.drop 4)
  unfold W; split <;> simp [NUM_eq_bytes] at * <;> omega

/-- Step 4ii. -/
theorem P_eq (W i : Fin (2 ^ 32)) (x : Fin (2 ^ 96)) :
    (Order.decreasing.bytes 16 (P W i x)).toList =
      (Order.decreasing.bytes 4 W ^^^ Order.decreasing.bytes 4 i).toList ++ octets x 12 := by
  have : Order.decreasing.bytes 4 W ^^^ Order.decreasing.bytes 4 i =
      Order.decreasing.bytes 4 ⟨W ^^^ i, Nat.xor_lt_two_pow W.isLt i.isLt⟩ := by
    rw [bytes_eq, bytes_eq, bytes_eq, BitVec.ofNat_xor]
    ext1 j hj; simp only [getElem_xor_bytes, bytesBE, bytesLE, Vector.getElem_reverse, Vector.getElem_ofFn,
      BitVec.extractLsb'_xor]
  rw [this]
  exact (eq_octets _ (by simp) (by rw [natOfBytesBE_append]; congr 2 <;> simp; exact natOfBytesBE_octets ..)).symm

variable (CIPH : Vector Byte s → Block → Block) (K : Vector Byte s) (p : Parameters) (T : Vector Byte 8)
  (X : Numerals p.radix n) (h : p.Supports n)

/-- Steps 4iii and 4iv. -/
theorem y_eq (P : Fin (256 ^ 16)) : Order.increasing.ofBytes (CIPH (REVB K) (Order.increasing.bytes 16 P)) =
    NUM (REVB (CIPH (REVB K) (REVB (Order.decreasing.bytes 16 P)))) := by
  rw [increasing_ofBytes, increasing_bytes]

/-- 4.4. -/
theorem Decrypt_Encrypt : Decrypt CIPH K p T (Encrypt CIPH K p T X h) h = X := Feistel.decrypt_encrypt ..
theorem Encrypt_Decrypt : Encrypt CIPH K p T (Decrypt CIPH K p T X h) h = X := Feistel.encrypt_decrypt ..

end FF3
end Standards.Sp80038gSecond
