import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Size
import Standards.Basic.Lemmas
import Standards.Sp80056aSecond

/-! # SP 800-56A, second text: lengths, conversions and formats -/
namespace Standards.Sp80056aSecond
open Real Sp80056c

/-! ## 3.2 Logarithms -/

theorem ceilLog_eq_clog (b x : ℕ) (h : 2 ≤ b) : ceilLog b x h = Nat.clog b x := by
  fun_induction ceilLog b x h with
  | case1 x hx => rw [Nat.clog_of_right_le_one hx]
  | case2 x hx ih =>
    rw [ih, Nat.clog_of_two_le h (n := x) (by omega), show x + b - 1 = x - 1 + b by omega, Nat.add_div_right _ (by omega)]

theorem ceilLog_eq_ceil (b x : ℕ) (h : 2 ≤ b) : ceilLog b x h = ⌈logb b x⌉₊ := by
  rw [ceilLog_eq_clog, natCeil_logb_natCast]

theorem ceilLog_pow (k x : ℕ) [NeZero k] (h : 2 ≤ 2 ^ k) : ceilLog (2 ^ k) x h = ceilDiv (ceilLog 2 x) k := by
  refine eq_of_forall_ge_iff fun y => ?_
  rw [ceilLog_eq_clog, ceilLog_eq_clog, Nat.clog_le_iff_le_pow h, ← pow_mul, ← Nat.clog_le_iff_le_pow one_lt_two, mul_comm]
  exact ⟨ceilDiv_le, fun hy => (le_ceilDiv_mul _ k).trans (Nat.mul_le_mul_right k hy)⟩

/-- 5.7.2.1, step 1. -/
theorem w_eq (q : ℕ) : ceilLog 4 q = ⌈1 / 2 * logb 2 q⌉₊ := by
  rw [ceilLog_eq_ceil, logb, logb, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, log_pow]
  congr 1; push_cast; field_simp

/-- 5.7.2.2, step 2. -/
theorem half_f_eq (n : ℕ) : ceilLog 4 n = ceilDiv ⌈logb 2 n⌉₊ 2 := by
  simpa [ceilLog_eq_ceil] using ceilLog_pow 2 n le_add_self

/-- C.1 and C.2. -/
theorem byteLength_eq (p : ℕ) : byteLength p = ceilDiv ⌈logb 2 p⌉₊ 8 := by
  simpa [ceilLog_eq_ceil, byteLength] using ceilLog_pow 8 p (by omega)

theorem len_le_iff {x n : ℕ} : len x ≤ n ↔ x < 2 ^ n := by
  rw [len, ceilLog_eq_clog, Nat.clog_le_iff_le_pow one_lt_two, Nat.succ_le_iff]

/-- C.4: the binary length. -/
theorem len_isLeast (C : ℕ) : IsLeast {n | C < 2 ^ n} (len C) := ⟨len_le_iff.1 le_rfl, fun _ => len_le_iff.2⟩

theorem len_eq_log2 {x : ℕ} (h : x ≠ 0) : len x = x.log2 + 1 :=
  eq_of_forall_ge_iff fun _ => by rw [len_le_iff, Nat.succ_le_iff, Nat.log2_lt h]

theorem len_eq_floor {x : ℕ} (h : x ≠ 0) : len x = ⌊logb 2 x⌋₊ + 1 := by
  rw [len_eq_log2 h, Nat.log2_eq_log_two, ← natFloor_logb_natCast]; rfl

theorem T_eq (n : ℕ) (X : Bits) : T n X = X.take n := by
  unfold T; split
  · simp [first]
  · rw [List.take_of_length_le (by omega)]

theorem T_examples : T 2 [1, 0, 1, 1] = [1, 0] ∧ T 3 [1, 0, 1, 1] = [1, 0, 1] ∧ T 4 [1, 0, 1, 1] = [1, 0, 1, 1] ∧
    T 5 [1, 0, 1, 1] = [1, 0, 1, 1] := by decide

/-! ## Appendix C -/

theorem integerToBytes_eq (C n : ℕ) (h) : integerToBytes C n h = bytesBE (.ofNatLT C h) := by
  ext1 j hj
  simp [integerToBytes, bytesBE, bytesLE, BitVec.extractLsb', Nat.shiftRight_eq_div_pow, pow_mul, Nat.sub_sub, add_comm 1]
  rfl

/-- C.1: with `J (n + 1) = C` and `J i = ⌊J (i + 1) / 256⌋`, byte `i` is `J (i + 1) - 256 J i`. -/
theorem integerToBytes_steps {C n : ℕ} (h) (J : ℕ → ℕ) (top : J (n + 1) = C) (step : ∀ i ≤ n, J i = J (i + 1) / 256)
    (i : ℕ) (hi : 1 ≤ i ∧ i ≤ n) : ((integerToBytes C n h)[i - 1]).toNat = J (i + 1) - J i * 256 := by
  have all (k) (hk : k ≤ n) : J (n + 1 - k) = C / 256 ^ k := by
    induction k with
    | zero => simpa
    | succ k ih => rw [step _ (by omega), show n + 1 - (k + 1) + 1 = n + 1 - k by omega, ih (by omega), Nat.div_div_eq_div_mul, pow_succ]
  have := all (n - i) (by omega)
  rw [show n + 1 - (n - i) = i + 1 by omega] at this
  simp [integerToBytes, step i hi.2, this, show n - (i - 1 + 1) = n - i by omega]
  omega

theorem bitsToInteger_eq {n : ℕ} (b : Vector Bool n) : bitsToInteger b = natOfBitsMsb b := by
  obtain ⟨⟨b⟩, rfl⟩ := b
  induction b with
  | nil => rfl
  | cons x b ih =>
    simp [bitsToInteger, natOfBitsMsb, natOfBitsLsb_append, List.ofFn_succ] at ih ⊢
    simp [ih, natOfBitsLsb, add_comm]

/-- C.4, step 2. -/
theorem bitsToInteger_sum {n : ℕ} (b : Vector Bool n) :
    bitsToInteger b = ∑ i : Fin n, 2 ^ (n - (i + 1)) * b[i].toNat := by
  simp [bitsToInteger, List.sum_ofFn]

theorem bitsToInteger_bitsMsb {n : ℕ} (x : BitVec n) : bitsToInteger (bitsMsb x) = x.toNat := by
  simp [bitsToInteger_eq, natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]

theorem bitsToInteger_lt {n : ℕ} (b : Vector Bool n) : bitsToInteger b < 2 ^ n := by
  rw [← bitsMsb_ofNat_natOfBitsMsb b, bitsToInteger_bitsMsb]; exact BitVec.isLt _

/-- The bit strings of length `n` correspond to the integers in `[0, 2^n - 1]`. -/
def bitsEquiv (n : ℕ) : Vector Bool n ≃ Fin (2 ^ n) where
  toFun b := ⟨bitsToInteger b, bitsToInteger_lt b⟩
  invFun c := bitsMsb (.ofFin c)
  left_inv b := by
    refine Eq.trans (congrArg bitsMsb (BitVec.eq_of_toNat_eq ?_)) (bitsMsb_ofNat_natOfBitsMsb b)
    simp [← bitsToInteger_eq, Nat.mod_eq_of_lt (bitsToInteger_lt b)]
  right_inv c := Fin.ext (bitsToInteger_bitsMsb _)

section
variable {p m : ℕ} [NeZero p] {r : BitVec m} {odd}

/-- C.3. -/
theorem elementToInteger_prime (α : GF p) : (elementToInteger (K := .prime p) α).val = α.val := rfl

theorem elementToInteger_binary (α : GF2 m r) :
    (elementToInteger (K := .binary m r odd) α).val = bitsToInteger (bitsMsb α) := (bitsToInteger_bitsMsb α).symm

/-- C.2, step 2: zeros, and then the bits of `α`. -/
theorem elementToBytes_binary (α : GF2 m r) :
    bits (elementToBytes (elementToInteger (K := .binary m r odd) α)) =
      .replicate (8 * ceilDiv m 8 - m) 0 ++ (bitsMsb α).toList := by
  have n : byteLength (Fq.binary m r odd).q = ceilDiv m 8 := by
    refine (ceilLog_pow 8 _ (by omega)).trans ?_
    rw [ceilLog_eq_clog, Fq.q, Nat.clog_pow _ _ one_lt_two]
  have := le_ceilDiv_mul m 8
  rw [elementToBytes, integerToBytes_eq, bits, bitsOfBytesMsb_bytesBE]
  refine List.ext_getElem (by simp [n]; omega) fun i hi _ => ?_
  simp only [n, Vector.length_toList] at hi
  simp [bitsMsb, bitsLsb, n, List.getElem_append, elementToInteger, Fq.val, GF2.val, ← BitVec.getLsbD_eq_getElem]
  split
  · exact BitVec.getLsbD_of_ge _ _ (by omega)
  · exact congrArg (BitVec.getLsbD α) (by dsimp only; omega)

end

theorem elementToBytes_injective {size : ℕ} : Function.Injective (elementToBytes (size := size)) := fun x y h => by
  have := congrArg (fun v : Vector Byte _ => bitsOfBytesMsb v) h
  simp only [elementToBytes, integerToBytes_eq, bitsOfBytesMsb_bytesBE, Vector.toList_inj] at this
  exact Fin.ext (by simpa using congrArg BitVec.toNat (bitsMsb_inj this))

/-! ## 5.8.2 FixedInfo -/

theorem Item.eq_of_append {a b : Item} {X Y : Bits} (f : a.format = b.format) (h : a.bits ++ X = b.bits ++ Y) :
    a = b ∧ X = Y := by
  cases a <;> cases b <;> simp only [format, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at f
  · simpa [bits] using List.append_inj h f
  · subst f
    simp only [bits, List.append_assoc] at h
    obtain ⟨l, h⟩ := List.append_inj h (by simp)
    have l := congrArg BitVec.toNat (bitsMsb_inj (Vector.toList_inj.1 l))
    obtain ⟨d, h⟩ := List.append_inj h (by simpa using l)
    exact ⟨by simp [bitsOfBytesMsb_inj d], h⟩

/-- Both formats represent items unambiguously, once the protocol has fixed the formats. -/
theorem concat_injective : ∀ {a b : List Item}, a.map Item.format = b.map Item.format → concat a = concat b → a = b
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, f, h => by
    have ⟨e, h⟩ := Item.eq_of_append (List.cons.inj f).1 h
    rw [e, concat_injective (List.cons.inj f).2 h]

/-- 5.8.2.1.1: the formula. -/
theorem concatenation_eq (F : Subfields (List Item)) :
    concatenation F = concat F.AlgorithmID ++ concat F.PartyUInfo ++ concat F.PartyVInfo ++
      F.SuppPubInfo.elim [] concat ++ F.SuppPrivInfo.elim [] concat := by
  obtain ⟨_, _, _, _ | _, _ | _⟩ := F <;> simp [concatenation, Subfields.list, concat]

/-- A null string of data is a zero value of `Datalen`. -/
theorem Item.bits_null (w : ℕ) (h) : (counted w [] h).bits = zeros w := by
  simp [bits, Sp80056c.bits, bitsOfBytesMsb, bitsMsb, bitsLsb]
  exact List.ext_getElem (by simp) (by simp)

end Standards.Sp80056aSecond
