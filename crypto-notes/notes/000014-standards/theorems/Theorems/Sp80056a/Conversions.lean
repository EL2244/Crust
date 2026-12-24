import Standards.Modes.Lemmas
import Standards.Sp80056a
import Theorems.Sec1.Conversions

/-! 3.2 and Appendix C. The conversions are those of SEC 1. -/
namespace Standards.Sp80056a
open Sec1
variable {K : Fq} {n : ℕ}

/-- 3.2, C.4: `len x` is the smallest `n` with `x < 2 ^ n`. -/
theorem len_le_iff (x n : ℕ) [NeZero x] : len x ≤ n ↔ x < 2 ^ n := Nat.log2_lt (NeZero.ne x)

theorem len_eq (x : ℕ) [NeZero x] : len x = ⌊Real.logb 2 x⌋₊ + 1 := by
  rw [len, Nat.log2_eq_log_two, ← Real.natFloor_logb_natCast]; rfl

/-- 3.2: the short form of `k mod p`. -/
theorem mod_eq_floor (k : ℤ) (p : ℕ) [NeZero p] : ((k mod p).val : ℤ) = k - ⌊(k : ℚ) / p⌋ * p := by
  rw [Rat.floor_intCast_div_natCast, val_mod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by simpa using NeZero.ne p)),
    Int.emod_def, mul_comm]

theorem T_eq (l : ℕ) (X : Bits) : (T l X).toList = if X.length > l then X.take l else X := by
  split <;> simp [T]
  omega

theorem byteLength_eq (q : ℕ) : byteLength q = ⌈Real.logb 2 q / 8⌉₊ := ceilDiv_clog2_eq q 8

private theorem octetsToInteger_for : ∀ i J : ℕ, octetsToInteger (integerToByteString.for i J) = J % 256 ^ i
  | 0, J => (Nat.mod_one J).symm
  | i + 1, J => by
    have := octetsToInteger_for i (J / 256)
    simp only [octetsToInteger, natOfBytesBE, natOfBytesLE] at this
    simp only [integerToByteString.for, octetsToInteger, natOfBytesBE, natOfBytesLE, Vector.toList_push, List.reverse_concat,
      List.foldr_cons, this, pow_succ', Nat.mod_mul, BitVec.toNat_ofNatLT]
    omega

/-- C.1. -/
theorem integerToByteString_eq (C n h) : integerToByteString C n h = integerToOctets C n h :=
  octetsToInteger_injective (by
    rw [integerToByteString, octetsToInteger_for, octetsToInteger_integerToOctets, Nat.mod_eq_of_lt (by rwa [pow_mul] at h)])

/-- C.4. -/
theorem bitStringToInteger_eq (b : Vector Bool n) : bitStringToInteger b = natOfBitsMsb b := by
  rw [natOfBitsMsb_eq, bitStringToInteger, between, List.map_map, ← Fin.sum_univ_def]
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
  simp [mul_comm, Nat.sub_sub]

theorem bitStringToInteger_lt (b : Vector Bool n) : bitStringToInteger b < 2 ^ n := by
  simpa [bitStringToInteger_eq, int] using int_lt b

theorem bitStringToInteger_binary (x : ℕ) (h) : bitStringToInteger (binary x n h) = x :=
  (bitStringToInteger_eq _).trans (int_binary ..)

/-- C.3. -/
theorem fieldElementToInteger_eq (α : K) : fieldElementToInteger α = elementToInteger α := by
  cases K
  exacts [rfl, (bitStringToInteger_eq _).trans (natOfBitsMsb_bitsMsb _)]

/-- C.2. -/
theorem fieldElementToByteString_eq (α : K) : fieldElementToByteString α = elementToOctets α := by
  cases K with
  | prime p => exact integerToByteString_eq _ _ ((Fin.isLt α).trans_le (q_le (.prime p)))
  | binary m r odd =>
    have (k : ℕ) : natOfBitsLsb (.replicate k false) = 0 := by induction k <;> simp_all [natOfBitsLsb, List.replicate_succ]
    have (k : ℕ) (s : Vector Bool m) : natOfBitsMsb (zeros k ++ s).toList = natOfBitsMsb s := by
      simp [natOfBitsMsb, natOfBitsLsb_append, this]
    exact octetsToInteger_injective (((natOfBitsMsb_bitsOfBytesMsb _).symm.trans
      (congrArg _ (bitsOfBytesMsb_bytesOfBitsMsb _))).trans ((this ..).trans
        ((natOfBitsMsb_bitsMsb (n := m) α).trans (octetsToInteger_elementToOctets α).symm)))

end Standards.Sp80056a
