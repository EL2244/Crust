import Standards.Rfc6979.Lemmas
import Theorems.Basic

/-! RFC 6979, 2.3: lengths and conversions. -/
namespace Standards.Rfc6979
variable {q : ℕ}

theorem qlen_least (q : ℕ) : IsLeast {n | q < 2 ^ n} (qlen q) := by
  refine ⟨lt_two_pow_qlen q, fun n (hn : q < 2 ^ n) => ?_⟩
  unfold qlen; split
  · omega
  · exact (Nat.log2_lt ‹_›).2 hn

private theorem two_pow_qlen_le (hq : q ≠ 0) : 2 ^ qlen q ≤ 2 * q := by
  have := Nat.log2_self_le hq
  simp only [qlen, hq, ↓reduceIte, pow_succ]; omega

/-- An odd `q > 1` lies strictly between two powers of two. -/
theorem qlen_odd (odd : Odd q) (hq : 1 < q) : 2 ^ (qlen q - 1) < q ∧ q < 2 ^ qlen q := by
  have h0 : q ≠ 0 := by omega
  have e : qlen q - 1 = q.log2 := by simp [qlen, h0]
  refine ⟨e ▸ (Nat.log2_self_le h0).lt_of_ne fun h => ?_, lt_two_pow_qlen q⟩
  rcases hl : q.log2 with _ | l
  · rw [hl] at h; omega
  · rw [hl, pow_succ] at h; obtain ⟨m, hm⟩ := odd; omega

theorem rlen_eq (q : ℕ) : 8 ∣ rlen q ∧ qlen q ≤ rlen q ∧ rlen q ≤ qlen q + 7 ∧ (8 ∣ qlen q ↔ rlen q = qlen q) := by
  unfold rlen rolen ceilDiv; omega

/-- The first bit of an octet has the value 128, and the last the value 1. -/
theorem bit_order : bitsOfBytesMsb [128] = [1, 0, 0, 0, 0, 0, 0, 0] ∧ bitsOfBytesMsb [1] = [0, 0, 0, 0, 0, 0, 0, 1] := by
  decide +kernel

private theorem value_lt (X : Bits) : natOfBitsMsb X < 2 ^ X.length := by
  have (Y : Bits) : natOfBitsLsb Y < 2 ^ Y.length := by
    induction Y with
    | nil => decide
    | cons b Y ih =>
      change b.toNat + 2 * natOfBitsLsb Y < _
      have := b.toNat_le; simp [pow_succ]; omega
  simpa [natOfBitsMsb] using this X.reverse

private theorem value_append (X Y : Bits) :
    natOfBitsMsb (X ++ Y) = natOfBitsMsb Y + 2 ^ Y.length * natOfBitsMsb X := by
  simp [natOfBitsMsb, natOfBitsLsb_append]

private theorem value_zeros (n : ℕ) : natOfBitsMsb (.replicate n false) = 0 := by
  simp only [natOfBitsMsb, List.reverse_replicate]
  induction n <;> simp_all [natOfBitsLsb, List.replicate_succ]

/-- Only the first `qlen` bits count. -/
theorem bits2int_eq_take (q : ℕ) (b : Bits) : bits2int q b = natOfBitsMsb (b.take (qlen q)) := by
  unfold bits2int; dsimp only; split
  · rfl
  · simp [Vector.toList_cast, Vector.toList_append, value_append, value_zeros, List.take_of_length_le (Nat.le_of_not_lt ‹_›)]

theorem bits2int_lt (q : ℕ) (b : Bits) : bits2int q b < 2 ^ qlen q :=
  bits2int_eq_take q b ▸ (value_lt _).trans_le (Nat.pow_le_pow_right two_pos (by simp))

/-- The second description of `bits2int`. The exponent is cut off at zero if `blen ≤ qlen`. -/
theorem bits2int_eq_div (q : ℕ) (b : Bits) : bits2int q b = natOfBitsMsb b / 2 ^ (b.length - qlen q) ∧
    bits2int q b = natOfBitsMsb b >>> (b.length - qlen q) := by
  have lt := value_lt (b.drop (qlen q))
  have := value_append (b.take (qlen q)) (b.drop (qlen q))
  rw [List.take_append_drop, List.length_drop] at this
  rw [List.length_drop] at lt
  rw [Nat.shiftRight_eq_div_pow, and_self, this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt,
    zero_add, bits2int_eq_take]

theorem value_int2octets {x : ℕ} (h : x < q) : natOfBitsMsb (bitsOfBytesMsb (int2octets q x)) = x := by
  rw [natOfBitsMsb_bitsOfBytesMsb, int2octets, natOfBytesBE_bytesBE]; rfl

/-- The reduction modulo `q` is a conditional subtraction. -/
theorem mod_eq_sub (hq : q ≠ 0) (b : Bits) :
    bits2int q b % q = if q ≤ bits2int q b then bits2int q b - q else bits2int q b := by
  have := bits2int_lt q b; have := two_pow_qlen_le hq
  split
  · rw [Nat.mod_eq_sub_mod ‹_›, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem bits2octets_eq [NeZero q] (b : Bits) :
    bits2octets q b = int2octets q (bits2int q b % q) (Nat.mod_lt _ (NeZero.pos q)) := rfl

theorem bits2int_int2octets {x : ℕ} (h : x < q) :
    bits2int q (bitsOfBytesMsb (int2octets q x)) = x / 2 ^ (rlen q - qlen q) := by
  rw [(bits2int_eq_div ..).1, value_int2octets]; simp

/-- `bits2int` undoes `int2octets` exactly when `qlen` is a multiple of 8. -/
theorem bits2int_int2octets_iff (hq : 1 < q) :
    (∀ x (h : x < q), bits2int q (bitsOfBytesMsb (int2octets q x)) = x) ↔ 8 ∣ qlen q := by
  simp only [bits2int_int2octets, (rlen_eq q).2.2.2]
  refine ⟨fun h => by_contra fun ne => ?_, fun e x _ => by simp [e]⟩
  have := h 1 hq
  rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow (by have := qlen_le_rlen q; omega))] at this
  omega

/-- `int2octets` undoes `bits2int` on strings of `qlen` bits when `qlen` is a multiple of 8. -/
theorem int2octets_bits2int (h8 : 8 ∣ qlen q) (b : Bits) (hb : b.length = qlen q) (h : bits2int q b < q) :
    bitsOfBytesMsb (int2octets q (bits2int q b)) = b := by
  have e := (rlen_eq q).2.2.2.1 h8
  have := bitsMsb_natOfBitsMsb (n := rlen q) ⟨b.toArray, by simp [hb, e]⟩
  rw [int2octets, bitsOfBytesMsb_bytesBE]
  refine .trans (congrArg (fun x => (bitsMsb x).toList) ?_) (congrArg Vector.toList this)
  apply BitVec.eq_of_toNat_eq
  have lt := value_lt b
  simp [bits2int_eq_take, List.take_of_length_le hb.le, Nat.mod_eq_of_lt (e ▸ hb ▸ lt)]

/-- 3.5: `bits2octets` gives the same on a hash value, on its first `qlen` bits, and on any `qlen` bits whose
value is congruent to theirs. -/
theorem bits2octets_take [NeZero q] (b : Bits) : bits2octets q (b.take (qlen q)) = bits2octets q b := by
  simp [bits2octets_eq, bits2int_eq_take, List.take_take]

theorem bits2octets_reduced [NeZero q] (b b' : Bits) (hb : b'.length = qlen q)
    (h : natOfBitsMsb b' % q = natOfBitsMsb (b.take (qlen q)) % q) : bits2octets q b' = bits2octets q b := by
  simp only [bits2octets_eq, bits2int_eq_take, List.take_of_length_le hb.le]
  congr 1

end Standards.Rfc6979
