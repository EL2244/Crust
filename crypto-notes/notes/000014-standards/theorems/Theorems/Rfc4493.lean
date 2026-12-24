import Standards.Rfc4493.Lemmas

/-! The examples of 2.1, and the padding in octets. -/
namespace Standards.Rfc4493

theorem string_examples : ([0, 0, 0, 0] ++ [1, 1, 1, 1] : Bits) = [0, 0, 0, 0, 1, 1, 1, 1] ∧
    ([1] ++ (zeros 4).toList : Bits) = [1, 0, 0, 0, 0] := ⟨rfl, rfl⟩

theorem padding_eq (x : Bytes) (h) : (padding x h).toList = x ++ 0x80 :: List.replicate (15 - x.length) 0x00 := by
  have zeros (k : Nat) : bitsOfBytesMsb (List.replicate k 0x00) = List.replicate (8 * k) false := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, bitsOfBytesMsb_cons, ih, Nat.mul_succ, Nat.add_comm, ← List.replicate_append_replicate]
      congr 1; decide +kernel
  refine bitsOfBytesMsb_inj ?_
  rw [padding, bitsOfBytesMsb_bytesOfBitsMsb, Vector.toList_cast, Vector.toList_append, Vector.toList_append,
    toList_first, List.take_of_length_le (by simp), bitsOfBytesMsb_append, bitsOfBytesMsb_cons, zeros,
    show 128 - 8 * x.length - 1 = 7 + 8 * (15 - x.length) by omega]
  simp only [Vector.toList_replicate, ← List.replicate_append_replicate, List.append_assoc,
    show (bitsMsb (0x80 : Byte)).toList = [1] ++ List.replicate 7 0 by decide +kernel]
  rfl

end Standards.Rfc4493
