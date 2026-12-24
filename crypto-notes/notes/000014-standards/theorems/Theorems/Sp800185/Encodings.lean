import Standards.Sp800185.Lemmas
import Theorems.Fips202

/-! SP 800-185, section 2: the examples, and that the encodings can be parsed. -/
namespace Standards.Sp800185
open Fips202
set_option exponentiation.threshold 2040

/-! ## 2, 2.2 -/

theorem example_enc8 : enc8 0x01 = #v[1, 0, 0, 0, 0, 0, 0, 0] ∧ enc8 0x80 = #v[0, 0, 0, 0, 0, 0, 0, 1] := by decide

/-- Bit 0 is the low-order bit. -/
theorem getElem_enc8 (i h) (j : ℕ) (hj : j < 8) : (enc8 i h)[j] = i.testBit j := by
  simp [enc8, BitVec.getElem_eq_testBit_toNat]

/-- The order is that of FIPS 202, B.1. -/
theorem enc8_eq_h2b (H : Vector Digit (2 * 1)) : enc8 (16 * H[0] + H[1]) = h2b H := by
  ext j hj; simp [getElem_enc8, h2b, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]

/-- Each character gives its seven bits, the low-order bit first, and then a 0 bit. -/
theorem ascii_eq (s : String) (h) :
    ascii s h = s.toList.flatMap fun c => (List.range 7).map c.toNat.testBit ++ [0] := by
  conv => rhs; rw [← List.attach_map_subtype_val s.toList, List.flatMap_map]
  refine List.flatMap_congr fun c _ => List.ext_getElem (by simp) fun j hj _ => ?_
  have : j < 8 := by simpa using hj
  rw [Vector.getElem_toList, getElem_enc8, List.getElem_append]
  split
  · simp
  · next h7 => simpa [show j = 7 by simp at h7; omega] using Nat.testBit_lt_two_pow (h c c.2)

/-! ## 2.3.1 -/

/-- Step 1. -/
theorem smallest_isLeast (x : ℕ) : IsLeast {n | 0 < n ∧ 2 ^ (8 * n) > x} (smallest x 1) :=
  have := smallest_least x 1 (x + 1) (by omega) (lt_trans (by omega) Nat.lt_two_pow_self)
  ⟨⟨this.1, this.2.1⟩, fun m h => (smallest_least x 1 m h.1 h.2).2.2⟩

theorem length_digits (x : ℕ) : (digits x).length = smallest x 1 := by simp [digits, smallest_eq]

theorem natOfBytesBE_digits (x : ℕ) : natOfBytesBE (digits x) = x := by
  rw [digits, natOfBytesBE_bytesBE, BitVec.toNat_ofNat, ← smallest_eq, Nat.mod_eq_of_lt (smallest_isLeast x).1.2]

/-- Step 2, with `i` from 0. -/
theorem sum_digits (x : ℕ) :
    x = ∑ i : Fin (digits x).length, 2 ^ (8 * ((digits x).length - (i + 1))) * (digits x)[i].toNat := by
  conv => lhs; rw [← natOfBytesBE_digits x, natOfBytesBE_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [pow_mul, mul_comm, Nat.sub_sub, add_comm 1]; rfl

/-- Step 2: no other `n` digits have this sum. -/
theorem digits_unique {x : ℕ} {D : Bytes} (n : D.length = smallest x 1)
    (h : x = ∑ i : Fin D.length, 2 ^ (8 * (D.length - (i + 1))) * D[i].toNat) : D = digits x := by
  have : natOfBytesBE D = natOfBytesBE (digits x) := by
    rw [natOfBytesBE_digits, h, natOfBytesBE_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_mul, mul_comm, Nat.sub_sub, add_comm 1]; rfl
  have back (Y : Bytes) (m) (hm : 8 * Y.length = m) :
      (bitsMsb (.ofNat m (natOfBytesBE Y))).toList = bitsOfBytesMsb Y := by
    subst hm
    simpa [List.take_of_length_le, natOfBitsMsb_bitsOfBytesMsb] using
      congrArg Vector.toList (bitsMsb_natOfBitsMsb (first (8 * Y.length) (bitsOfBytesMsb Y) (by simp)))
  exact bitsOfBytesMsb_injective (by
    rw [← back D _ rfl, ← back (digits x) (8 * D.length) (by rw [length_digits, n]), this])

/-- Footnote 3: `n` fits in a byte just for `x < 2^2040`. -/
theorem smallest_le_iff (x : ℕ) : smallest x 1 ≤ 255 ↔ x < 2 ^ 2040 :=
  ⟨fun h => lt_of_lt_of_le (smallest_isLeast x).1.2 (Nat.pow_le_pow_right (by omega) (by omega)),
   fun h => (smallest_bounds x 1 h (by omega)).2⟩

theorem example_encode : right_encode 0 = [0, 0, 0, 0, 0, 0, 0, 0] ++ [1, 0, 0, 0, 0, 0, 0, 0] ∧
    left_encode 0 = [1, 0, 0, 0, 0, 0, 0, 0] ++ [0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [right_encode_eq, left_encode_eq]; decide

private theorem digits_inj {x y : ℕ} (h : bitsOfBytesLsb (digits x) = bitsOfBytesLsb (digits y)) : x = y := by
  rw [← natOfBytesBE_digits x, bitsOfBytesLsb_injective h, natOfBytesBE_digits]

private theorem count_inj {x y : ℕ} (hx : x < 2 ^ 2040) (hy : y < 2 ^ 2040)
    (h : bitsOfBytesLsb [.ofNat 8 (digits x).length] = bitsOfBytesLsb [.ofNat 8 (digits y).length]) :
    (bitsOfBytesLsb (digits x)).length = (bitsOfBytesLsb (digits y)).length := by
  have := congrArg BitVec.toNat (List.singleton_injective (bitsOfBytesLsb_injective h))
  have := (smallest_le_iff x).2 hx; have := (smallest_le_iff y).2 hy
  simp [length_digits] at *; omega

private theorem bits_append (X Y : Bytes) : bitsOfBytesLsb (X ++ Y) = bitsOfBytesLsb X ++ bitsOfBytesLsb Y :=
  List.flatMap_append

/-- `left_encode(x)` can be parsed from the beginning of a string. -/
theorem left_encode_parse {x y hx hy} {R R' : Bits} (h : left_encode x hx ++ R = left_encode y hy ++ R') :
    x = y ∧ R = R' := by
  simp only [left_encode_eq, ← List.singleton_append (l := digits _), bits_append, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact (List.append_inj h2 (count_inj hx hy h1)).imp_left digits_inj

/-- `right_encode(x)` can be parsed from the end of a string. -/
theorem right_encode_parse {x y hx hy} {R R' : Bits} (h : R ++ right_encode x hx = R' ++ right_encode y hy) :
    R = R' ∧ x = y := by
  simp only [right_encode_eq, bits_append, ← List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
  exact (List.append_inj' h1 (count_inj hx hy h2)).imp_right digits_inj

/-- The encodings are byte strings of `n + 1` bytes. -/
theorem length_encode (x h) :
    (left_encode x h).length = 8 * (smallest x 1 + 1) ∧ (right_encode x h).length = 8 * (smallest x 1 + 1) := by
  simp [left_encode_eq, right_encode_eq, length_digits]

/-! ## 2.3.2 -/

theorem example_encode_string : encode_string [] = [1, 0, 0, 0, 0, 0, 0, 0] ++ [0, 0, 0, 0, 0, 0, 0, 0] :=
  (List.append_nil _).trans example_encode.2

theorem encode_string_parse {S S' h h'} {R R' : Bits} (e : encode_string S h ++ R = encode_string S' h' ++ R') :
    S = S' ∧ R = R' := by
  simp only [encode_string, List.append_assoc] at e
  exact List.append_inj (left_encode_parse e).2 (left_encode_parse e).1

theorem encode_string_bytes (S h) : 8 ∣ (encode_string S h).length ↔ 8 ∣ S.length := by
  simp only [encode_string, List.length_append, length_encode]; omega

/-! ## 2.3.3 -/

/-- The zeros are the fewest that make the length in bytes a multiple of `w`. -/
theorem bytepad_spec (X : Bits) (w : ℕ) [NeZero w] (h : w < 2 ^ 2040) : ∃ j < 8 * w,
    bytepad X w h = left_encode w h ++ X ++ .replicate j 0 ∧ 8 * w ∣ (bytepad X w h).length := by
  refine ⟨_, Fin.isLt _, by rw [bytepad_eq, zeros_eq]; rfl, Int.natCast_dvd_natCast.1 ?_⟩
  rw [bytepad_eq, List.length_append, Vector.length_toList, Nat.cast_add, coe_mod, Int.emod_def]
  exact ⟨-(-(left_encode w h ++ X).length / (8 * w : ℕ)), by ring⟩

theorem bytepad_parse {S S' : Bits} {w w' : ℕ} [NeZero w] [NeZero w'] {h h' hw hw'} {R R' : Bits}
    (e : bytepad (encode_string S h) w hw ++ R = bytepad (encode_string S' h') w' hw' ++ R') :
    w = w' ∧ S = S' ∧ R = R' := by
  simp only [bytepad_eq, List.append_assoc] at e
  obtain ⟨rfl, e⟩ := left_encode_parse e
  obtain ⟨rfl, e⟩ := encode_string_parse e
  exact ⟨rfl, rfl, List.append_cancel_left e⟩

/-- `bytepad` alone is ambiguous. -/
theorem bytepad_ambiguous : bytepad [] 168 = bytepad [0] 168 := by
  simp only [bytepad_eq, left_encode_eq]; decide +kernel

/-! ## 2.3.4 -/

/-- The substring holds the bits of `X` at the positions `a, a + 1, …, b - 1` that exist. -/
theorem substring_spec (X : Bits) (a b : ℕ) :
    substring X a b = .ofFn fun i : Fin (min b X.length - a) => X[a + i.val] :=
  List.ext_getElem (by simp [substring_eq]; omega) (by simp [substring_eq])

end Standards.Sp800185
