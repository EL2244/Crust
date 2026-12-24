import Theorems.Fips202.Sponge
import Mathlib.Tactic.FinCases

/-! FIPS 202, appendix B. -/
namespace Standards.Fips202

/-- The numbers `hᵢ = 16 H₂ᵢ + H₂ᵢ₊₁` of Algorithms 10 and 11, as bytes. -/
def bytesOfDigits {m : ℕ} (H : Vector Digit (2 * m)) : Bytes :=
  List.ofFn fun i : Fin m => .ofNatLT (16 * H[2 * i.val] + H[2 * i.val + 1]) (by omega)

/-- Algorithm 10, step 2b: the bits `testBit h j` are the one sequence with `h = Σ bⱼ 2^j`. -/
theorem step2b (h : ℕ) (hh : h < 256) (b : Fin 8 → Bool) :
    h = ∑ j, (b j).toNat * 2 ^ j.val ↔ ∀ j, b j = h.testBit j := by
  have sum : ∑ j, (b j).toNat * 2 ^ j.val = natOfBitsLsb (.ofFn b) := by
    simp [natOfBitsLsb, Fin.sum_univ_succ]; ring
  rw [sum]
  refine ⟨fun e j => by simp [e, testBit_natOfBitsLsb, -List.ofFn_succ], fun e => ?_⟩
  have : List.ofFn b = bitsLsb (.ofNatLT h hh : BitVec 8) := by
    rw [bitsLsb, Vector.toList_ofFn]; exact congrArg _ (funext e)
  rw [this, natOfBitsLsb_bitsLsb]; rfl

/-- Algorithm 10 numbers the bits of each byte from the least significant. -/
theorem h2b_eq {m : ℕ} (H : Vector Digit (2 * m)) (n hn) :
    (h2b H n hn).toList = (bitsOfBytesLsb (bytesOfDigits H)).take n := by
  simp only [h2b, toList_first]
  congr 1
  ext1 i
  rw [getElem?_bitsOfBytesLsb]
  by_cases h : i < 8 * m
  · simp [bytesOfDigits, h, show i / 8 < m by omega, BitVec.getLsbD]
  · simp [bytesOfDigits, h, show ¬i / 8 < m by omega]

/-- Table 5: `H = 0x A3 2E`. -/
theorem table5 : (bytesOfDigits (m := 2) #v[0xA, 0x3, 0x2, 0xE]).map (·.toNat) = [163, 46] ∧
    h2b (m := 2) #v[0xA, 0x3, 0x2, 0xE] = #v[1,1,0,0, 0,1,0,1, 0,1,1,1, 0,1,0,0] ∧
    h2b (m := 2) #v[0xA, 0x3, 0x2, 0xE] 14 = #v[1,1,0,0, 0,1,0,1, 0,1,1,1, 0,1] := by decide +kernel

/-- Algorithm 11, step 4: the digits are those of `hᵢ`, whose bits are those of `T = S || 0^(-n mod 8)`. -/
theorem bits_b2h (S : Bits) :
    bitsOfBytesLsb (bytesOfDigits (b2h S)) = S ++ zeros (-S.length mod 8) := by
  have byte : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∀ j : Fin 8,
      let h : ℕ := b7.toNat * 2 ^ 7 + b6.toNat * 2 ^ 6 + b5.toNat * 2 ^ 5 + b4.toNat * 2 ^ 4
        + b3.toNat * 2 ^ 3 + b2.toNat * 2 ^ 2 + b1.toNat * 2 ^ 1 + b0.toNat * 2 ^ 0
      (16 * (((h : ℤ) / 16) mod 16).val + ((h : ℤ) mod 16).val).testBit j =
        #v[b0, b1, b2, b3, b4, b5, b6, b7][j] := by decide +kernel
  apply List.ext_getElem
  · simp [bytesOfDigits, ceilDiv]; omega
  intro k h h'
  obtain ⟨i, j, rfl⟩ : ∃ (i : ℕ) (j : Fin 8), k = 8 * i + j :=
    ⟨k / 8, ⟨k % 8, by omega⟩, by simp [Nat.div_add_mod]⟩
  have hi : i < ceilDiv S.length 8 := by simp [bytesOfDigits] at h; omega
  rw [List.getElem_eq_iff, getElem?_bitsOfBytesLsb, show (8 * i + j) / 8 = i by omega,
    show (8 * i + j) % 8 = j by omega]
  simp only [bytesOfDigits, List.getElem?_ofFn, hi, dite_true, Option.map_some, BitVec.getLsbD,
    BitVec.toNat_ofNatLT, b2h, Vector.getElem_ofFn, Nat.mul_mod_right, ite_true,
    show (2 * i + 1) % 2 ≠ 0 by omega, ite_false, show 2 * i / 2 = i by omega,
    show (2 * i + 1) / 2 = i by omega, byte]
  fin_cases j <;> rfl

theorem h2b_b2h (S : Bits) : (h2b (b2h S) S.length (by simp [ceilDiv]; omega)).toList = S := by
  simp [h2b_eq, bits_b2h]

theorem bytesOfDigits_injective {m : ℕ} : Function.Injective (bytesOfDigits (m := m)) := by
  intro H H' h
  ext k hk
  have := congrArg BitVec.toNat (congrFun (List.ofFn_injective h) ⟨k / 2, by omega⟩)
  simp only [BitVec.toNat_ofNatLT] at this
  obtain hk | hk : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  all_goals rw [getElem_congr_idx hk, getElem_congr_idx (c := H') hk]; omega

theorem b2h_h2b {m : ℕ} (H : Vector Digit (2 * m)) : (b2h (h2b H)).toList = H.toList := by
  have key (S : Bits) (hm : ceilDiv S.length 8 = m) (hS : S.length = 8 * m)
      (h : S = bitsOfBytesLsb (bytesOfDigits H)) : (b2h S).toList = H.toList := by
    subst hm
    congr 1
    apply bytesOfDigits_injective; apply bitsOfBytesLsb_injective
    rw [bits_b2h, ← h]; simp; omega
  refine key _ (by simp [ceilDiv]; omega) (by simp) ?_
  rw [h2b_eq, List.take_of_length_le (by simp [bytesOfDigits])]

/-- The bytes that Table 6 appends. `first` is 0x06 or 0x1F. -/
def table6 (first : Byte) : (q : ℕ) → Bytes
  | 0 => []
  | 1 => [first ||| 0x80]
  | q + 2 => [first] ++ .replicate q 0x00 ++ [0x80]

theorem table6_rows :
    (table6 0x06 1 = [0x86] ∧ table6 0x06 2 = [0x06, 0x80] ∧
      ∀ q > 2, table6 0x06 q = [0x06] ++ .replicate (q - 2) 0x00 ++ [0x80]) ∧
    (table6 0x1F 1 = [0x9F] ∧ table6 0x1F 2 = [0x1F, 0x80] ∧
      ∀ q > 2, table6 0x1F q = [0x1F] ++ .replicate (q - 2) 0x00 ++ [0x80]) :=
  ⟨⟨by decide, rfl, fun | _ + 2, _ => rfl⟩, by decide, rfl, fun | _ + 2, _ => rfl⟩

private theorem padding_bytes (suffix : Bits) (first : Byte) (k : ℕ) (hk : suffix.length + 1 + k = 7)
    (h1 : (bitsLsb first).toList = suffix ++ [1] ++ .replicate (k + 1) 0)
    (h2 : (bitsLsb (first ||| 0x80)).toList = suffix ++ [1] ++ .replicate k 0 ++ [1])
    (R m : ℕ) [NeZero (8 * R)] :
    suffix ++ pad10s1 (8 * R) (8 * m + suffix.length) = bitsOfBytesLsb (table6 first (R - m % R)) := by
  have hR : 0 < R := by have := NeZero.pos (8 * R); omega
  have := Nat.mod_lt m hR
  obtain ⟨q, hq⟩ : ∃ q, R - m % R = q + 1 := ⟨R - m % R - 1, by omega⟩
  have hj : (-(8 * m + suffix.length : ℕ) - 2) mod (8 * R) = ⟨8 * q + k, by omega⟩ := by
    rw [mod_eq_iff]
    refine ⟨-(m / R + 1 : ℕ), ?_⟩
    have := Nat.div_add_mod m R
    have hq : R = m % R + q + 1 := by omega
    zify at *
    linarith
  have zero (n : ℕ) : bitsOfBytesLsb (.replicate n 0) = .replicate (8 * n) false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, Nat.mul_succ, Nat.add_comm, List.replicate_add, ← ih]; rfl
  rw [hq, pad10s1]
  simp only [hj, zeros, Vector.toList_replicate]
  cases q with
  | zero => simp only [table6, bitsOfBytesLsb, List.flatMap_singleton, h2]; simp
  | succ q =>
    have last : (bitsLsb (0x80 : Byte)).toList = .replicate 7 0 ++ [1] := by decide +kernel
    rw [show 8 * (q + 1) + k = k + 1 + 8 * q + 7 by omega, List.replicate_add, List.replicate_add]
    simp only [bitsOfBytesLsb] at zero
    simp only [table6, bitsOfBytesLsb, List.flatMap_append, List.flatMap_singleton, h1, zero, last,
      List.append_assoc, bit_zero]

/-- B.2 and Table 6: for a message of `m` bytes and a rate of `r = 8 R` bits, the suffix and the padding
are `q = r/8 - (m mod r/8)` bytes. -/
theorem padding_in_bytes (M : Bytes) (R : ℕ) [NeZero (8 * R)] :
    let q := R - M.length % R
    let padded (N : Bits) := N ++ pad10s1 (8 * R) N.length
    padded (bitsOfBytesLsb M ++ [0, 1]) = bitsOfBytesLsb (M ++ table6 0x06 q) ∧
    padded (bitsOfBytesLsb M ++ [1, 1, 1, 1]) = bitsOfBytesLsb (M ++ table6 0x1F q) ∧
    (table6 0x06 q).length = q ∧ (table6 0x1F q).length = q := by
  have len (f : Byte) (q : ℕ) : (table6 f q).length = q := by fun_cases table6 f q <;> simp
  have app (X Y : Bytes) : bitsOfBytesLsb (X ++ Y) = bitsOfBytesLsb X ++ bitsOfBytesLsb Y :=
    List.flatMap_append
  simp only [app, List.append_assoc, List.length_append, length_bitsOfBytesLsb]
  exact ⟨congrArg _ (padding_bytes _ _ 4 rfl (by decide +kernel) (by decide +kernel) ..),
    congrArg _ (padding_bytes _ _ 2 rfl (by decide +kernel) (by decide +kernel) ..), len .., len ..⟩

end Standards.Fips202
