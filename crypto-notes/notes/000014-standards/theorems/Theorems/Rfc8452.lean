import Standards.Rfc8452.Lemmas
import Theorems.Basic
import Theorems.Sp80038d

/-! What RFC 8452 asserts of its field, of the counter mode and of the relationship between POLYVAL and GHASH. -/
namespace Standards.Rfc8452
open Polynomial
open Fips197 (Block)

/-! ## The field -/

theorem getElem_element (s : Block) (i : ℕ) (h : i < 128) : (element s)[i] = s[i / 8][i % 8] := by
  rw [element, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, getElem?_bitsOfBytesLsb]
  simp [h, show i / 8 < 16 by omega, BitVec.getLsbD_eq_getElem (show i % 8 < 8 by omega)]

theorem string_element (s : Block) : string (element s) = s := by
  refine Vector.toList_inj.1 (bitsOfBytesLsb_injective ?_)
  rw [string, bitsOfBytesLsb_bytesOfBitsLsb, element]
  simpa [List.take_of_length_le] using congrArg (·.toList) (bitsLsb_natOfBitsLsb (first 128 (bitsOfBytesLsb s)))

theorem polynomial_x {n i : ℕ} (h : i < n) : polynomial (x i h) = X ^ i := by
  rw [← polynomial_twoPow h, x, BitVec.twoPow]

theorem polynomial_irreducible : polynomial irreducible = X ^ 128 + X ^ 127 + X ^ 126 + X ^ 121 + 1 ∧
    polynomial irreducible = modulus r := by
  have : r = x 127 ^^^ x 126 ^^^ x 121 ^^^ x 0 := by decide
  simp [irreducible, modulus, this, polynomial_xor, polynomial_x, add_assoc]

theorem polynomial_mul (a b : Element) : polynomial (a • b) = polynomial a * polynomial b %ₘ polynomial irreducible := by
  rw [mul_eq_multiple, Standards.polynomial_mul, polynomial_irreducible.2]

theorem irreducible_irreducible : Irreducible (polynomial irreducible) :=
  polynomial_irreducible.2 ▸ irreducible_modulus r 0x1aee0658d3287e0474f9373996ef08bf 64 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The elements with their sum and product are Mathlib's field of `2^128` elements. -/
theorem exists_galoisField :
    ∃ φ : Element ≃ GaloisField 2 128, ∀ a b, φ (a ^^^ b) = φ a + φ b ∧ φ (a • b) = φ a * φ b := by
  simpa only [mul_eq_multiple] using Standards.exists_galoisField r (polynomial_irreducible.2 ▸ irreducible_irreducible)

private theorem residue_repeat {n : ℕ} (r b : BitVec n) (i : ℕ) :
    residue r (Nat.repeat (double r) i b) = AdjoinRoot.root _ ^ i * residue r b := by
  induction i <;> simp [Nat.repeat, residue_double, pow_succ', mul_assoc, *]

/-- The value of `x^-128`. -/
theorem x_128_inverse : polynomial x_128 = X ^ 127 + X ^ 124 + X ^ 121 + X ^ 114 + 1 ∧
    polynomial irreducible ∣ X ^ 128 * polynomial x_128 - 1 := by
  refine ⟨by simp [x_128, polynomial_xor, polynomial_x], ?_⟩
  have := residue_repeat r x_128 128
  rw [show Nat.repeat (double r) 128 x_128 = 1 by decide +kernel, residue_one r (by decide)] at this
  rw [polynomial_irreducible.2, ← AdjoinRoot.mk_eq_mk, map_mul, map_pow, AdjoinRoot.mk_X, map_one, this, residue]

/-- `dot(a, b) * x^128 = a * b` in the field. -/
theorem polynomial_dot (a b : Element) :
    polynomial irreducible ∣ polynomial (dot a b) * X ^ 128 - polynomial a * polynomial b := by
  have mul (a b : Element) : polynomial irreducible ∣ polynomial (a • b) - polynomial a * polynomial b := by
    rw [polynomial_mul]; exact dvd_modByMonic_sub ..
  have := ((mul (a • b) x_128).mul_right (X ^ 128)).add
    (((mul a b).mul_right (X ^ 128 * polynomial x_128)).add (x_128_inverse.2.mul_left (polynomial a * polynomial b)))
  convert this using 1
  rw [dot]; ring

/-! ## The counter mode -/

/-- The first 32 bits count modulo 2^32, and the others stay. -/
theorem counter_eq (block : Block) (i : ℕ) :
    natOfBytesLE (slice (counter block i) 0 4 : Vector Byte 4) =
        (natOfBytesLE (slice block 0 4 : Vector Byte 4) + i) % 2 ^ 32 ∧
      (slice (counter block i) 4 16 : Vector Byte 12) = slice block 4 16 := by
  induction i generalizing block with
  | zero =>
    have := natOfBitsLsb_lt (bitsOfBytesLsb (slice block 0 4 : Vector Byte 4))
    rw [natOfBitsLsb_bitsOfBytesLsb, length_bitsOfBytesLsb, Vector.length_toList] at this
    exact ⟨(Nat.mod_eq_of_lt this).symm, rfl⟩
  | succ i ih =>
    have parts (a : Vector Byte 4) (b : Vector Byte 12) : slice (a ++ b) 0 4 = a ∧ slice (a ++ b) 4 16 = b := by
      constructor <;> ext1 <;> rw [getElem_slice, Vector.getElem_append] <;> simp [*]
    rw [counter, (ih _).1, (ih _).2, advance, (parts ..).1, (parts ..).2, natOfBytesLE_bytesLE, BitVec.toNat_ofFin, val_mod]
    exact ⟨by omega, rfl⟩

/-- No counter block repeats within a plaintext of at most 2^36 bytes. -/
theorem counters_distinct (block : Block) {len i j : ℕ} (h : len ≤ 2 ^ 36) (hij : i < j) (hj : j < ceilDiv len 16) :
    counter block i ≠ counter block j := fun e => by
  have := (counter_eq block i).1
  rw [e, (counter_eq ..).1] at this
  unfold ceilDiv at hj; omega

/-! ## POLYVAL and GHASH -/

theorem reverse_irreducible : (polynomial irreducible).reverse = X ^ 128 + X ^ 7 + X ^ 2 + X + 1 := by
  have : (polynomial irreducible).natDegree = 128 :=
    polynomial_irreducible.2 ▸ natDegree_eq_of_degree_eq_some (degree_modulus r)
  rw [reverse, this, polynomial_irreducible.1]
  simp [reflect_one, revAt_le]; ring

/-- `mulX_GHASH` and `mulX_POLYVAL` multiply by `x` in their fields. -/
theorem polynomial_mulX (s : Block) :
    polynomialOfBits (elementGHASH (mulX_GHASH s)) =
      polynomialOfBits (elementGHASH s) * X %ₘ (X ^ 128 + X ^ 7 + X ^ 2 + X + 1) ∧
    polynomial (element (mulX_POLYVAL s)) = polynomial (element s) * X %ₘ (X ^ 128 + X ^ 127 + X ^ 126 + X ^ 121 + 1) := by
  have bits (S : Sp80038d.Block) : elementGHASH (bytesOfBitsMsb (n := 16) S) = S :=
    Vector.toList_inj.1 (by simp [elementGHASH, bitsOfBytesMsb_bytesOfBitsMsb, List.take_of_length_le])
  constructor
  · rw [mulX_GHASH, bits, Sp80038d.polynomialOfBits_mul, Sp80038d.polynomialOfBits_R.1,
      Sp80038d.polynomialOfBits_eq (_ ++ _), show Sp80038d.value _ = x 1 by decide +kernel, polynomial_x, pow_one]
  · rw [mulX_POLYVAL, element_string, polynomial_mul, polynomial_x, pow_one, polynomial_irreducible.1]

/-- The field of GHASH, its element `x`, and a string and a reversed element of the field of POLYVAL in it. -/
private abbrev F := AdjoinRoot (modulus 0x87#128)
private noncomputable abbrev u : F := AdjoinRoot.root _
private noncomputable def γ (s : Block) : F := residue _ (Sp80038d.value (elementGHASH s))
private noncomputable def ρ (a : Element) : F := residue _ a.reverse

private theorem γ_ByteReverse (s : Block) : γ (ByteReverse s) = ρ (element s) := by
  refine congrArg (residue _) (BitVec.eq_of_getElem_eq fun i hi => ?_)
  simp [elementGHASH, ByteReverse, getElem_bitsOfBytesMsb, BitVec.getElem_reverse, BitVec.getMsbD, hi,
    BitVec.getLsbD_eq_getElem (show 128 - 1 - i < 128 by omega), getElem_element,
    show (127 - i) / 8 = 15 - i / 8 by omega, show (127 - i) % 8 = 7 - i % 8 by omega]

private theorem γ_injective : Function.Injective γ := fun s t e => by
  have := congrArg (bitsLsb · |>.toList) ((residue_bijective _).1 e)
  simp only [Sp80038d.bitsLsb_value, elementGHASH, toList_first] at this
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at this
  exact Vector.toList_inj.1 (bitsOfBytesMsb_inj this)

private theorem reverse_xor {n : ℕ} (a b : BitVec n) : (a ^^^ b).reverse = a.reverse ^^^ b.reverse := by
  ext; simp [BitVec.getElem_reverse]

private theorem ρ_zero : ρ 0#128 = 0 := by
  rw [ρ, show (0#128).reverse = 0#128 by decide +kernel, residue, polynomial_zero, map_zero]

private theorem ρ_xor (a b : Element) : ρ (a ^^^ b) = ρ a + ρ b := by rw [ρ, reverse_xor, residue_xor]; rfl

private theorem ρ_double (a : Element) : u * ρ (double r a) = ρ a := by
  rw [ρ, ← residue_double, additive_ext (f := fun a => double 0x87#128 (double r a).reverse) (g := (·.reverse))
    (fun _ _ => by simp only [double_xor, reverse_xor]) reverse_xor (by decide +kernel) a]; rfl

private theorem ρ_mul (a b : Element) : u ^ 128 * ρ (a • b) = u * ρ a * ρ b := by
  have (k c : ℕ) (a : Element) :
      u ^ k * ρ (multiple r a c k) = u * ρ a * AdjoinRoot.mk _ (polynomial (BitVec.ofNat k c).reverse) := by
    induction k generalizing a c with
    | zero => simp [multiple, ρ_zero, polynomial_zero, Subsingleton.elim (BitVec.reverse _) 0#0]
    | succ k ih =>
      have : polynomial (BitVec.ofNat (k + 1) c).reverse =
          C (bit (c % 2 = 1)) * X ^ k + polynomial (BitVec.ofNat k (c / 2)).reverse := by
        ext i
        rw [coeff_add, coeff_C_mul, coeff_X_pow, coeff_polynomial, coeff_polynomial]
        simp only [BitVec.getLsbD_reverse, BitVec.getMsbD, BitVec.getLsbD_ofNat]
        rcases Nat.lt_trichotomy i k with h | rfl | h
        · simp [h, h.ne, h.le, ← Nat.testBit_succ, show k - 1 - i + 1 = k - i by omega,
            show k - 1 - i < k by omega]
        · simp [Nat.testBit_zero, bit]
        · simp [h.ne', h.not_gt, h.not_ge, bit]
      rw [multiple, ρ_xor, mul_add, pow_succ', mul_assoc u _ (ρ (multiple ..)), ih, ρ_double, this, map_add, map_mul,
        map_pow, AdjoinRoot.mk_X]
      split <;> simp [*, bit, ρ_zero] <;> ring
  rw [mul_eq_multiple, this, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

private theorem ρ_dot (a b : Element) : ρ (dot a b) = ρ a * (u * ρ b) := by
  have one := residue_one 0x87#128 (by decide)
  have unit : IsUnit u := .of_mul_eq_one (residue _ 0x80000000000000000000000000000043#128)
    (by rw [← residue_double, ← one]; exact congrArg _ (by decide))
  have : ρ x_128 = u ^ 255 := by
    rw [ρ, show x_128.reverse = Nat.repeat (double 0x87#128) 255 1 by decide +kernel, residue_repeat, one, mul_one]
  refine (unit.pow 256).mul_left_cancel ?_
  rw [dot]
  linear_combination u ^ 128 * ρ_mul (a • b) x_128 + u ^ 256 * ρ_mul a b + u ^ 129 * ρ (a • b) * this

private theorem ρ_POLYVAL (H : Block) (X : List Block) : γ (ByteReverse (POLYVAL_strings H X)) =
    X.foldl (fun S s => (S + ρ (element s)) * (u * ρ (element H))) 0 := by
  rw [γ_ByteReverse, POLYVAL_strings, element_string, POLYVAL_eq, List.foldl_map,
    ← ρ_zero]
  exact (List.foldl_hom ρ fun _ _ => by rw [ρ_dot, ρ_xor]).symm

private theorem γ_GHASH (H : Block) (X : List Block) (h) :
    γ (GHASH_strings H X h) = X.foldl (fun S s => (S + γ s) * γ H) 0 := by
  have get (X : List Block) (i : ℕ) (hi : i < X.length) :
      ((X.flatMap fun s => (elementGHASH s).toList).drop (128 * i)).take 128 = elementGHASH X[i] := by
    induction X generalizing i with
    | nil => simp at hi
    | cons s X ih => 
      cases i
      · simp
      · simpa [Nat.mul_succ, List.drop_append, List.drop_eq_nil_of_le] using ih _ (by simpa using hi)
  have blocks : (List.finRange _).map (block 128 (X.flatMap fun s => (elementGHASH s).toList)) = X.map elementGHASH :=
    List.ext_getElem (by simp [List.length_flatMap]) fun i _ hi =>
      Vector.toList_inj.1 (by simpa using get X i (by simpa using hi))
  have bits (S : Sp80038d.Block) : elementGHASH (bytesOfBitsMsb (n := 16) S) = S :=
    Vector.toList_inj.1 (by simp [elementGHASH, bitsOfBytesMsb_bytesOfBitsMsb, List.take_of_length_le])
  rw [γ, GHASH_strings, bits, Sp80038d.GHASH_eq, ← List.foldl_map (g := fun Y s => Sp80038d.mul (Y ^^^ s) _), blocks,
    List.foldl_map, ← show residue 0x87#128 (Sp80038d.value (zeros 128)) = 0 by
      simp [Sp80038d.value_zeros, residue, polynomial_zero]]
  exact (List.foldl_hom (fun Y => residue 0x87#128 (Sp80038d.value Y)) fun _ _ => by
    rw [Sp80038d.value_mul, residue_mul, Sp80038d.value_xor, residue_xor, mul_comm]; rfl).symm

theorem POLYVAL_eq_GHASH (H : Block) (X : List Block) (h : X ≠ []) : POLYVAL_strings H X =
    ByteReverse (GHASH_strings (mulX_GHASH (ByteReverse H)) (X.map ByteReverse) (by simpa)) := by
  have : γ (mulX_GHASH (ByteReverse H)) = u * ρ (element H) := by
    rw [← γ_ByteReverse, γ, γ, residue, residue, ← Sp80038d.polynomialOfBits_eq, ← Sp80038d.polynomialOfBits_eq,
      (polynomial_mulX _).1, ← Sp80038d.polynomialOfBits_R.1, Sp80038d.polynomialOfBits_R.2, mul_comm u, u,
      ← AdjoinRoot.mk_X, ← map_mul, AdjoinRoot.mk_eq_mk, modByMonic_eq_sub_mul_div]
    simp
  rw [← Vector.reverse_reverse (POLYVAL_strings H X)]
  refine congrArg ByteReverse (γ_injective ((ρ_POLYVAL ..).trans ?_))
  simp only [γ_GHASH, this, List.foldl_map, γ_ByteReverse]

theorem GHASH_eq_POLYVAL (H : Block) (X : List Block) (h : X ≠ []) : GHASH_strings H X =
    ByteReverse (POLYVAL_strings (mulX_POLYVAL (ByteReverse H)) (X.map ByteReverse)) := by
  have reverse (s) : ρ (element (ByteReverse s)) = γ s := by
    rw [← γ_ByteReverse, ByteReverse, ByteReverse, Vector.reverse_reverse]
  have : u * ρ (element (mulX_POLYVAL (ByteReverse H))) = γ H := by
    rw [mulX_POLYVAL, element_string, ← reverse, ← ρ_double (element (ByteReverse H)), mul_eq_multiple,
      additive_ext (f := (multiple r · (x 1 : Element).toNat 128)) (g := double r) (fun _ _ => multiple_xor ..)
        (double_xor r) (by decide +kernel)]
  refine γ_injective ?_
  simp only [γ_GHASH, ρ_POLYVAL, this, List.foldl_map, reverse]

end Standards.Rfc8452
