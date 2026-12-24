import Standards.Fips197.Lemmas
import Theorems.Basic.Binary
import Mathlib.LinearAlgebra.Matrix.Notation

/-! What FIPS 197 asserts of bytes as polynomials and as elements of a field. -/
namespace Standards.Fips197
open Polynomial Matrix

theorem byte_example : byte #v[1, 0, 1, 0, 0, 0, 1, 1] = 0xa3 := by decide

/-- Each sequence of four bits as the left and as the right half of a byte. -/
theorem table1 :
    let sequences : List (Vector Bool 4) := [
      #v[0, 0, 0, 0], #v[0, 0, 0, 1], #v[0, 0, 1, 0], #v[0, 0, 1, 1],
      #v[0, 1, 0, 0], #v[0, 1, 0, 1], #v[0, 1, 1, 0], #v[0, 1, 1, 1],
      #v[1, 0, 0, 0], #v[1, 0, 0, 1], #v[1, 0, 1, 0], #v[1, 0, 1, 1],
      #v[1, 1, 0, 0], #v[1, 1, 0, 1], #v[1, 1, 1, 0], #v[1, 1, 1, 1]]
    sequences.map (fun s => byte (s ++ zeros 4)) =
      [0x00, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0x90, 0xa0, 0xb0, 0xc0, 0xd0, 0xe0, 0xf0] ∧
    sequences.map (fun s => byte (zeros 4 ++ s)) =
      [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f] := by
  decide +kernel

theorem polynomial_example : polynomial (byte #v[0, 1, 1, 0, 0, 0, 1, 1]) = X ^ 6 + X ^ 5 + X + 1 := by
  have : byte #v[0, 1, 1, 0, 0, 0, 1, 1] = .twoPow 8 6 ^^^ .twoPow 8 5 ^^^ .twoPow 8 1 ^^^ .twoPow 8 0 := by decide
  rw [this]; simp [polynomial_xor, polynomial_twoPow]

theorem polynomial_poly (b : Byte) : polynomial (poly b) = polynomial b := by
  ext i
  rw [coeff_polynomial, coeff_polynomial, poly, BitVec.getLsbD_append (x := 0#7)]
  split <;> simp [Nat.le_of_not_lt, *]

theorem polynomial_add (a b : Byte) : polynomial (a ^^^ b) = polynomial a + polynomial b ∧
    polynomial (a ^^^ b) = polynomial a - polynomial b ∧ a ^^^ a = 0x00 :=
  ⟨polynomial_xor a b, by rw [polynomial_xor, CharTwo.sub_eq_add], BitVec.xor_self⟩

theorem add_example :
    (polynomial 0x57#8 = X ^ 6 + X ^ 4 + X ^ 2 + X + 1 ∧ polynomial 0x83#8 = X ^ 7 + X + 1 ∧
      polynomial 0xd4#8 = X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 ∧ polynomial 0x57#8 + polynomial 0x83#8 = polynomial 0xd4#8) ∧
    (byte #v[0, 1, 0, 1, 0, 1, 1, 1] = 0x57 ∧ byte #v[1, 0, 0, 0, 0, 0, 1, 1] = 0x83 ∧
      byte #v[1, 1, 0, 1, 0, 1, 0, 0] = 0xd4) ∧ 0x57#8 ^^^ 0x83#8 = 0xd4#8 := by
  have a : 0x57#8 = .twoPow 8 6 ^^^ .twoPow 8 4 ^^^ .twoPow 8 2 ^^^ .twoPow 8 1 ^^^ .twoPow 8 0 := by decide
  have b : 0x83#8 = .twoPow 8 7 ^^^ .twoPow 8 1 ^^^ .twoPow 8 0 := by decide
  have c : 0xd4#8 = .twoPow 8 7 ^^^ .twoPow 8 6 ^^^ .twoPow 8 4 ^^^ .twoPow 8 2 := by decide
  refine ⟨⟨?_, ?_, ?_, (polynomial_xor ..).symm⟩, by decide, by decide⟩
  · rw [a]; simp [polynomial_xor, polynomial_twoPow]
  · rw [b]; simp [polynomial_xor, polynomial_twoPow]
  · rw [c]; simp [polynomial_xor, polynomial_twoPow]

theorem polynomial_m : polynomial m = X ^ 8 + X ^ 4 + X ^ 3 + X + 1 ∧ polynomial m = modulus 0x1b#8 := by
  have hm : m = .twoPow 15 8 ^^^ .twoPow 15 4 ^^^ .twoPow 15 3 ^^^ .twoPow 15 1 ^^^ .twoPow 15 0 := by decide
  have hr : 0x1b#8 = .twoPow 8 4 ^^^ .twoPow 8 3 ^^^ .twoPow 8 1 ^^^ .twoPow 8 0 := by decide
  rw [modulus, hm, hr]
  simp [polynomial_xor, polynomial_twoPow, add_assoc]

theorem polynomial_mul (b c : Byte) : polynomial (b • c) = polynomial b * polynomial c %ₘ polynomial m := by
  rw [mul_eq_multiple, polynomial_m.2]; exact Standards.polynomial_mul ..

theorem XTIMES_example :
    let products : Bytes := [0x57, 0xae, 0x47, 0x8e, 0x07, 0x0e, 0x1c, 0x38]
    [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80].map (0x57 • ·) = products ∧
      products.dropLast.map XTIMES = products.tail := by
  decide +kernel

theorem mul_example : (0x13 : Byte) = 0x10 ^^^ 0x02 ^^^ 0x01 ∧ 0x57 • 0x13 = 0x57 ^^^ 0xae ^^^ 0x07 ∧
    0x57 • 0x13 = 0xfe := by
  decide +kernel

theorem polynomial_Rcon (j h) : polynomial (Rcon j h)[0] = X ^ (j - 1) %ₘ polynomial m := by
  have x : polynomial 0x02#8 = X := (polynomial_twoPow (n := 8) (i := 1) (by decide)).trans (pow_one _)
  have power (n : ℕ) : residue 0x1b#8 (pow 0x02 n) = .mk _ (X ^ n) := by
    induction n with
    | zero => rw [pow_zero, map_one]; exact residue_one _ (by decide)
    | succ n ih => rw [pow, mul_eq_multiple, residue_mul, ih, pow_succ, map_mul, residue]; exact congrArg _ (congrArg _ x)
  rw [(Rcon_eq j h).1, polynomial_m.2]
  exact ((modByMonic_eq_self_iff (monic_modulus _)).2 (degree_modulus 0x1b#8 ▸ degree_polynomial _)).symm.trans
    (modByMonic_eq_of_dvd_sub (monic_modulus _) (AdjoinRoot.mk_eq_mk.1 (power _)))

theorem irreducible_m : Irreducible (polynomial m) :=
  polynomial_m.2 ▸ irreducible_modulus 0x1b#8 0x51 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The bytes with `⊕` and `•` are Mathlib's field of 256 elements. -/
theorem exists_galoisField : ∃ φ : Byte ≃ GaloisField 2 8, ∀ b c, φ (b ^^^ c) = φ b + φ c ∧ φ (b • c) = φ b * φ c := by
  simpa only [mul_eq_multiple] using Standards.exists_galoisField 0x1b#8 (polynomial_m.2 ▸ irreducible_m)

theorem inverse_iff (a b : Byte) (h : b ≠ 0x00) :
    a = inverse b h ↔ ∃ c, polynomial b * polynomial a + polynomial m * c = 1 := by
  have : b • a = 0x01 ↔ ∃ c, polynomial b * polynomial a + polynomial m * c = 1 := by
    rw [← (residue_bijective 0x1b#8).1.eq_iff, mul_eq_multiple, residue_mul, residue_one _ (by decide), residue, residue,
      ← map_mul, ← map_one (AdjoinRoot.mk _), AdjoinRoot.mk_eq_mk, polynomial_m.2]
    exact ⟨fun ⟨c, e⟩ => ⟨-c, by linear_combination e⟩, fun ⟨c, e⟩ => ⟨-c, by linear_combination e⟩⟩
  exact ⟨fun e => this.1 (e ▸ mul_inverse b h), fun e => inverse_unique b a h (this.2 e)⟩

private theorem row (v : Vector Byte 4) : v.toList = [v[0], v[1], v[2], v[3]] := by
  rw [show v = #v[v[0], v[1], v[2], v[3]] from Word.ext rfl rfl rfl rfl]; rfl

theorem SHIFTROWS_rotate (s : State) (r : Fin 4) : (SHIFTROWS s)[r].toList = s[r].toList.rotateLeft r := by
  rw [row, row s[r]]; fin_cases r <;> simp [SHIFTROWS, List.rotateLeft]

theorem INVSHIFTROWS_rotate (s : State) (r : Fin 4) : (INVSHIFTROWS s)[r].toList = s[r].toList.rotateRight r := by
  rw [row, row s[r]]; fin_cases r <;> simp [INVSHIFTROWS, List.rotateRight]

/-! In the rest, `φ` is any identification of the bytes with a field, such as `exists_galoisField` gives. -/

variable {F : Type} [Field F] (φ : Byte ≃ F) (hφ : ∀ b c, φ (b ^^^ c) = φ b + φ c ∧ φ (b • c) = φ b * φ c)
include hφ

theorem inverse_eq (b : Byte) (h : b ≠ 0x00) : φ (inverse b h) = (φ b)⁻¹ ∧ φ (inverse b h) = φ b ^ 254 := by
  have zero : φ 0 = 0 := by simpa using (hφ 0 0).1
  have one : φ 1 = 1 := mul_left_cancel₀ (a := φ 1) (by rw [← zero, φ.injective.ne_iff]; decide)
    (by rw [← (hφ ..).2, Fips197.mul_one, mul_one])
  have power (n : ℕ) : φ (pow b n) = φ b ^ n := by
    induction n with
    | zero => rw [pow_zero]; exact one
    | succ n ih => rw [pow, (hφ ..).2, ih, pow_succ]
  exact ⟨eq_inv_of_mul_eq_one_right (by rw [← (hφ ..).2, mul_inverse]; exact one), power 254⟩

/-- The S-box is inversion in the field, where `0⁻¹ = 0`, followed by an affine map over GF(2). -/
theorem SBOX_affine (b : Byte) :
    (fun i : Fin 8 => bit (SBOX b)[i]) =
      !![1, 0, 0, 0, 1, 1, 1, 1;
         1, 1, 0, 0, 0, 1, 1, 1;
         1, 1, 1, 0, 0, 0, 1, 1;
         1, 1, 1, 1, 0, 0, 0, 1;
         1, 1, 1, 1, 1, 0, 0, 0;
         0, 1, 1, 1, 1, 1, 0, 0;
         0, 0, 1, 1, 1, 1, 1, 0;
         0, 0, 0, 1, 1, 1, 1, 1] *ᵥ (fun i : Fin 8 => bit (φ.symm (φ b)⁻¹)[i]) + ![1, 1, 0, 0, 0, 1, 1, 0] := by
  have : φ.symm (φ b)⁻¹ = if h : b = 0x00 then 0x00 else inverse b := by
    rw [φ.symm_apply_eq]
    split
    next h => rw [h, show φ 0x00 = 0 by simpa using (hφ 0 0).1, _root_.inv_zero]
    next h => exact (inverse_eq φ hφ b h).1.symm
  rw [SBOX, ← this]
  generalize φ.symm _ = x
  have bit_not (a : Bool) : bit (!a) = bit a + 1 := by cases a <;> decide
  ext i
  fin_cases i <;> simp [getElem_byte, Standards.mod, bit_xor, bit_not, dotProduct, Fin.sum_univ_eight] <;> ring

theorem mulWord_matrix (a b : Word) :
    (fun i : Fin 4 => φ (mulWord a b)[i]) =
      (!![a[0], a[3], a[2], a[1];
          a[1], a[0], a[3], a[2];
          a[2], a[1], a[0], a[3];
          a[3], a[2], a[1], a[0]].map φ) *ᵥ fun i : Fin 4 => φ b[i] := by
  ext i; fin_cases i <;> simp [mulWord, hφ, mulVec, dotProduct, Fin.sum_univ_four]

theorem MIXCOLUMNS_matrix (s : State) (c : Fin 4) :
    (fun r : Fin 4 => φ (MIXCOLUMNS s)[r][c]) =
      (!![0x02, 0x03, 0x01, 0x01;
          0x01, 0x02, 0x03, 0x01;
          0x01, 0x01, 0x02, 0x03;
          0x03, 0x01, 0x01, 0x02].map φ) *ᵥ fun r : Fin 4 => φ s[r][c] := by
  simpa [MIXCOLUMNS] using mulWord_matrix φ hφ #v[0x02, 0x01, 0x01, 0x03] (columns s)[c]

theorem INVMIXCOLUMNS_matrix (s : State) (c : Fin 4) :
    (fun r : Fin 4 => φ (INVMIXCOLUMNS s)[r][c]) =
      (!![0x0e, 0x0b, 0x0d, 0x09;
          0x09, 0x0e, 0x0b, 0x0d;
          0x0d, 0x09, 0x0e, 0x0b;
          0x0b, 0x0d, 0x09, 0x0e].map φ) *ᵥ fun r : Fin 4 => φ s[r][c] := by
  simpa [INVMIXCOLUMNS] using mulWord_matrix φ hφ #v[0x0e, 0x09, 0x0d, 0x0b] (columns s)[c]

end Standards.Fips197
