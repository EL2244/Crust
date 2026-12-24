import Theorems.BinaryField.Spaced
import Mathlib.Tactic.NormNum.Prime

/-! The reduction polynomials of SEC 1, 2.1.2, and SP 800-186, 3.3, are irreducible. -/
namespace Standards
open Polynomial

private theorem modulus_ofNat {m n : ℕ} (h : n < 2 ^ m) : modulus (.ofNat m n) = X ^ m + polynomialOfNat n := by
  rw [modulus, ← polynomialOfNat_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem pow (k : ℕ) : polynomialOfNat (2 ^ k) = X ^ k := by
  rw [← Nat.one_shiftLeft, polynomialOfNat_shiftLeft, polynomialOfNat_one, mul_one]

private theorem lt {a e : ℕ} (h : a < e) : 2 ^ a < 2 ^ e := Nat.pow_lt_pow_right one_lt_two h

theorem modulus_trinomial {m k : ℕ} (h : k < m) : modulus (.ofNat m (2 ^ k ^^^ 1)) = X ^ m + X ^ k + 1 := by
  rw [modulus_ofNat (Nat.xor_lt_two_pow (lt h) (Nat.one_lt_two_pow (by omega))), polynomialOfNat_xor, pow, polynomialOfNat_one,
    add_assoc]

theorem modulus_pentanomial {m a b c : ℕ} (h : c < b ∧ b < a ∧ a < m) :
    modulus (.ofNat m (2 ^ a ^^^ 2 ^ b ^^^ 2 ^ c ^^^ 1)) = X ^ m + X ^ a + X ^ b + X ^ c + 1 := by
  rw [modulus_ofNat (by repeat' first | apply Nat.xor_lt_two_pow | exact lt (by omega) | exact lt (a := 0) (by omega))]
  simp only [polynomialOfNat_xor, pow, polynomialOfNat_one, add_assoc]

theorem modulus163 : modulus (2 ^ 7 + 2 ^ 6 + 2 ^ 3 + 1 : BitVec 163) = X ^ 163 + X ^ 7 + X ^ 6 + X ^ 3 + 1 := by
  rw [← modulus_pentanomial (by decide)]; exact congrArg modulus (by decide +kernel)
instance irreducible163 : Fact (Irreducible (modulus (2 ^ 7 + 2 ^ 6 + 2 ^ 3 + 1 : BitVec 163))) :=
  ⟨irreducible_of_fixesZ (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem modulus233 : modulus (2 ^ 74 + 1 : BitVec 233) = X ^ 233 + X ^ 74 + 1 := by
  rw [← modulus_trinomial (by decide)]; exact congrArg modulus (by decide +kernel)
instance irreducible233 : Fact (Irreducible (modulus (2 ^ 74 + 1 : BitVec 233))) :=
  ⟨irreducible_of_fixesZ (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem modulus239' : modulus (2 ^ 158 + 1 : BitVec 239) = X ^ 239 + X ^ 158 + 1 := by
  rw [← modulus_trinomial (by decide)]; exact congrArg modulus (by decide +kernel)
instance irreducible239' : Fact (Irreducible (modulus (2 ^ 158 + 1 : BitVec 239))) :=
  ⟨irreducible_of_fixesZ (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem modulus239 : modulus (2 ^ 36 + 1 : BitVec 239) = X ^ 239 + X ^ 36 + 1 := by
  rw [← modulus_trinomial (by decide)]; exact congrArg modulus (by decide +kernel)
instance irreducible239 : Fact (Irreducible (modulus (2 ^ 36 + 1 : BitVec 239))) :=
  ⟨irreducible_of_fixesZ (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem modulus283 : modulus (2 ^ 12 + 2 ^ 7 + 2 ^ 5 + 1 : BitVec 283) = X ^ 283 + X ^ 12 + X ^ 7 + X ^ 5 + 1 := by
  rw [← modulus_pentanomial (by decide)]; exact congrArg modulus (by decide +kernel)
instance irreducible283 : Fact (Irreducible (modulus (2 ^ 12 + 2 ^ 7 + 2 ^ 5 + 1 : BitVec 283))) :=
  ⟨irreducible_of_fixesZ (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem modulus409 : modulus (2 ^ 87 + 1 : BitVec 409) = X ^ 409 + X ^ 87 + 1 := by
  rw [← modulus_trinomial (by decide)]; exact congrArg modulus (by decide +kernel)
instance irreducible409 : Fact (Irreducible (modulus (2 ^ 87 + 1 : BitVec 409))) :=
  ⟨irreducible_of_fixesZ (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem modulus571 : modulus (2 ^ 10 + 2 ^ 5 + 2 ^ 2 + 1 : BitVec 571) = X ^ 571 + X ^ 10 + X ^ 5 + X ^ 2 + 1 := by
  rw [← modulus_pentanomial (by decide)]; exact congrArg modulus (by decide +kernel)
instance irreducible571 : Fact (Irreducible (modulus (2 ^ 10 + 2 ^ 5 + 2 ^ 2 + 1 : BitVec 571))) :=
  ⟨irreducible_of_fixesZ (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

end Standards
