import RandomWiring.Definitions.Basic

/-! # The field with sixteen elements, in a form with which Lean's kernel can compute -/

namespace RandomWiring

/-- A polynomial over the field with two elements, modulo `x⁴ + x + 1`. Its coefficients are the bits of `digit`. -/
structure Nibble where
  digit : Fin 16
  deriving DecidableEq

namespace Nibble

/-- The last hexadecimal digit of `n`. -/
def of (n : ℕ) : Nibble := ⟨n.mod 16, n.mod_lt (by decide)⟩

instance : Fintype Nibble := .ofEquiv (Fin 16) ⟨mk, digit, fun _ => rfl, fun _ => rfl⟩

/-- The product of two polynomials, the first of which has degree below 4. -/
def polynomialProduct (f g : ℕ) : ℕ :=
  Nat.xor (Nat.xor ((f.land 1).mul g) ((f.land 2).mul g)) (Nat.xor ((f.land 4).mul g) ((f.land 8).mul g))

/-- Replaces `x⁴` by `x + 1` in a polynomial of degree below 7. -/
def reduce (f : ℕ) : Nibble := of (f.xor (Nat.xor (f.div 16) ((f.div 16).mul 2)))

instance : Zero Nibble := ⟨of 0⟩
instance : One Nibble := ⟨of 1⟩
instance : Add Nibble := ⟨fun f g => of (Nat.xor f.digit g.digit)⟩
instance : Neg Nibble := ⟨id⟩
instance : Mul Nibble := ⟨fun f g => reduce (polynomialProduct f.digit g.digit)⟩

/-- The sixteen inverses are the digits of one number. -/
instance : Inv Nibble := ⟨fun f => of (Nat.shiftRight 0x834a5c2f67bde910 (Nat.mul 4 f.digit))⟩

instance : Field Nibble :=
  .ofMinimalAxioms Nibble (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨0, 1, by decide +kernel⟩

instance : Words Nibble where
  width := 4
  toBits :=
    { toFun := fun f i => if f.digit.val.testBit i then 1 else 0
      invFun := fun b => of ((b 0).val + 2 * (b 1).val + 4 * (b 2).val + 8 * (b 3).val)
      left_inv := by intro f; revert f; decide +kernel
      right_inv := by intro b; revert b; decide +kernel
      map_add' := by decide +kernel }

/-- A set of words as sixteen bits, so that the kernel sees in one pass whether it has them all. -/
def mask (words : Multiset Nibble) : ℕ := (words.map fun f => Nat.pow 2 f.digit).fold (· ||| ·) 0

theorem mem_of_mask {words : Multiset Nibble} (full : mask words = 2 ^ 16 - 1) (f : Nibble) : f ∈ words := by
  have set : (mask words).testBit f.digit := by rw [full, Nat.testBit_two_pow_sub_one]; exact decide_eq_true f.digit.2
  clear full
  induction words using Multiset.induction with
  | empty => simp [mask] at set
  | cons g words ih =>
    rw [mask, Multiset.map_cons, Multiset.fold_cons_left, Nat.testBit_or, Bool.or_eq_true, Nat.pow_eq,
      Nat.testBit_two_pow, decide_eq_true_eq] at set
    exact Multiset.mem_cons.2 (set.imp (fun same => congrArg mk (Fin.ext same.symm)) ih)

end Nibble
end RandomWiring
