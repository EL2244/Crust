import RandomWiring.Codewords

/-!
# Pairs of permutations

The word at a port on a double path depends on the value `B` of the formula and on the word `u` at the entry port. For
each `B` it is a permutation of `u`, so it is described by a pair of permutations. A node acts on these pairs by a
translation, a *shear*, a multiplication and the S-box. Only the S-box can change their signs.
-/

noncomputable section
namespace RandomWiring
open Complexity Equiv Equiv.Perm

variable {F : Type} [Words F] {a : ℕ} {S : Perm F} {M : Matrix (Fin a) (Fin a) F}

/-! ## Affine maps are even -/

theorem Admissible.eight_le (admissible : Admissible S M) : 8 ≤ Fintype.card F :=
  (Nat.pow_le_pow_right two_pos admissible.three_le_width).trans card_word.ge

theorem Admissible.sign_translation (admissible : Admissible S M) (d : F) : sign (Equiv.addRight d) = 1 := by
  rw [← mem_alternatingGroup, ← admissible.alternating]
  exact Subgroup.subset_closure (.inl ⟨d, rfl⟩)

/-- Multiplication by a word, or the identity if that word is zero. -/
def scaling (c : F) : Perm F := if zero : c = 0 then 1 else Equiv.mulLeft₀ c zero

theorem scaling_apply {c : F} (nonzero : c ≠ 0) (x : F) : scaling c x = c * x := by
  rw [scaling, dite_eq_right nonzero]
  rfl

/-- A multiplication is even, because every word is a square. -/
theorem sign_scaling (c : F) : sign (scaling c) = 1 := by
  obtain ⟨root, rfl⟩ := isSquare_of_charTwo' c
  by_cases zero : root = 0
  · simp [scaling, zero]
  have square : scaling (root * root) = scaling root * scaling root := Equiv.ext fun x => by
    rw [Perm.mul_apply, scaling_apply zero, scaling_apply zero, scaling_apply (mul_ne_zero zero zero), mul_assoc]
  rw [square, Perm.sign_mul, Int.units_mul_self]

/-! ## Pairs -/

/-- `P B u` is the word at a port if the formula has the value `B` and the entry port has the word `u`. A permutation
`g` of the words turns the pair `P` into `g • P`. -/
abbrev Pair (F : Type) : Type := F2 → Perm F

namespace Pair

/-- The pair with the given components. -/
def of (π π' : Perm F) : Pair F := fun B => if B = 0 then π else π'

omit [Words F] in
@[simp] theorem of_zero (π π' : Perm F) : of π π' 0 = π := rfl

omit [Words F] in
@[simp] theorem of_one (π π' : Perm F) : of π π' 1 = π' := rfl

omit [Words F] in
theorem ext {P Q : Pair F} (zero : ∀ u, P 0 u = Q 0 u) (one : ∀ u, P 1 u = Q 1 u) : P = Q := by
  funext B
  rcases F2.eq_zero_or_one B with rfl | rfl
  · exact Equiv.ext zero
  · exact Equiv.ext one

omit [Words F] in
theorem smul_of (g π π' : Perm F) : g • of π π' = of (g * π) (g * π') := ext (fun _ => rfl) fun _ => rfl

/-- The paper's `R_λ`. It translates the second word by `l` times the difference that the two words have at `u = 0`. -/
def shear (l : F) (P : Pair F) : Pair F := fun B => Equiv.addRight (l * (P 0 0 + P B 0)) * P B

@[simp] theorem shear_apply (l : F) (P : Pair F) (B : F2) (u : F) : shear l P B u = P B u + l * (P 0 0 + P B 0) := rfl

/-- A shear multiplies the difference at `u = 0` by `1 + l`. -/
theorem shear_difference (l : F) (P : Pair F) (B : F2) :
    shear l P 0 0 + shear l P B 0 = (1 + l) * (P 0 0 + P B 0) := by
  rw [shear_apply, shear_apply, CharTwo.add_self_eq_zero]
  ring

theorem shear_injective {l : F} (ne_one : l ≠ 1) : Function.Injective (shear l) := by
  intro P Q same
  refine funext fun B => Equiv.ext fun u => ?_
  have difference : P 0 0 + P B 0 = Q 0 0 + Q B 0 :=
    mul_left_cancel₀ (mt CharTwo.add_eq_zero.1 ne_one.symm) (by rw [← shear_difference, ← shear_difference, same])
  have words : shear l P B u = shear l Q B u := by rw [same]
  rwa [shear_apply, shear_apply, difference, add_left_inj] at words

/-- The *sign class* `ε`: the two words differ at `u = 0`, and both permutations have the sign `ε`. -/
def InClass (ε : ℤˣ) (P : Pair F) : Prop := P 0 0 ≠ P 1 0 ∧ ∀ B, sign (P B) = ε

theorem inClass_smul {g : Perm F} {P : Pair F} {ε : ℤˣ} : InClass (sign g * ε) (g • P) ↔ InClass ε P := by
  simp [InClass]

theorem inClass_shear (admissible : Admissible S M) {l : F} (ne_one : l ≠ 1) {P : Pair F} {ε : ℤˣ} :
    InClass ε (shear l P) ↔ InClass ε P := by
  refine and_congr (not_congr ?_)
    (forall_congr' fun B => by rw [shear, Perm.sign_mul, admissible.sign_translation, one_mul])
  rw [← CharTwo.add_eq_zero, shear_difference, mul_eq_zero, CharTwo.add_eq_zero, CharTwo.add_eq_zero]
  exact or_iff_right ne_one.symm

/-- Two affine images of permutations of the sign `ε` that differ at `u = 0` form a pair in the class `ε`. -/
theorem exists_affine (admissible : Admissible S M) {ε : ℤˣ} (π : F2 → Perm F) (signs : ∀ B, sign (π B) = ε)
    (agree : π 0 0 = π 1 0) {c : F} (nonzero : c ≠ 0) (d : F2 → F) (differ : d 0 ≠ d 1) :
    ∃ P : Pair F, InClass ε P ∧ ∀ B u, P B u = c * π B u + d B := by
  refine ⟨fun B => Equiv.addRight (d B) * scaling c * π B, ⟨?_, fun B => ?_⟩, fun B u => ?_⟩
  · simpa [agree] using differ
  · simp only [Perm.sign_mul, admissible.sign_translation, sign_scaling, signs, one_mul]
  · simp [scaling_apply nonzero]

end Pair
end RandomWiring
