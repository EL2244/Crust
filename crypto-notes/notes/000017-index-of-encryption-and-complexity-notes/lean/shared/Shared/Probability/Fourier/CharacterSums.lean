import Shared.Probability.Fourier.Characters

/-! # Sums of characters, and the characters of `Rⁿ` -/

noncomputable section

open Finset ComplexConjugate

namespace ZMod
variable {N : ℕ} [NeZero N]

theorem stdAddChar_eq_exp_val (j : ZMod N) : stdAddChar j = Complex.exp (2 * Real.pi * Complex.I * j.val / N) :=
  toCircle_apply j
theorem stdAddChar_eq_one_iff {j : ZMod N} : stdAddChar j = 1 ↔ j = 0 :=
  (isPrimitive_stdAddChar N).zmod_char_eq_one_iff N j

end ZMod

namespace AddChar

variable {G M R ι : Type*} [AddCommGroup G]

section Algebra
variable [CommMonoid M]

@[simp] theorem dot_apply [CommRing R] [Fintype ι] (ψ : AddChar R M) (y x : ι → R) : ψ.dot y x = ψ (y ⬝ᵥ x) := rfl
@[simp] theorem dot_zero [CommRing R] [Fintype ι] (ψ : AddChar R M) : ψ.dot (0 : ι → R) = 1 := by ext; simp
theorem map_sum_eq_prod (ψ : AddChar G M) (s : Finset ι) (a : ι → G) : ψ (∑ i ∈ s, a i) = ∏ i ∈ s, ψ (a i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s h ih => rw [sum_cons, prod_cons, map_add_eq_mul, ih]
theorem map_neg_mul_self (ψ : AddChar G M) (a : G) : ψ (-a) * ψ a = 1 := by
  rw [← map_add_eq_mul, neg_add_cancel, map_zero_eq_one]
end Algebra

/-- The sum of a character, with the trivial character written `1`. -/
theorem sum_eq_ite_eq_one [Fintype G] [CommRing M] [IsDomain M] (ψ : AddChar G M) [Decidable (ψ = 1)] :
    ∑ x, ψ x = if ψ = 1 then (Fintype.card G : M) else 0 := by
  split_ifs with h
  exacts [sum_eq_card_of_eq_one h, sum_eq_zero_of_ne_one h]
theorem map_sub_eq_mul_conj [Finite G] (ψ : AddChar G ℂ) (a b : G) : ψ (a - b) = ψ a * conj (ψ b) := by
  rw [sub_eq_add_neg, map_add_eq_mul, map_neg_eq_conj]
/-- Distinct characters are orthogonal. -/
theorem sum_mul_conj [Fintype G] (ψ χ : AddChar G ℂ) [Decidable (ψ = χ)] :
    ∑ x, ψ x * conj (χ x) = if ψ = χ then (Fintype.card G : ℂ) else 0 := by
  simpa only [mul_apply, inv_apply, map_neg_eq_conj, mul_inv_eq_one] using sum_eq_ite_eq_one (ψ * χ⁻¹)
theorem exists_isPrimitive (F : Type*) [Field F] [Finite F] : ∃ ψ : AddChar F ℂ, ψ.IsPrimitive :=
  ⟨_, FiniteField.primitiveChar_to_Complex_isPrimitive F⟩

namespace IsPrimitive
variable [CommRing R] [Fintype ι] {ψ : AddChar R ℂ} (h : ψ.IsPrimitive)
include h

theorem dot_injective : Function.Injective (ψ.dot : (ι → R) → _) := fun a b e => funext fun i => by
  classical
  exact to_mulShift_inj_of_isPrimitive h (AddChar.ext _ _ fun x => by simpa using DFunLike.congr_fun e (Pi.single i x))
theorem dot_eq_one_iff {y : ι → R} : ψ.dot y = 1 ↔ y = 0 := by rw [← dot_zero ψ, h.dot_injective.eq_iff]
theorem mulShift_bijective [Fintype R] : Function.Bijective ψ.mulShift :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨to_mulShift_inj_of_isPrimitive h, card_eq.symm⟩
/-- Every character of `Rⁿ` is `x ↦ ψ ⟨y, x⟩` for exactly one `y`. -/
theorem dot_bijective [Fintype R] : Function.Bijective (ψ.dot : (ι → R) → _) := by
  classical
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨h.dot_injective, card_eq.symm⟩

variable [Fintype R] {V : Type*} [AddCommMonoid V]

/-- A sum over the characters of `R` is a sum over `R`. -/
theorem sum_comp_mulShift (F : AddChar R ℂ → V) : ∑ r, F (ψ.mulShift r) = ∑ χ, F χ :=
  Fintype.sum_bijective _ h.mulShift_bijective _ _ fun _ => rfl
/-- A sum over the characters of `Rⁿ` is a sum over `Rⁿ`. -/
theorem sum_comp_dot [DecidableEq ι] (F : AddChar (ι → R) ℂ → V) : ∑ y, F (ψ.dot y) = ∑ χ, F χ :=
  Fintype.sum_bijective _ h.dot_bijective _ _ fun _ => rfl
theorem sum_dotProduct [DecidableEq ι] (y : ι → R) [Decidable (y = 0)] :
    ∑ x, ψ (y ⬝ᵥ x) = if y = 0 then (Fintype.card R : ℂ) ^ Fintype.card ι else 0 := by
  split_ifs with hy
  · simp [hy]
  · exact sum_eq_zero_of_ne_one (mt h.dot_eq_one_iff.1 hy)

end IsPrimitive

end AddChar
