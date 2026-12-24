import RangeAvoidance.Fields.Residue

/-!
# The field of `2 ^ r` elements

A field of `2 ^ r` elements is described by an irreducible polynomial of degree `r` over `F₂`, and consists of the residues
modulo that polynomial. The algorithm finds these polynomials with its oracle, and hands them to every procedure
(Section 6.2).
-/

noncomputable section

namespace RangeAvoidance

open Complexity Polynomial

/-- An irreducible polynomial of degree `r`, given by its lower coefficients. -/
abbrev Modulus (r : ℕ) : Type := {f : Str r // Irreducible (monicWith f)}

/-- Irreducible polynomials of the degrees `1, …, n`. -/
abbrev Moduli (n : ℕ) : Type := ∀ r : Fin n, Modulus (r.val + 1)

instance {r : ℕ} (f : Modulus r) : Fact (Irreducible (monicWith f.1)) := ⟨f.2⟩

/-- The field that an irreducible polynomial describes. -/
abbrev GF {r : ℕ} (f : Modulus r) : Type := Residue f.1

theorem natDegree_monicWith {r : ℕ} (f : Str r) : (monicWith f).natDegree = r :=
  natDegree_eq_of_degree_eq_some (degree_monicWith f)

theorem Modulus.pos {r : ℕ} (f : Modulus r) : 0 < r := natDegree_monicWith f.1 ▸ f.2.natDegree_pos

variable {α : Type} {e : α → Tree} {r : α → ℕ} {f : ∀ a, Modulus (r a)} {x : ∀ a, GF (f a)}

/-- The inverse of `x` is `x ^ (2 ^ r - 2)`. -/
theorem GF.ptime_inv (hf : PTime e f) (hx : PTime e x) : PTime e fun a => (x a)⁻¹ := by
  have hr : PTime e r := .of_listed_fin hf.subtypeVal.listed
  have mul := pmul_residue hf.subtypeVal
  have half := ptime_pow_two_pow_sub_one (k := fun a => r a - 1) mul hx (by ptime)
  refine (PTime.ite (.eq hx (padd_residue hf.subtypeVal).zero) hx (.mul mul half half)).congr fun a => ?_
  split
  · next zero => rw [zero, inv_zero]
  · next ne =>
    refine inv_eq_of_mul_eq_one_left ?_
    have := Nat.two_pow_pred_add_two_pow_pred (f a).pos
    have := Nat.two_pow_pos (r a - 1)
    rw [← pow_add, ← pow_succ, ← FiniteField.pow_card_sub_one_eq_one _ ne, Residue.card]
    congr 1
    omega

end RangeAvoidance
