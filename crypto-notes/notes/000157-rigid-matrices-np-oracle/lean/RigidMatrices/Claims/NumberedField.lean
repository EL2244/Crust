import Mathlib

/-! # A finite field given by its tables

The large field has polynomially many elements, so the oracle can be asked for its tables of sums and products. -/

noncomputable section

namespace RigidMatrices.Claims

/-- The operations of a field whose elements are numbered. -/
structure FieldTables (size : ℕ) where
  (zero one : Fin size)
  (add mul : Fin size → Fin size → Fin size)
  (neg inv : Fin size → Fin size)

/-- The axioms of a field. -/
structure FieldTables.IsField {size : ℕ} (F : FieldTables size) : Prop where
  add_assoc : ∀ a b c, F.add (F.add a b) c = F.add a (F.add b c)
  zero_add : ∀ a, F.add F.zero a = a
  neg_add : ∀ a, F.add (F.neg a) a = F.zero
  mul_assoc : ∀ a b c, F.mul (F.mul a b) c = F.mul a (F.mul b c)
  mul_comm : ∀ a b, F.mul a b = F.mul b a
  one_mul : ∀ a, F.mul F.one a = a
  mul_inv : ∀ a, a ≠ F.zero → F.mul a (F.inv a) = F.one
  inv_zero : F.inv F.zero = F.zero
  mul_add : ∀ a b c, F.mul a (F.add b c) = F.add (F.mul a b) (F.mul a c)
  zero_ne_one : F.zero ≠ F.one

/-- Tables that satisfy the axioms of a field. -/
abbrev NumberedField (size : ℕ) : Type := {F : FieldTables size // F.IsField}

variable {size : ℕ} (F : NumberedField size)

/-- The field that they describe. -/
def Element (_ : NumberedField size) : Type := Fin size

instance : Fintype (Element F) := inferInstanceAs (Fintype (Fin size))

instance Element.field : Field (Element F) :=
  @Field.ofMinimalAxioms (Element F) ⟨F.1.add⟩ ⟨F.1.mul⟩ ⟨F.1.neg⟩ ⟨F.1.inv⟩ ⟨F.1.zero⟩ ⟨F.1.one⟩
    F.2.add_assoc F.2.zero_add F.2.neg_add F.2.mul_assoc F.2.mul_comm F.2.one_mul F.2.mul_inv F.2.inv_zero F.2.mul_add
    ⟨_, _, F.2.zero_ne_one⟩

theorem card_element : Fintype.card (Element F) = size := Fintype.card_fin size

/-- Every finite field has such tables. -/
theorem exists_numberedField (L : Type) [Field L] [Fintype L] :
    ∃ F : NumberedField (Fintype.card L), Nonempty (Element F ≃+* L) := by
  let e := (Fintype.equivFin L).symm
  let F : FieldTables (Fintype.card L) := ⟨e.symm 0, e.symm 1, fun a b => e.symm (e a + e b),
    fun a b => e.symm (e a * e b), fun a => e.symm (-e a), fun a => e.symm (e a)⁻¹⟩
  have laws : F.IsField := by
    simp only [F]
    exact ⟨by simp [add_assoc], by simp, by simp, by simp [mul_assoc], by simp [mul_comm], by simp,
      fun a ne => by simpa using mul_inv_cancel₀ (mt e.eq_symm_apply.2 ne), by simp, by simp [mul_add], by simp⟩
  exact ⟨⟨F, laws⟩,
    ⟨{ toEquiv := e, map_mul' _ _ := e.apply_symm_apply _, map_add' _ _ := e.apply_symm_apply _ }⟩⟩

end RigidMatrices.Claims
