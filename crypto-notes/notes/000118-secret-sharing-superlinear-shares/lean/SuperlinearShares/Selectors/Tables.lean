import SuperlinearShares.Structures

/-!
# The access structures of the superlinear bound

This is Definition 10.3. The first structure has a table built into it, and the second is explicit.
-/

namespace SuperlinearShares

open Finset

/-- `Γ_f` of Definition 10.3. The position says how many parties of `Y` are needed, and the table `f` says which
sets of that size will do. -/
def tableStructure (m d : ℕ) (f : Finset (Fin (2 * m)) → Bool) : AccessStructure (Party m (2 * m)) where
  Authorized A := ∃ (a b : Fin m) (Z : Finset (Fin (2 * m))), #Z = (a + b).val + d ∧ f Z ∧ coalition a b Z ⊆ A
  mono _ _ h := fun ⟨a, b, Z, size, accepted, sub⟩ => ⟨a, b, Z, size, accepted, sub.trans h⟩
  not_empty := by simp [coalition, selectors]

/-- `Γ^sum` of Definition 10.3. There is one more party `.inr c` for each residue `c` modulo `2m`, and a subset of `Y`
of the right size needs the party whose number is its sum. -/
def sumStructure (m d : ℕ) : AccessStructure (Party m (2 * m) ⊕ Fin (2 * m)) where
  Authorized A := ∃ (a b : Fin m) (Z : Finset (Fin (2 * m))) (c : Fin (2 * m)),
    #Z = (a + b).val + d ∧ (∑ j ∈ Z, j.val) % (2 * m) = c.val ∧ .inr c ∈ A ∧ ∀ v ∈ coalition a b Z, .inl v ∈ A
  mono _ _ h := fun ⟨a, b, Z, c, size, sum, hc, sub⟩ => ⟨a, b, Z, c, size, sum, h hc, fun v hv => h (sub v hv)⟩
  not_empty := by simp

end SuperlinearShares
