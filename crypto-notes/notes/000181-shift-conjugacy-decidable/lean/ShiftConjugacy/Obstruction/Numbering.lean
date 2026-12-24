import Mathlib
/-!
The sign-gyration numbers of a step depend on an order of the vertices. So we fix a numbering of every finite type. On
`Fin n` it is the usual one, which is the one that a program sees.
-/
namespace ShiftConjugacy.SignGyration
variable {ι : Type} [Fintype ι]

open Classical in
noncomputable def numbering (ι : Type) [Fintype ι] : ι ≃ Fin (Fintype.card ι) :=
  if h : ι = Fin (Fintype.card ι) then .cast h else Fintype.equivFin ι

/-- The number of a vertex. -/
noncomputable def number (ι : Type) [Fintype ι] : ι ↪ ℕ := (numbering ι).toEmbedding.trans Fin.valEmbedding

theorem number_lt (i : ι) : number ι i < Fintype.card ι := (numbering ι i).2

theorem number_fin {n : ℕ} (i : Fin n) : number (Fin n) i = i := by
  have cast {m} (e : n = m) : (Equiv.cast (congrArg Fin e) i : ℕ) = i := by subst e; rfl
  rw [number, numbering, dite_eq_left (congrArg Fin (Fintype.card_fin n).symm)]
  exact cast (Fintype.card_fin n).symm

end ShiftConjugacy.SignGyration
