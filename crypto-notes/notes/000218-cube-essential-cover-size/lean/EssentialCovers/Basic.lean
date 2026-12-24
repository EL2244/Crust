import EssentialCovers.Definitions

/-! # First facts about equations and covers -/

open Finset

namespace EssentialCovers

variable {K : Type*} [Field K] {n : ℕ} {C : Finset (Equation K n)} {e : Equation K n} {i : Fin n}

@[simp] theorem Equation.mem_vars : i ∈ e.vars ↔ e.coeff i ≠ 0 := by simp [Equation.vars]

@[simp] theorem mem_involved : i ∈ involved C ↔ ∃ e ∈ C, e.coeff i ≠ 0 := by simp [involved]

@[simp] theorem holds_sumEquation {c : K} {y : Fin n → K} : (sumEquation c).Holds y ↔ ∑ i, y i = c := by
  simp [sumEquation, Equation.Holds]

theorem indicator_mem_cube (P : Fin n → Prop) [DecidablePred P] : (fun i => if P i then 1 else 0) ∈ cube K n :=
  fun i => by by_cases h : P i <;> simp [h]

theorem not_isCover_iff : ¬ IsCover C ↔ ∃ y ∈ cube K n, ∀ e ∈ C, ¬ e.Holds y := by simp [IsCover]

theorem IsCover.nonempty (cover : IsCover C) : C.Nonempty := (cover 0 fun _ => .inl rfl).imp fun _ => And.left

theorem Crowded.nonempty (crowded : Crowded C) : C.Nonempty := card_pos.1 (by unfold Crowded at crowded; omega)

theorem IsEssentialCover.card_involved (h : IsEssentialCover C) : #(involved C) = n := by
  rw [eq_univ_of_forall fun i => mem_involved.2 (h.every_variable i), card_univ, Fintype.card_fin]

/-- No hyperplane is redundant if each has a vertex that lies on none of the others. -/
theorem irredundant_of_own_vertices (own : ∀ e ∈ C, ∃ y ∈ cube K n, ∀ e' ∈ C, e'.Holds y → e' = e) :
    ∀ D ⊂ C, ¬ IsCover D := by
  intro D proper cover
  obtain ⟨e, he, omitted⟩ := exists_of_ssubset proper
  obtain ⟨y, vertex, alone⟩ := own e he
  obtain ⟨e', he', holds⟩ := cover y vertex
  exact omitted (alone e' (proper.subset he') holds ▸ he')

end EssentialCovers
