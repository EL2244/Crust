import EssentialCovers.Basic

/-!
# Freezing variables (Section 2)

If some equations of a cover miss a vertex, then they miss a whole face, and the other equations have to cover it. The face is a
cube in its own right. We keep all `n` variables and give the frozen ones the coefficient `0`, so that there is no renumbering.
-/

open Finset

namespace EssentialCovers

variable {K : Type*} [Field K] {n : ℕ} {C D : Finset (Equation K n)} {e : Equation K n} {F : Finset (Fin n)} {x y : Fin n → K}

/-- The equation `e`, with the variables `F` replaced by their values in `x`. -/
def freeze (F : Finset (Fin n)) (x : Fin n → K) (e : Equation K n) : Equation K n where
  coeff i := if i ∈ F then 0 else e.coeff i
  rhs := e.rhs - ∑ i ∈ F, e.coeff i * x i

theorem holds_freeze : (freeze F x e).Holds y ↔ e.Holds (F.piecewise x y) := by
  simp only [Equation.Holds, freeze]
  rw [eq_sub_iff_add_eq, ← Fintype.sum_ite_mem F, ← sum_add_distrib]
  exact (sum_congr rfl fun i _ => by by_cases h : i ∈ F <;> simp [h]).congr_left

theorem vars_freeze : (freeze F x e).vars = e.vars \ F := by
  ext i
  simp [freeze, and_comm]

theorem involved_image_freeze : involved (C.image (freeze F x)) = involved C \ F := by
  simp only [involved, ← sup_eq_biUnion, sup_image, Function.comp_def, vars_freeze, Finset.sup_sdiff_right]

/-- A variable that an equation does not involve can be changed freely. -/
theorem Equation.Holds.congr (holds : e.Holds y) (agree : ∀ i, e.coeff i ≠ 0 → x i = y i) : e.Holds x :=
  (sum_congr rfl fun i _ => by by_cases h : e.coeff i = 0 <;> simp [h, agree i]).trans holds

/-- Suppose that the equations `D` miss the vertex `x`, and freeze their variables there. Then the rest of the cover is a cover. -/
theorem IsCover.freeze (cover : IsCover C) (vertex : x ∈ cube K n) (missed : ∀ e ∈ D, ¬ e.Holds x) :
    IsCover ((C \ D).image (freeze (involved D) x)) := by
  intro y hy
  obtain ⟨e, he, holds⟩ := cover ((involved D).piecewise x y) fun i =>
    piecewise_cases _ _ _ (fun b => b = 0 ∨ b = 1) (vertex i) (hy i)
  have outside : e ∉ D := fun h => missed e h <|
    holds.congr fun i hi => (piecewise_eq_of_mem _ _ _ (mem_involved.2 ⟨e, h, hi⟩)).symm
  exact ⟨_, mem_image_of_mem _ (mem_sdiff.2 ⟨he, outside⟩), holds_freeze.2 holds⟩

/-- A cover of the cube covers each face. -/
theorem IsCover.image_freeze (cover : IsCover C) (F : Finset (Fin n)) (vertex : x ∈ cube K n) :
    IsCover (C.image (EssentialCovers.freeze F x)) := fun y hy =>
  have ⟨_, he, holds⟩ := cover (F.piecewise x y) fun i => piecewise_cases _ _ _ (fun b => b = 0 ∨ b = 1) (vertex i) (hy i)
  ⟨_, mem_image_of_mem _ he, holds_freeze.2 holds⟩

/-- A crowded set of frozen equations comes from a set of equations with few variables outside `F`. It does no harm if freezing
has made some equations coincide. -/
theorem exists_unfrozen {c : ℕ} (h : ∃ J ⊆ C.image (freeze F x), #(involved J) + c ≤ c * #J) :
    ∃ J ⊆ C, #(involved J \ F) + c ≤ c * #J := by
  obtain ⟨_, frozen, crowded⟩ := h
  obtain ⟨J, subset, rfl⟩ := subset_image_iff.1 frozen
  rw [involved_image_freeze] at crowded
  exact ⟨J, subset, crowded.trans (Nat.mul_le_mul_left c card_image_le)⟩

end EssentialCovers
