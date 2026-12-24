import BeyondAlekhnovich.Conventions.Families

/-!
# Admissible families (Definition 13.1)
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

variable {ι J X X' R C C' : Type} [Fintype J] [Fintype X] [Fintype X'] [Fintype R] [Fintype C] [Fintype C']

/-- `E = L ⋆ W + F`, where `F` is thin noise and `W` is shorter than `E` by the factor `ε`. The first term is given by
the matrix `M` that has one row for each horizontal strip `(j, x)` of a member. -/
def Admissible (ε : ℝ) (E : Fam J (X × R) C) : Prop :=
  ∃ (M : J × X → R × C → F2) (F : Fam J (X × R) C), Narrow ε M ∧ Thin ε F ∧ ∀ j r c, E j r c = M (j, r.1) (r.2, c) + F j r c

namespace Admissible
variable {ε ε' : ℝ} {E E' : Fam J (X × R) C}

theorem of_thin (hε : 0 ≤ ε) (h : Thin ε E) : Admissible ε E := ⟨0, E, .zero hε, h, by simp⟩

theorem mono (h : Admissible ε E) (le : ε ≤ ε') : Admissible ε' E :=
  let ⟨M, F, hM, hF, h⟩ := h
  ⟨M, F, hM.mono le, hF.mono le, h⟩

theorem congr (h : Admissible ε E) (e : ∀ j r c, E' j r c = E j r c) : Admissible ε E' := funext₃ e ▸ h

theorem add (h : Admissible ε E) (h' : Admissible ε' E') : Admissible (ε + ε') (E + E') := by
  obtain ⟨M, F, hM, hF, h⟩ := h
  obtain ⟨M', F', hM', hF', h'⟩ := h'
  exact ⟨_, _, hM.add hM', hF.add hF', fun j r c => by simp only [Pi.add_apply, h, h']; ring⟩

theorem sum (s : Finset ι) {E : ι → Fam J (X × R) C} {ε : ι → ℝ} (h : ∀ i, Admissible (ε i) (E i)) :
    Admissible (∑ i ∈ s, ε i) (∑ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_thin le_rfl (.zero le_rfl)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a).add ih

/-- Renumbering the strips and the columns. -/
theorem restrict (h : Admissible ε E) (x : X' → X) (c : C' → C) (rows : Fintype.card X = Fintype.card X')
    (columns : Fintype.card C = Fintype.card C') : Admissible ε (restrict id (Prod.map x id) c E) :=
  let ⟨_, _, hM, hF, h⟩ := h
  ⟨_, _, hM.reindex (Prod.map id x) (Prod.map id c) (by simp [rows]),
    hF.restrict id (Prod.map x id) c (by simp [rows]) columns, fun _ _ _ => h ..⟩

end Admissible

end BeyondAlekhnovich
