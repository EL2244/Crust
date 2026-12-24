import LovaszSchrijver.Definitions.BranchAndCut
import Shared.Algebra.MvPolynomial.Functions

/-!
# Simple facts about the lines of LS_bc
-/

noncomputable section

namespace LSLowerBound.BranchAndCut
open ProofSystems Finset
variable {V : Type} {l p : Line V} {x : V → Bool}

theorem literal_nonneg (w : Literal V) (x : V → Bool) : 0 ≤ literal w x := by
  unfold literal
  split <;> norm_num

theorem literal_affine (w : Literal V) : HasCubeDegreeLE (literal w) 1 :=
  hasCubeDegreeLE_comp_apply (fun b => if b = w.2 then (1 : ℝ) else 0) w.1

/-- A premise is asserted wherever the conclusion is. -/
theorem Line.Serves.mem_points (h : p.Serves l) (hx : x ∈ l.points) : x ∈ p.points := fun v b hv => hx v b (h v b hv)

/-- The line `f ≥ 0`, in the empty context. -/
def Line.everywhere (f : (V → Bool) → ℝ) : Line V := ⟨fun _ => none, f⟩

theorem Line.everywhere_serves (f : (V → Bool) → ℝ) (l : Line V) : (everywhere f).Serves l := nofun

theorem Line.everywhere_linear {f : (V → Bool) → ℝ} (h : HasCubeDegreeLE f 1) : (everywhere f).Linear :=
  ⟨f, h, fun _ _ => rfl⟩

variable [DecidableEq V]

namespace Line.IsCase
variable {v : V} {b : Bool}

/-- A case covers the points at which the variable has the assumed value. -/
theorem covers (h : p.IsCase l v b) (hx : x ∈ l.points) (value : x v = b) : x ∈ p.points ∧ p.f x = l.f x := by
  suffices x ∈ p.points from ⟨this, h.2 this⟩
  intro w c hw
  by_cases same : w = v
  · simpa [h.1, same, value] using hw
  · exact hx w c (by simpa [h.1, same] using hw)

theorem serves (h : p.IsCase l v b) (free : l.context v = none) : l.Serves p := by
  intro w c hw
  have : w ≠ v := by rintro rfl; simp [free] at hw
  simpa [h.1, this] using hw

theorem linear (h : p.IsCase l v b) (free : l.context v = none) (linear : l.Linear) : p.Linear :=
  linear.imp fun _ ⟨degree, is⟩ => ⟨degree, fun _ hx => (h.2 hx).trans (is ((h.serves free).mem_points hx))⟩

end Line.IsCase

/-- The inequality of a clause holds wherever the clause does. -/
theorem clause_nonneg {C : Clause V} (h : C.Holds x) : 0 ≤ ∑ w ∈ C.toFinset, literal w x - 1 := by
  obtain ⟨w, hw, hx⟩ := h
  have := single_le_sum (fun w _ => literal_nonneg w x) (List.mem_toFinset.2 hw)
  rwa [literal, ite_eq_left hx, ← sub_nonneg] at this

theorem clause_affine (C : Clause V) : HasCubeDegreeLE (fun x => ∑ w ∈ C.toFinset, literal w x - 1) 1 :=
  (HasDegreeLEIn.sum fun w _ => literal_affine w).sub (.const 1)

end LSLowerBound.BranchAndCut
