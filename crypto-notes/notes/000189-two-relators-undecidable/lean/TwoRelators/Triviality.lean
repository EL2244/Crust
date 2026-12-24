import Shared.Complexity.Computability.NovikovBoone
import TwoRelators.Algorithms

/-!
# Triviality of balanced presentations is undecidable (Corollary 1.3)

By the theorem of Novikov and Boone, which the shared library proves, some `Q` has an unsolvable word problem. No algorithm
can then tell which of its groups `P_w` are trivial. For more generators, add new ones that are also relators.
-/

noncomputable section

namespace TwoRelators

open Complexity FreeGroup

variable {k : ℕ} {R : List (Word k)} {w : Word k}

/-- A promise costs nothing: a member of a subtype has the code of its value. -/
@[computable] theorem ctime_subtype {ι β : Type} [Coded β] {e : ι → Complexity.Tree} {p : β → Prop} {x : ι → β}
    {h : ∀ i, p (x i)} (hx : CTime e x) : CTime e fun i => (⟨x i, h i⟩ : Subtype p) := hx

theorem testRelators_eq :
    FreeGroup.mk '' {r | r ∈ testRelators R w} = Set.range (balancedRelators (expN k) (balancedWord R w)) := by
  ext r
  simp only [testRelators, Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, mk_toWord, Set.mem_range, Fin.exists_fin_two]

theorem testRelators_trivial_iff : Subsingleton (Presented (testRelators R w)) ↔ w ∈ wordProblem R := by
  rw [Presented, testRelators_eq]
  exact testGroup_trivial_iff

theorem testRelators_perfect : Group.IsPerfect (Presented (testRelators R w)) := by
  unfold Presented
  rw [testRelators_eq]
  exact testGroup_perfect R w

/-- Triviality is undecidable even among the presentations of perfect groups with two generators and two relators. -/
theorem triviality_undecidable_of_perfect :
    ¬ComputablePredOn {R : List (Word 2) | R.length = 2 ∧ Group.IsPerfect (Presented R)}
      fun R => Subsingleton (Presented R) := by
  obtain ⟨k, R, unsolvable⟩ := novikov_boone
  rw [computablePredOn_iff_isDecidable]
  exact not_isDecidable_of_reduction unsolvable (fun w => ⟨testRelators R w, rfl, testRelators_perfect⟩)
    (by computable [computable_testRelators R]) fun _ => testRelators_trivial_iff.symm

/-- Adds a generator that is also a relator. -/
def stabilize (R : List (Word k)) : List (Word (k + 1)) := [(0, true)] :: R.map (·.map fun l => (l.1.succ, l.2))

theorem stabilize_trivial_iff : Subsingleton (Presented (stabilize R)) ↔ Subsingleton (Presented R) := by
  have relators {G : Type} [Group G] (x : Fin (k + 1) → G) :
      (∀ r ∈ stabilize R, evalWord x r = 1) ↔ x 0 = 1 ∧ ∀ r ∈ R, evalWord (fun i => x i.succ) r = 1 := by
    simp [stabilize, evalWord, Function.comp_def]
  simp only [subsingleton_iff_generators]
  constructor <;> intro h
  · have holds := (relators (G := Presented R) (Fin.cons 1 .of)).2 ⟨rfl, fun _ => Presented.relator⟩
    exact fun i => by simpa using congrArg (Presented.toGroup holds) (h i.succ)
  · obtain ⟨new, holds⟩ := (relators (G := Presented (stabilize R)) .of).1 fun _ => Presented.relator
    exact Fin.cases new fun i => by simpa using congrArg (Presented.toGroup holds) (h i)

/-- Triviality is undecidable for `k` generators and `k` relators. -/
theorem triviality_undecidable {k : ℕ} (hk : 2 ≤ k) :
    ¬IsDecidable {R : {R : List (Word k) // R.length = k} | Subsingleton (Presented R.val)} := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact not_isDecidable_of_reduction (computablePredOn_iff_isDecidable.not.1 triviality_undecidable_of_perfect)
      (fun R => ⟨R.val, R.property.1⟩) (by computable) fun _ => .rfl
  | succ k _ ih =>
    exact not_isDecidable_of_reduction ih (fun R => ⟨stabilize R.val, by simp [stabilize, R.property]⟩)
      (by unfold stabilize; computable) fun _ => stabilize_trivial_iff.symm

/-- The same when the relators are given as a `k`-tuple, so that no promise is needed. -/
theorem triviality_undecidable_of_tuples (hk : 2 ≤ k) :
    ¬ComputablePred fun R : Fin k → Word k => Subsingleton (Presented (List.ofFn R)) := by
  rw [computablePred_iff_isDecidable]
  refine not_isDecidable_of_reduction (triviality_undecidable hk) (fun R i => R.val.getD i []) (by computable) fun R => ?_
  have same : List.ofFn (fun i : Fin k => R.val.getD i []) = R.val :=
    List.ext_getElem (by simp [R.property]) fun i _ hi => by simp [hi]
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, same]

end TwoRelators
