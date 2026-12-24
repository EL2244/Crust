import RangeAvoidance.Definitions

/-!
# Sets as oracles

The characteristic function of a set, and an oracle that is consistent with a given promise problem.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {X : Type} {L : Set X} {x : X}

@[simp] theorem boolIndicator_eq_true : L.boolIndicator x = true ↔ x ∈ L := (L.mem_iff_boolIndicator x).symm

@[simp] theorem boolIndicator_eq_false : L.boolIndicator x = false ↔ x ∉ L := (L.notMem_iff_boolIndicator x).symm

theorem boolIndicator_setOf (f : X → Bool) : Set.boolIndicator {x | f x = true} = f :=
  funext fun _ => Bool.eq_iff_iff.2 boolIndicator_eq_true

/-- The answer `b` is right about `x`, if `x` satisfies the promise. -/
def RightAbout (Q : PromiseProblem X) (x : X) (b : Bool) : Prop := (x ∈ Q.yes → b = true) ∧ (x ∈ Q.no → b = false)

/-- Every problem has a consistent oracle, so asking an algorithm to work with all of them asks something. -/
theorem solvedBy_yes (Q : PromiseProblem X) : Q.SolvedBy Q.yes.boolIndicator :=
  ⟨fun _ => boolIndicator_eq_true.2, fun x no => boolIndicator_eq_false.2 fun yes => Q.disjoint x yes no⟩

/-- If every consistent oracle answers the translated questions rightly, then the translation keeps the promise. -/
theorem reducesTo_of_rightAbout {Y : Type} [Coded X] [Coded Y] {P : PromiseProblem X} {Q : PromiseProblem Y} (g : X → Y)
    (hg : PolyTime g) (right : ∀ O, Q.SolvedBy O → ∀ x, RightAbout P x (O (g x))) : P.ReducesTo Q :=
  have generous : Q.SolvedBy Q.noᶜ.boolIndicator :=
    ⟨fun y hy => boolIndicator_eq_true.2 (Q.disjoint y hy), fun _ hy => boolIndicator_eq_false.2 (not_not.2 hy)⟩
  ⟨g, hg, fun x hx => boolIndicator_eq_true.1 ((right _ (solvedBy_yes Q) x).1 hx),
    fun x hx => not_not.1 (boolIndicator_eq_false.1 ((right _ generous x).2 hx))⟩

end RangeAvoidance
