import Mathlib
import Shared.ProofSystems.Frege.Depth
/-!
# Wide disjunctions and conjunctions

A disjunction is true because one of its disjuncts is true, and a conjunction is false because one of its conjuncts is false.
Calling both of these *reasons* lets one argument cover ∨, ∧ and →.
-/
namespace CircuitBounds
open ProofSystems Frege
variable {W : Type} {A B : Formula W} {b : Bool} {p : Formula W × Bool}

/-- `A` has the value `b` if and only if `B` has the value `c` for some reason `(B, c)`. -/
def reasons : Formula W → Bool → List (Formula W × Bool)
  | .not A, b => reasons A (!b)
  | .or A B, true => reasons A true ++ reasons B true
  | .imp A B, true => reasons A false ++ reasons B true
  | .and A B, false => reasons A false ++ reasons B false
  | A, b => [(A, b)]

theorem exists_reason (A : Formula W) (b : Bool) : ∃ p, p ∈ reasons A b :=
  List.exists_mem_of_ne_nil _ (by induction A generalizing b <;> cases b <;> simp [reasons, *])

/-- The claim that `A` has the value `b` is a wide disjunction. -/
def IsWide (A : Formula W) (b : Bool) : Bool := cond b A.isOr A.isAnd

theorem eq_isOr_of_isWide (wide : IsWide A b) : b = A.isOr := by
  cases A <;> cases b <;> simp_all [IsWide, Formula.isOr, Formula.isAnd]

theorem depth_reason (mem : p ∈ reasons A b) : p.1.depth ≤ A.depth ∧ (IsWide A b → p.1.depth < A.depth) := by
  induction A generalizing b with
  | var | const => simp_all [reasons, IsWide, Formula.isOr, Formula.isAnd]
  | not A ih => exact ⟨(ih (by simpa [reasons] using mem)).1, by simp [IsWide, Formula.isOr, Formula.isAnd]⟩
  | or A B ihA ihB | imp A B ihA ihB =>
    cases b
    · simp_all [reasons, IsWide, Formula.isAnd]
    · have := (List.mem_append.1 mem).imp ihA ihB
      simp only [IsWide, Formula.depth] at this ⊢
      grind
  | and A B ihA ihB =>
    cases b
    · have := (List.mem_append.1 mem).imp ihA ihB
      simp only [IsWide, Formula.depth] at this ⊢
      grind
    · simp_all [reasons, IsWide, Formula.isOr]

/-- Each literal of a clause is a reason for it. -/
theorem literal_mem_reasons {l : Literal W} (mem : Formula.literal l ∈ A.disjuncts) : (.var l.1, l.2) ∈ reasons A true := by
  induction A with
  | or A B ihA ihB => exact List.mem_append.2 ((List.mem_append.1 mem).imp ihA ihB)
  | _ =>
    rw [← List.mem_singleton.1 mem]
    rcases l with ⟨v, _ | _⟩ <;> simp [Formula.literal, reasons]

end CircuitBounds
