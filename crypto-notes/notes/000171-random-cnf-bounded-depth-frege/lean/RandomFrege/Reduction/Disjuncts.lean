import Mathlib
import Shared.ProofSystems.Frege.Depth
/-!
# The disjuncts of a formula (Section 8.1)

The paper first rewrites every formula with ¬ and ∨ alone. We keep the formulas as they are and attach a sign:
`(A, true)` stands for `A` and `(A, false)` for `¬A`. Then `A ∨ B`, `A → B` and `¬(A ∧ B)` are the disjunctions.
-/
namespace RandomFrege
open ProofSystems ProofSystems.Frege ProofSystems.Frege.Formula
variable {V : Type}

/-- The set `disj` of the paper, for a formula with a sign. -/
def disj : Formula V → Bool → List (Formula V × Bool)
  | .not A, sign => disj A (!sign)
  | .or A B, true => disj A true ++ disj B true
  | .imp A B, true => disj A false ++ disj B true
  | .and A B, false => disj A false ++ disj B false
  | A, sign => [(A, sign)]

theorem mem_subformulas_of_mem_disj {A : Formula V} {sign : Bool} {p : Formula V × Bool} (h : p ∈ disj A sign) :
    p.1 ∈ A.subformulas := by
  induction A generalizing sign <;> cases sign <;> grind [disj, subformulas]

/-- The disjuncts of a clause are its literals. -/
theorem mem_disj_clause {A : Formula V} {C : Clause V} (h : ∀ B, B ∈ A.disjuncts ↔ B ∈ C.map literal)
    {p : Formula V × Bool} :
    p ∈ disj A true ↔ p ∈ C.map fun l => (.var l.1, l.2) := by
  have flatten (A : Formula V) : disj A true = A.disjuncts.flatMap (disj · true) := by
    induction A with
    | or A B ihA ihB => rw [disj, disjuncts, List.flatMap_append, ihA, ihB]
    | _ => simp [disjuncts]
  have one (l : Literal V) : disj (literal l) true = [(.var l.1, l.2)] := by rcases l with ⟨v, _ | _⟩ <;> rfl
  rw [flatten, List.mem_flatMap]
  simp only [h]
  rw [← List.mem_flatMap, List.flatMap_map]
  simp only [one, ← List.map_eq_flatMap]

/-! ## Depth -/

/-- De Morgan's laws exchange ∧ and ∨, and keep the depth. -/
theorem pushNot_dual (A : Formula V) : (A.pushNot false).depth = (A.pushNot true).depth ∧
    (A.pushNot false).isOr = (A.pushNot true).isAnd ∧ (A.pushNot false).isAnd = (A.pushNot true).isOr := by
  induction A with
  | var | const => exact ⟨rfl, rfl, rfl⟩
  | not A ih => simp [pushNot, ih]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB => exact ⟨by simp [pushNot, depth, ihA, ihB], rfl, rfl⟩

theorem depth_pushNot (A : Formula V) : ∀ sign, (A.pushNot sign).depth = A.alternations
  | true => rfl
  | false => (pushNot_dual A).1

theorem alternations_not (A : Formula V) : A.not.alternations = A.alternations := depth_pushNot A false

theorem alternations_le_of_mem_subformulas {A B : Formula V} (h : B ∈ A.subformulas) : B.alternations ≤ A.alternations := by
  have some : ∀ sign, ∃ sign', B.pushNot sign' ∈ (A.pushNot sign).subformulas := by
    induction A <;> intro sign <;> rw [subformulas, List.mem_cons] at h <;> obtain rfl | h := h
    any_goals exact ⟨sign, mem_subformulas_self _⟩
    all_goals cases sign <;> simp_all [pushNot, subformulas] <;> grind
  obtain ⟨sign, mem⟩ := some true
  exact depth_pushNot B sign ▸ depth_le_of_mem_subformulas mem

/-- The disjuncts of a disjunction have smaller depth. -/
theorem alternations_disj_lt {A : Formula V} {sign : Bool} {p : Formula V × Bool} (h : p ∈ disj A sign) :
    p.1.alternations < if (A.pushNot sign).isOr then (A.pushNot sign).depth else (A.pushNot sign).depth + 1 := by
  fun_induction disj A sign with
  | case1 A sign ih => exact ih h
  | case2 A B ihA ihB | case3 A B ihA ihB | case4 A B ihA ihB => exact lt_max_iff.2 ((List.mem_append.1 h).imp ihA ihB)
  | case5 A sign =>
    have : (A.pushNot sign).isOr = false := by cases A <;> cases sign <;> first | rfl | grind
    simp [List.mem_singleton.1 h, this, depth_pushNot]

end RandomFrege
