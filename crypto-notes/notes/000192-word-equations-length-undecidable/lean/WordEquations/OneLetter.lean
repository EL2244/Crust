import WordEquations.Background.IntegerProgramming
import WordEquations.Background.Tables
import WordEquations.Background.Computability

/-!
# One letter

Over a single letter a word is determined by its length. So the problem is integer programming, which is decidable.
-/

namespace WordEquations

open Complexity

/-- Integer programming is decidable: try all the small vectors. -/
theorem computablePred_integerProgramming :
    ComputablePred fun L : List (AffineForm ℕ) => ∃ x, ∀ f ∈ L, f.eval x = 0 := by
  let used (L : List (AffineForm ℕ)) := L.flatMap fun f => f.terms.map fun t => t.2
  have search : IsDecidable {L | ∃ l ∈ ((List.range ((used L).sum + 1)).map fun _ =>
      List.range (2 ^ carryCount L)).sections, ∀ f ∈ L, f.eval (fun i => l.getD i 0) = 0} := by
    unfold used carryCount AffineForm.weight AffineForm.eval
    computable
  refine computablePred_iff_isDecidable.2 (search.congr fun L => ⟨fun ⟨x, hx⟩ => ?_, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩)
  have agree {x y : ℕ → ℕ} (hx : ∀ f ∈ L, f.eval x = 0) (h : ∀ i ∈ used L, y i = x i) : ∀ f ∈ L, f.eval y = 0 :=
    fun f hf => (AffineForm.eval_congr fun t ht =>
      h _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map_of_mem ht⟩)).trans (hx f hf)
  -- Only finitely many unknowns matter, so the solution may be taken to have finitely many digits.
  let n := ((used L).map x).sum
  have truncated : ∀ f ∈ L, f.eval (fun i => x i % 2 ^ n) = 0 := agree hx fun i hi =>
    Nat.mod_eq_of_lt ((List.single_le_sum (by simp) _ (List.mem_map_of_mem hi)).trans_lt Nat.lt_two_pow_self)
  obtain ⟨y, small, hy⟩ := exists_small_solution n (fun _ => Nat.mod_lt _ (Nat.two_pow_pos n)) truncated
  refine ⟨_, ?_, agree hy fun _ => getD_table y 0⟩
  rw [List.mem_sections, List.forall₂_map_right_iff]
  simp [List.forall₂_same, small]

/-- Over a single letter, the equation only says that its sides have the same length. -/
def integerProgram (I : ConstrainedEquation Unit) : List (AffineForm ℕ) :=
  (lengthForm I.equation.left).sub (lengthForm I.equation.right) :: I.constraints

theorem computable_integerProgram : Computable integerProgram :=
  TuringComputable.computable (by unfold integerProgram; computable)

theorem solvable_iff_integerProgram (I : ConstrainedEquation Unit) :
    (∃ σ, I.IsSolution σ) ↔ ∃ x, ∀ f ∈ integerProgram I, f.eval x = 0 := by
  have onto : Function.Surjective fun (σ : ℕ → List Unit) n => (σ n).length :=
    fun x => ⟨fun n => .replicate (x n) (), by simp⟩
  have same (u v : List Unit) : u.length = v.length ↔ u = v :=
    ⟨fun h => List.ext_getElem h fun _ _ _ => rfl, congrArg _⟩
  simp [onto.exists, integerProgram, ConstrainedEquation.IsSolution, WordEquation.IsSolution, sub_eq_zero, same]

end WordEquations
