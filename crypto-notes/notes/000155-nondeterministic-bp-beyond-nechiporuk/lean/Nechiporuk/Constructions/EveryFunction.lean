import Nechiporuk.Constructions.Trees

/-!
# Every function has a program
-/

namespace Nechiporuk

variable {ι : Type} [Fintype ι]

/-- The complete decision tree reads the whole input. -/
theorem readable_input [DecidableEq ι] : Readable (fun x : ι → Bool => x) (2 ^ Fintype.card ι * 2) := by
  simpa using (Readable.word fun j => .bit ((Fintype.equivFin ι).symm j)).map fun w i => w (Fintype.equivFin ι i)

open Classical in
/-- Every Boolean function has a branching program with one accepting path for each accepted input. -/
theorem exists_program (f : BooleanFunction ι) :
    ∃ G : Network ι, G.Acyclic ∧ ∀ x, G.pathCount x = if f x then 1 else 0 := by
  obtain ⟨G, acyclic, -, count⟩ :=
    (((readable_input.map fun x => decide (f x)).inTree (Set.mem_singleton 1)).trans
      (.of_mem (Set.mem_range_self true))).exists_program
  exact ⟨G, acyclic, fun x => by by_cases h : f x <;> simp [count, h]⟩

end Nechiporuk
