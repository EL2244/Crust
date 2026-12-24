import MappingClasses.Graphs.OfDissections
import MappingClasses.Trees.Guess

/-!
# Bounded genus (Proposition 7.8)

We compute the diagram of two dissections and test its `(6b)!` guesses, each in polynomial time. For `b = 0` this also
serves part (c) of Theorem 1.1.
-/

noncomputable section

namespace MappingClasses

open Complexity

/-- **Proposition 7.8.** Let each input be turned, in polynomial time, into an answer or into two dissections. If the
dual graph of the first has Betti number at most `b`, then one can decide in time `(6b)!` times a polynomial whether
they match. -/
theorem exists_timesPoly_test {α : Type} [Coded α] {b : α → ℕ} {reduce : α → Bool ⊕ Dissection × Dissection}
    (hb : PolyTime b) (fast : PolyTime reduce) :
    ∃ test : α → Bool, TimesPoly (fun a => (6 * b a).factorial) test ∧
      (∀ a answer, reduce a = .inl answer → test a = answer) ∧
      ∀ a D D', reduce a = .inr (D, D') → D.IsCanonical (b a) → (∃ g, D'.IsCanonical g) → (test a ↔ D.Matches D') := by
  obtain ⟨test, time, finds⟩ := exists_timesPoly_search (N := fun a => (6 * b a).factorial)
    (p := fun a j => match reduce a with
      | .inl answer => answer = true
      | .inr pair => (canFind_diagram.run pair).Accepts j) (by polytime) (by polytime)
  refine ⟨test, time, fun a answer eq => ?_, fun a D D' eq canonical canonical' => ?_⟩
  · rw [Bool.eq_iff_iff, finds, eq]
    exact ⟨fun ⟨_, _, yes⟩ => yes, fun yes => ⟨0, Nat.factorial_pos _, yes⟩⟩
  · obtain ⟨valid, same, betti⟩ := canFind_diagram.spec (D, D') ⟨⟨_, canonical⟩, canonical'⟩
    rw [finds, eq, same, valid.matches_iff_accepts (betti _ canonical)]

/-- If the dual graph is a tree, for example a single piece, then one can decide in polynomial time whether the
dissections match. -/
theorem canFind_matches_of_tree :
    CanFind (fun ((D, D') : Dissection × Dissection) => D.IsCanonical 0 ∧ ∃ g, D'.IsCanonical g)
      fun (D, D') (answer : Bool) => answer ↔ D.Matches D' := by
  classical
  refine ⟨fun pair => (canFind_diagram.run pair).Accepts 0, by polytime, fun (D, D') canonical => ?_⟩
  obtain ⟨valid, same, betti⟩ := canFind_diagram.spec (D, D') ⟨⟨_, canonical.1⟩, canonical.2⟩
  simp [same, valid.matches_iff_accepts (betti _ canonical.1)]

end MappingClasses
