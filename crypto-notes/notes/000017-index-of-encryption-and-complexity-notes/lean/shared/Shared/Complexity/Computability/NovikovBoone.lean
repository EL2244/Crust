import Shared.Complexity.Computability.CollatzGroup
import Shared.Complexity.Computability.Minsky

/-! # The word problem for groups -/

namespace Complexity

/-- **The theorem of Novikov and Boone.** Some finitely presented group has an undecidable word problem. -/
theorem novikov_boone : ∃ (n : ℕ) (R : List (List (Fin n × Bool))), ¬IsDecidable (wordProblem R) := by
  obtain ⟨g, like, zero, no⟩ := exists_undecidable_collatz
  obtain ⟨d, R, x, t, k, h⟩ := like.exists_presentation zero
  exact ⟨d, R, not_isDecidable_of_reduction no (fun n => CollatzGroup.testWord x t k n)
    (by unfold CollatzGroup.testWord; computable) h⟩

end Complexity
