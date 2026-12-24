import PermutedCodes.Definitions
import Shared.Complexity.PolyTime.Search.Elimination
import Shared.Complexity.PolyTime.Search.Numbering

/-! # A family of codes is explicit as soon as a spanning set can be computed -/

namespace PermutedCodes

open Complexity

/-- Gaussian elimination picks a basis from any spanning set. -/
theorem CodeFamily.explicit_of_spanning {K : Type} [Field K] [Fintype K] [Coded K] (C : CodeFamily K) {ι : ℕ → Type}
    [∀ n, Coded (ι n)] [∀ n, Fintype (ι n)] (hN : PTime enc C.N) {v : ∀ n, ι n → Fin (C.N n) → K} (hv : PTime enc v)
    (spans : ∀ n, C.code n = Submodule.span K (Set.range (v n))) : C.Explicit := by
  obtain ⟨s, hs, basis⟩ := PTime.exists_independent_spanning (PField.const K) hv
  have spans (n) : C.code n = Submodule.span K (Set.range fun i : s n => v n i) := by
    rw [spans, ← (basis n).2, Set.image_eq_range]
    rfl
  have dim (n) : (C.code n).dim = (s n).card := by
    rw [LinearCode.dim, spans]
    exact (finrank_span_eq_card (basis n).1).trans (by simp)
  have hdim : PTime enc fun n => (C.code n).dim := hs.card.congr dim
  obtain ⟨φ, hφ⟩ := (Listed.fin hdim).exists_equiv (.coeFinset hs) fun n => by simp [dim]
  refine ⟨hN.polyTime, fun n => Matrix.of fun j => v n (φ n j), PTime.polyTime ?_, fun n => ?_⟩
  · have : PTime enc φ := .equiv hφ
    polytime
  · rw [LinearCode.ofGenerator]
    exact (spans n).trans (congrArg _ ((φ n).surjective.range_comp _).symm)

end PermutedCodes
