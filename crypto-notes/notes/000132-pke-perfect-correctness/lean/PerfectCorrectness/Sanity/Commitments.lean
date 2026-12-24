import PerfectCorrectness.Definitions
import Shared.Cryptography.OneWay.Sources

/-! # Commitments cannot be had for free -/

namespace PerfectCorrectness
open Complexity Cryptography

/-- Commitments imply one-way functions, since the commitments to 0 and to 1 are disjoint and yet indistinguishable. -/
theorem CommitmentExists.oneWayFunctionExists (h : CommitmentExists) : OneWayFunctionExists Polynomially := by
  obtain ⟨r, m, commit, hr, efficient, binding, hides⟩ := h
  replace hr := hr.ptime
  have hm : PTime enc m := efficient.length (x := fun _ => (0, fun _ => 0)) (by ptime)
  refine .of_far (q := fun _ => 1) (by efficient [efficient.call₂]) (by efficient [efficient.call₂]) (.const 1)
    (.of_forall fun n => ⟨one_pos, ?_⟩) hides
  simpa [binding] using close_statDist (law (commit n 0)) (law (commit n 1)) fun y => ∃ k, commit n 0 k = y

end PerfectCorrectness
