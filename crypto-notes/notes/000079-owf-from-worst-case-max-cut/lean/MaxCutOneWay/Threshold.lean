import MaxCutOneWay.Statements
import Shared.LinearAlgebra.MatrixMultiplication
import Shared.LinearAlgebra.Numerical

/-! # Where the threshold lies (Section 5) -/

namespace MaxCutOneWay

/-- Strassen's bound is `log₂ 7`. -/
theorem ω_le_strassen : ω ≤ 2.808 := (Shared.matMulExponent_le_logb_seven ..).trans (by numerical)

theorem threshold : Threshold := by
  have two : 2 ≤ ω := Shared.two_le_matMulExponent ..
  have := ω_le_strassen
  have pos : 0 < 9 - ω := by linarith
  simp only [Threshold, gt_iff_lt, div_lt_iff₀ pos, le_div_iff₀ pos]
  exact ⟨by linarith, by linarith, fun _ => by linarith, fun γ hard => div_pos (by linarith) (by linarith)⟩

end MaxCutOneWay
