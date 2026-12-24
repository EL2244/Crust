import LatticeGap.Problems.GapSVP
import LatticeGap.Problems.UniqueSVP
/-! # Other lattice problems (Corollary 11.5) -/
namespace LatticeGap
open Real

/-- **Corollary 11.5, second half,** with the constant `C = 117`. -/
theorem other_problems : OtherProblems := ⟨117, by norm_num, fun easy => by
  have wider (n : ℕ) : 3.25 * (n : ℝ) ^ (3 / 4 : ℝ) = widerGap n := by rw [widerGap, gap]; ring
  have factor (n : ℕ) : 117 * (n : ℝ) ^ (5 / 4 : ℝ) = 36 * widerGap n * √n := by
    rw [← wider, sqrt_eq_rpow, show (5 / 4 : ℝ) = 3 / 4 + 1 / 2 by norm_num, rpow_add' n.cast_nonneg (by norm_num)]
    ring
  simp only [wider, factor]
  exact ⟨easy.decoding, easy.decoding.uniqueSVP, easy.decoding.gapSVP⟩⟩

end LatticeGap
