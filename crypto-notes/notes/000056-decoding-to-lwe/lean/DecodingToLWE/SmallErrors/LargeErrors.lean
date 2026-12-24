import DecodingToLWE.SmallErrors.Hardness
import DecodingToLWE.Tools.SparseNoise

/-! # A larger modulus (Section 2.1)

With one instance of LPN for each binary digit, the equations stay hard modulo `Q` (Corollary 7.7). But their errors are unlike
any in LWE: they are few and large. -/

noncomputable section
namespace DecodingToLWE.Lines
open Classical

/-- The error of one equation. It is usually 0, but may be as large as Q / 2. -/
def Sizes.largeError (s : Sizes) : Law (ZMod s.Q) := sparseNoise (sparseEntry (ZMod 2) (s.z / s.k)) s.Q s.J

theorem Sizes.largeError_rate (s : Sizes) : s.largeError.pr (· ≠ 0) ≤ s.z ^ 2 / s.k := by
  have nonneg : (0 : ℝ) ≤ s.z / s.k := by positivity
  refine (sparseNoise_rate _).trans ?_
  rw [pr_sparseEntry nonneg ((div_le_one (Nat.cast_pos.2 s.k_pos)).2 (Nat.cast_le.2 s.z_le_k)), sq, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 s.J_le) nonneg

/-- Equations modulo `Q` with `k` unknowns and a few large errors. -/
abbrev withLargeErrors (s : Sizes) := uniformEquations (ZMod s.Q) s.Equation (Fin s.k) (iid s.largeError s.Equation)

/-- Corollary 7.7 at our sizes. -/
theorem lift_modulus [Subroutines] (h : IsHard sparseLPN) : IsHard withLargeErrors :=
  Asymptotically.step h 60 fun s _ below lpn => sparseNoise_hard _ lpn s.power s.J_pos below.two below.Q below.equations
    ((Fintype.card_fin _).trans_le below.k)

end DecodingToLWE.Lines
