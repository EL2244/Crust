import Shared.Probability.Fourier.Degree
import Shared.Algebra.MvPolynomial.Cube

/-! # The Fourier degree is the degree as a polynomial -/

noncomputable section

/-- A real function on the cube has Fourier degree at most `d` exactly when a polynomial of degree at most `d`
represents it. -/
theorem Cube.degreeLE_iff_hasCubeDegreeLE {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ} {d : ℕ} :
    Cube.DegreeLE f d ↔ HasCubeDegreeLE f d :=
  Cube.degreeLE_iff_exists_sum.trans (hasCubeDegreeLE_iff_exists_sum_sign two_ne_zero).symm
