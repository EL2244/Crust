import Shared.Quantum.Vectors
/-!
# Weak measurements

A weak measurement that detects nothing multiplies each amplitude by a factor between 0 and 1.
-/
noncomputable section
namespace ShannonKEM.KEM
open Shared.Quantum
variable {ι : Type} [Fintype ι]

/-- What is left of `ψ` if nothing is detected. -/
def damp (t : ι → ℝ) (ψ : Ket ι) : Ket ι := fun y => (t y : ℂ) * ψ y

theorem norm_sq_parts (c : ℂ) : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The probability that something is detected. -/
def detected (t : ι → ℝ) (ψ : Ket ι) : ℝ := ∑ y, (1 - t y ^ 2) * ‖ψ y‖ ^ 2

theorem normSq_damp (t : ι → ℝ) (ψ : Ket ι) : normSq (damp t ψ) = normSq ψ - detected t ψ := by
  simp only [normSq, detected, damp, ← Finset.sum_sub_distrib, norm_sq_parts]
  exact Finset.sum_congr rfl fun y _ => by simp; ring

end ShannonKEM.KEM
