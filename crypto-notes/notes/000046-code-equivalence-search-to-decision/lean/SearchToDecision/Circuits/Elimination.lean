import SearchToDecision.Circuits.Tests
import Shared.Cryptography.Noise.Elimination

/-!
# Gaussian elimination

The shared library has a circuit that finds a *generalized inverse* of `A`: a matrix `G` with `A G A = A`. This solves every
solvable linear system, and it gives the kernel.
-/

noncomputable section
namespace SearchToDecision
open Complexity Cryptography Matrix

export Cryptography.Noise (generalizedInverse mul_generalizedInverse_mul)

variable {F α ρ ι : Type} [Field F] [Fintype ρ] [Fintype ι] [DecidableEq ρ] [DecidableEq ι] (A : Matrix ρ ι F)

/-- The rows of this matrix span the vectors `x` with `x A = 0`. -/
def leftKernel : Matrix ρ ρ F := 1 - A * generalizedInverse A

theorem leftKernel_mul : leftKernel A * A = 0 := by
  rw [leftKernel, Matrix.sub_mul, mul_generalizedInverse_mul, Matrix.one_mul, sub_self]

theorem leftKernel_vecMul (i : ρ) : leftKernel A i ᵥ* A = 0 := congrFun (leftKernel_mul A) i

variable {A}

theorem vecMul_leftKernel {x : ρ → F} (solves : x ᵥ* A = 0) : x ᵥ* leftKernel A = x := by
  rw [leftKernel, vecMul_sub, ← vecMul_vecMul, solves, zero_vecMul, sub_zero, vecMul_one]

theorem generalizedInverse_mul_eq_one {L : Matrix ι ρ F} (left : L * A = 1) : generalizedInverse A * A = 1 := by
  simpa only [← Matrix.mul_assoc, left, Matrix.one_mul] using congrArg (L * ·) (mul_generalizedInverse_mul A)

namespace Machine.Poly
variable [Fintype F] [Bits F] [Bits α] {M : Machine F} [M.Fits ρ] [M.Fits ι] {a : ℕ} {B : α → Matrix ρ ι F}

protected theorem generalizedInverse (hB : M.Poly B a) : M.Poly (fun x => generalizedInverse (B x)) (max 13 a + 1) := by
  have table (φ : F × F → F) : HasCirc φ (M.size ^ 5) := (Poly.table φ).hasCirc
  have invert : HasCirc (fun x : F => x⁻¹) (M.size ^ 5) := (table (·.1⁻¹)).comp_proj (IsProj.id.prodMk .id)
  refine comp ⟨(Noise.hasCirc_generalizedInverse ⟨table _, table _, table _⟩ invert (M.le_size ρ) (M.le_size ι)).mono ?_⟩ hB
  calc 21 * M.size ^ 5 * M.size ^ 5 ≤ M.size ^ 3 * M.size ^ 5 * M.size ^ 5 := by gcongr; grw [← M.three_le_size]; decide
    _ = M.size ^ 13 := by ring

protected theorem leftKernel (hB : M.Poly B a) : M.Poly (fun x => leftKernel (B x)) (max 16 a + 1) :=
  have all : M.Poly (leftKernel : Matrix ρ ι F → _) 16 := ((const 1).sub (Poly.id.mul Poly.id.generalizedInverse)).mono
  all.comp hB

end Machine.Poly

end SearchToDecision
