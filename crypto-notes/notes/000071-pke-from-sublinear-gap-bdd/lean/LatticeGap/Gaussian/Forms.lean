import Shared.Probability.Measure.Series
import Shared.LinearAlgebra.PositiveMatrices
/-!
# Lattices in coordinates

The proofs describe a lattice by the Gram matrix `S` of a basis, and a lattice vector by its integer coordinates. Then
`S⁻¹` is the Gram matrix of the dual basis, and the inner product of a dual vector with a lattice vector is the plain
dot product of their coordinates. Changing the width of a Gaussian is scaling `S`.
-/
noncomputable section
namespace LatticeGap
open Matrix Real

variable {ι : Type} [Fintype ι]

/-- The squared length of the vector with coordinates `v`. -/
def quad (S : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ S *ᵥ v

/-- An integer vector as a vector over another ring. -/
def ofInt {R : Type} [IntCast R] (y : ι → ℤ) : ι → R := fun i => y i

omit [Fintype ι] in
@[simp] theorem ofInt_apply {R : Type} [IntCast R] (y : ι → ℤ) (i : ι) : (ofInt y : ι → R) i = y i := rfl

/-- The Gaussian function `ρ` at the vector with coordinates `v`. -/
def weight (S : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := exp (-π * quad S v)

/-- The mass `ρ(L)` of the whole lattice. -/
def theta (S : Matrix ι ι ℝ) : ℝ := ∑' y : ι → ℤ, weight S (ofInt y)

/-- The mass `ρ(c + qL)` of one class modulo `q`. -/
def classMass (S : Matrix ι ι ℝ) {q : ℕ} (c : ι → ZMod q) : ℝ :=
  ∑' y : ι → ℤ, if ofInt y = c then weight S (ofInt y) else 0

/-- The Gaussian function at the dual vector with coordinates `v`, scaled to have integral 1 over the coordinates. Its
Fourier transform is `weight S`. -/
def density [DecidableEq ι] (S : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := weight S⁻¹ v / √S.det

variable {S : Matrix ι ι ℝ}

theorem quad_nonneg (hS : S.PosDef) (v : ι → ℝ) : 0 ≤ quad S v := hS.posSemidef.dotProduct_mulVec_nonneg v

theorem quad_pos (hS : S.PosDef) {v : ι → ℝ} (hv : v ≠ 0) : 0 < quad S v := hS.dotProduct_mulVec_pos hv

theorem posDef_of_quad_pos (symm : ∀ i j, S j i = S i j) (pos : ∀ v, v ≠ 0 → 0 < quad S v) : S.PosDef :=
  .of_dotProduct_mulVec_pos (Matrix.ext symm) pos

@[simp] theorem quad_zero (S : Matrix ι ι ℝ) : quad S 0 = 0 := by simp [quad]

theorem quad_smul_left (c : ℝ) (S : Matrix ι ι ℝ) (v : ι → ℝ) : quad (c • S) v = c * quad S v := by
  simp [quad, smul_mulVec]

theorem quad_smul_right (c : ℝ) (S : Matrix ι ι ℝ) (v : ι → ℝ) : quad S (c • v) = c ^ 2 * quad S v := by
  simp [quad, mulVec_smul, sq, mul_assoc]

/-- `B S Bᵀ` is the Gram matrix of the vectors whose coordinates are the rows of `B`. -/
theorem quad_mul_mul_transpose {κ : Type} [Fintype κ] (B : Matrix κ ι ℝ) (S : Matrix ι ι ℝ) (v : κ → ℝ) :
    quad (B * S * Bᵀ) v = quad S (v ᵥ* B) := by
  rw [quad, quad, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec]

omit [Fintype ι] in
@[simp] theorem ofInt_zero {R : Type} [Ring R] : (ofInt 0 : ι → R) = 0 := funext fun _ => Int.cast_zero

theorem weight_pos (S : Matrix ι ι ℝ) (v : ι → ℝ) : 0 < weight S v := exp_pos _

@[simp] theorem weight_zero (S : Matrix ι ι ℝ) : weight S 0 = 1 := by simp [weight]

theorem weight_le_weight {S' : Matrix ι ι ℝ} {v v' : ι → ℝ} (h : quad S' v' ≤ quad S v) : weight S v ≤ weight S' v' :=
  exp_le_exp.2 (mul_le_mul_of_nonpos_left h (neg_nonpos.2 pi_pos.le))

theorem classMass_nonneg (S : Matrix ι ι ℝ) {q : ℕ} (c : ι → ZMod q) : 0 ≤ classMass S c :=
  tsum_nonneg fun _ => by split_ifs; exacts [(weight_pos ..).le, le_rfl]

end LatticeGap
