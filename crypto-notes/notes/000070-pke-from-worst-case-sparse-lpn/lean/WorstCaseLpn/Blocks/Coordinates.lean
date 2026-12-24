import WorstCaseLpn.Blocks.Bases

/-! # The matrices of the gates (Step 1 of Sections 8.3 and 9.2)

The rows of every block determine the secret `x` on the common subspace `U`, and nothing more. So we pass to a new secret `ξ`,
which lists the true right sides of one block `h` and is zero in its slots without a row. In terms of `ξ`, every block becomes an
invertible matrix, whose equations in the slots without a row have the right side zero. The paper fills these slots with unit
vectors, but any such completion serves. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Matrix

/-- If `T` and its inverse are block triangular for the projections `P` and `Q`, then their block diagonal parts are inverses. -/
private theorem diagonal_parts_inverse {A : Type} [Ring A] {P Q T T' : A} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (inverse : T * T' = 1) (hT : P * T * Q = P * T) (hT' : Q * T' * P = Q * T') :
    (P * T + T * (1 - Q)) * (Q * T' + T' * (1 - P)) = 1 :=
  calc _ = P * T * Q * T' + (P + 1) * (T * T') * (1 - P) + T * (Q - Q * Q) * T' - T * (Q * T' - Q * T' * P) := by
        noncomm_ring
    _ = 1 := by
        rw [hT, hT', hQ.eq, mul_assoc P, inverse]
        simp [mul_sub, add_mul, hP.eq]

variable {ι G : Type} {N c : ℕ}

section
variable (I : G × Fin N → Option ι) (R : G → Matrix (Fin N) (Fin N) F2)

/-- The projection onto the slots of the block `g` that hold a row. -/
def filled (g : G) : Matrix (Fin N) (Fin N) F2 := diagonal fun i => (I (g, i)).elim 0 fun _ => 1

/-- The paper's `ξ`. -/
def newSecret (h : G) (x : Str N) : Str N := (filled I h * R h) *ᵥ x

/-- The matrix `M_g` of a gate: the block diagonal part of the matrix that changes the basis `R h` into `R g`. -/
def newBlock (h g : G) : Matrix (Fin N) (Fin N) F2 := filled I g * (R g * (R h)⁻¹) + R g * (R h)⁻¹ * (1 - filled I h)

/-- The paper's `ã`: a row written in the basis `R h`. -/
def newRow (h : G) (a : Str N) : Str N := a ᵥ* (R h)⁻¹

theorem filled_mul_self (g : G) : filled I g * filled I g = filled I g := by
  simp only [filled, diagonal_mul_diagonal, F2.mul_self]

end

namespace ManyBases
variable {v : ι → Str N} {I : G × Fin N → Option ι} {J : Fin c → ι} {R : G → Matrix (Fin N) (Fin N) F2}
  (bases : ManyBases v I J R)
include bases

theorem isUnit_det (g : G) : IsUnit (R g).det := (isUnit_iff_isUnit_det _).1 (bases.isUnit g)

theorem filled_mul (g : G) (i : Fin N) : (filled I g * R g) i = (I (g, i)).elim 0 v := funext fun j => by
  rw [filled, diagonal_mul]
  cases row : I (g, i)
  · simp
  · simp [bases.part_of row]

/-- In the basis `R h`, a vector of `U` has no coordinates outside the slots that hold a row. -/
theorem vecMul_filled {h : G} {u : Str N} (mem : u ∈ Submodule.span F2 (Set.range fun i => (I (h, i)).elim 0 v)) :
    u ᵥ* (R h)⁻¹ ᵥ* filled I h = u ᵥ* (R h)⁻¹ := by
  obtain ⟨coefficients, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 mem
  simp only [← bases.filled_mul, ← vecMul_eq_sum, vecMul_vecMul, mul_nonsing_inv_cancel_right _ _ (bases.isUnit_det h),
    filled_mul_self]

/-- So a change of basis is block triangular. -/
theorem triangular (g h : G) : filled I g * (R g * (R h)⁻¹) * filled I h = filled I g * (R g * (R h)⁻¹) := by
  obtain ⟨U, spans, -⟩ := bases.same_span
  rw [← Matrix.mul_assoc]
  refine funext fun i => bases.vecMul_filled (u := (filled I g * R g) i) ?_
  rw [bases.filled_mul, spans h, ← spans g]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem isUnit_newBlock (h g : G) : IsUnit (newBlock I R h g) :=
  .of_mul_eq_one (newBlock I R g h) <| diagonal_parts_inverse (filled_mul_self I g) (filled_mul_self I h)
    (by rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (bases.isUnit_det h), mul_nonsing_inv _ (bases.isUnit_det g)])
    (bases.triangular g h) (bases.triangular h g)

theorem newBlock_self (h : G) : newBlock I R h h = 1 := by
  simp [newBlock, mul_nonsing_inv _ (bases.isUnit_det h)]

/-- The blocks keep their true right sides. -/
theorem newBlock_mulVec (h g : G) (x : Str N) (i : Fin N) :
    (newBlock I R h g *ᵥ newSecret I R h x) i = (I (g, i)).elim 0 v ⬝ᵥ x := by
  have product : newBlock I R h g * filled I h * R h = filled I g * R g := by
    rw [newBlock, add_mul, bases.triangular, mul_assoc _ (1 - _), sub_mul, filled_mul_self, one_mul, sub_self, mul_zero, add_zero,
      mul_assoc, nonsing_inv_mul_cancel_right _ _ (bases.isUnit_det h)]
  rw [newSecret, mulVec_mulVec, ← mul_assoc, product, ← bases.filled_mul]
  rfl

/-- So do the spare rows. -/
theorem newRow_dotProduct (h : G) (x : Str N) (t : Fin c) : newRow R h (v (J t)) ⬝ᵥ newSecret I R h x = v (J t) ⬝ᵥ x := by
  obtain ⟨U, spans, spare⟩ := bases.same_span
  rw [newRow, newSecret, dotProduct_mulVec, ← vecMul_vecMul, bases.vecMul_filled (spans h ▸ spare t), vecMul_vecMul,
    nonsing_inv_mul _ (bases.isUnit_det h), vecMul_one]

end ManyBases

end WorstCaseLpn
