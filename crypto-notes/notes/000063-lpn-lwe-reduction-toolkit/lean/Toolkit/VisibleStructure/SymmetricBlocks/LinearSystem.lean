import Toolkit.VisibleStructure.SymmetricBlocks.Blocks
import Toolkit.VisibleStructure.SymmetricBlocks.LeftInverses
/-!
# Step 1: a linear system for `X`

For a left-invertible `X`, there are symmetric blocks with `Aᵢ = Sᵢ X` if and only if both `Xᵀ Aᵢ` are symmetric. This is
condition (8.3). It consists of `d (d - 1)` equations, which are linear in `X` and also in `A`.
-/
namespace Toolkit.SymmetricBlocks
noncomputable section
open Classical Law Matrix
open Fintype (card)

/-- There is one equation for each block and each place above the diagonal. -/
abbrev Equation (d : ℕ) := Bool × {place : Fin d × Fin d // place.1 < place.2}

theorem card_equation (d : ℕ) : card (Equation d) + d ≤ d * d := by
  let place : Equation d ⊕ Fin d → Fin d × Fin d := Sum.elim (fun e => bif e.1 then e.2.1 else e.2.1.swap) fun x => (x, x)
  have distinct : Function.Injective place := by
    rintro (⟨_ | _, ⟨a, b⟩, (_ : a < b)⟩ | x) (⟨_ | _, ⟨a', b'⟩, (_ : a' < b')⟩ | x') <;> simp [place] <;> omega
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective place distinct

variable {R : Type} [CommRing R] {n d : ℕ}

/-- How far two square matrices are from being symmetric. -/
def asymmetry (Z : Bool → Mat R d d) (e : Equation d) : R := Z e.1 e.2.1.1 e.2.1.2 - Z e.1 e.2.1.2 e.2.1.1

/-- The two matrices with the entries `y` above the diagonal, and zeros elsewhere. -/
def upper (y : Equation d → R) (i : Bool) : Mat R d d :=
  of fun a b => if above : a < b then y (i, ⟨(a, b), above⟩) else 0

theorem asymmetry_upper (y : Equation d → R) : asymmetry (upper y) = y := by
  funext ⟨i, ⟨a, b⟩, (above : a < b)⟩
  simp [asymmetry, upper, above, above.not_gt]

theorem asymmetry_add (Z Z' : Bool → Mat R d d) :
    asymmetry (fun i => Z i + Z' i) = asymmetry Z + asymmetry Z' :=
  funext fun _ => add_sub_add_comm ..

theorem asymmetry_eq_zero {Z : Bool → Mat R d d} : asymmetry Z = 0 ↔ ∀ i, (Z i)ᵀ = Z i := by
  refine ⟨fun zero i => Matrix.ext fun a b => ?_, fun symm => funext fun e => ?_⟩
  · rcases lt_trichotomy a b with above | rfl | below
    · exact (sub_eq_zero.1 (congrFun zero (i, ⟨(a, b), above⟩))).symm
    · rfl
    · exact sub_eq_zero.1 (congrFun zero (i, ⟨(b, a), below⟩))
  · exact sub_eq_zero.2 (congrFun (congrFun (symm e.1) _) _)

/-! ## The equations -/

/-- The left sides of the equations (8.3). -/
def equations (A : Blocks R n d) (X : Mat R n d) : Equation d → R := asymmetry fun i => Xᵀ * block A i

theorem equations_add_right (A : Blocks R n d) (X X' : Mat R n d) :
    equations A (X + X') = equations A X + equations A X' := by
  simp only [equations, transpose_add, Matrix.add_mul, asymmetry_add]

theorem equations_add_left (X : Mat R n d) (A A' : Blocks R n d) :
    equations (A + A') X = equations A X + equations A' X := by
  simp only [equations, block_add, Matrix.mul_add, asymmetry_add]

variable {A : Blocks R n d} {X : Mat R n d} {Y : Mat R d n}

theorem equations_eq_zero : equations A X = 0 ↔ ∀ i, (block A i)ᵀ * X = Xᵀ * block A i := by
  simp only [equations, asymmetry_eq_zero, transpose_mul, transpose_transpose]

/-- As equations for `A`, they are independent whenever `X` is left-invertible. -/
theorem equations_onto (inverse : Y * X = 1) : Function.Surjective fun A : Blocks R n d => equations A X := fun y =>
  ⟨ofBlocks fun i => Yᵀ * upper y i, by
    simp only [equations, block_ofBlocks, ← Matrix.mul_assoc, ← transpose_mul, inverse, transpose_one, Matrix.one_mul]
    exact asymmetry_upper y⟩

/-- The condition is necessary. -/
theorem BothSymmetric.equations_mul {S : Blocks R n n} (symm : BothSymmetric S) (X : Mat R n d) :
    equations (S * X) X = 0 :=
  equations_eq_zero.2 fun i => by rw [block_mul, transpose_mul, symm i, Matrix.mul_assoc]

/-- Symmetric blocks `S` with `S X = A`, if there are any and `Y` is a left inverse of `X`. -/
def extend (X : Mat R n d) (Y : Mat R d n) (A : Blocks R n d) : Blocks R n n :=
  ofBlocks fun i => block A i * Y + Yᵀ * ((block A i)ᵀ - Xᵀ * block A i * Y)

/-- The condition is sufficient. -/
theorem extend_spec (inverse : Y * X = 1) (solution : equations A X = 0) :
    BothSymmetric (extend X Y A) ∧ extend X Y A * X = A := by
  have symm := equations_eq_zero.1 solution
  refine ⟨fun i => ?_, ext_blocks fun i => ?_⟩
  · simp only [extend, block_ofBlocks, Matrix.mul_sub, transpose_add, transpose_sub, transpose_mul, transpose_transpose,
      symm]
    simp only [Matrix.mul_assoc]; abel
  · rw [block_mul, extend, block_ofBlocks, Matrix.add_mul, Matrix.mul_assoc Yᵀ, Matrix.sub_mul, symm]
    simp [Matrix.mul_assoc, inverse]

/-! ## The coefficients of the equations for `X` -/

/-- The coefficients, with a row for each entry of `X` and a column for each equation. -/
def system (A : Blocks R n d) : Matrix (Fin n × Fin d) (Equation d) R := of fun entry e =>
  (if entry.2 = e.2.1.1 then A (e.1, entry.1) e.2.1.2 else 0) - if entry.2 = e.2.1.2 then A (e.1, entry.1) e.2.1.1 else 0

theorem equations_eq_system (A : Blocks R n d) (v : Fin n × Fin d → R) :
    equations A (of fun x y => v (x, y)) = v ᵥ* system A := by
  funext e
  simp [equations, asymmetry, system, block, vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, mul_sub,
    Finset.sum_sub_distrib]

/-- The equations that `A` imposes on `X` are independent over the residue field. -/
def Independent (A : Blocks R n d) : Prop := LeftInvertible (system A)

/-- A left inverse of the coefficients solves the equations for any right side. -/
theorem solves_system {N : Matrix (Equation d) (Fin n × Fin d) R} (inverse : N * system A = 1) (y : Equation d → R) :
    equations A (of fun a b => (y ᵥ* N) (a, b)) = y := by
  rw [equations_eq_system, vecMul_vecMul, inverse, vecMul_one]

end
end Toolkit.SymmetricBlocks
