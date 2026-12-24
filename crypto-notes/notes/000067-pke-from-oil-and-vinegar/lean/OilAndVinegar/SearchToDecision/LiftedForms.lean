import OilAndVinegar.Background.Lift
import OilAndVinegar.Forms
import Shared.LinearAlgebra.Blocks

/-!
# Bringing the oil space into shape (Section 6.2, "Samples with a fixed key")

Section 2.1 supposes that the oil space is spanned by the columns of a matrix `(U; I)`. This fails for a constant
fraction of the oil spaces, and we can afford to lose only an exponentially small one. So let `π` be invertible on the
oil space, which is then spanned by the columns of a matrix `U` with `π U = I`. We append `π x` to each vector `x` and
lift the forms to the `n + o` variables. The lifts vanish on the columns of `(U; I)`.
-/

noncomputable section
namespace OilAndVinegar.Search
open Matrix Submodule

variable {F : Type} [Field F] {n o : ℕ} (type : FormType) (π : Matrix (Fin o) (Fin n) F) {U : Matrix (Fin n) (Fin o) F}

/-- A matrix `Λ` of side `n + o`. -/
abbrev Lifted (F : Type) (n o : ℕ) : Type := Matrix (Fin n ⊕ Fin o) (Fin n ⊕ Fin o) F

/-- The form `Jᵀ Λ̄ J`, where `J = (I; π)`. -/
def pullBack (Λ : Lifted F n o) : Matrix (Fin n) (Fin n) F :=
  let J : Matrix (Fin n ⊕ Fin o) (Fin n) F := fromRows 1 π
  bar type.sign (Jᵀ * Λ * J)

/-- The lift of a form over this map, with coins `r`. -/
def liftForm (M : Matrix (Fin n) (Fin n) F) (r : Lifted F n o) : Lifted F n o :=
  lift (pullBack type π) (fun M => fromBlocks (type.half M) 0 0 0) M r

theorem pullBack_add (Λ Λ' : Lifted F n o) : pullBack type π (Λ + Λ') = pullBack type π Λ + pullBack type π Λ' := by
  simp only [pullBack, Matrix.mul_add, Matrix.add_mul, bar_add]

theorem half_add (M M' : Matrix (Fin n) (Fin n) F) : type.half (M + M') = type.half M + type.half M' := by
  cases type
  · ext i j
    by_cases above : i < j <;> simp [FormType.half, above]
  · exact smul_add _ M M'

theorem liftForm_add (M M' : Matrix (Fin n) (Fin n) F) (r r' : Lifted F n o) :
    liftForm type π (M + M') (r + r') = liftForm type π M r + liftForm type π M' r' := by
  simp only [liftForm, lift, pullBack_add, add_sub_add_comm, half_add]
  rw [add_add_add_comm r _ r', fromBlocks_add]
  simp only [add_zero]

/-- Every `Λ` is a possible lift of its own form. -/
theorem liftForm_pullBack (Λ : Lifted F n o) : liftForm type π (pullBack type π Λ) Λ = Λ := by
  have half_zero : type.half (0 : Matrix (Fin n) (Fin n) F) = 0 := by cases type <;> ext <;> simp [FormType.half]
  simp [liftForm, lift, half_zero]

variable {type} in
/-- The lift of a form is a preimage of it, whatever the coins are. -/
theorem pullBack_liftForm [Fintype F] (allowed : type.AllowedOver F) {M : Matrix (Fin n) (Fin n) F}
    (form : IsForm type M) (r : Lifted F n o) : pullBack type π (liftForm type π M r) = M := by
  have difference : IsForm type (M - pullBack type π r) := by
    rw [← bar_half allowed form, pullBack, ← bar_sub]
    exact isForm_bar type _
  have corner (L : Matrix (Fin n) (Fin n) F) : pullBack type π (fromBlocks L 0 0 0) = bar type.sign L := by
    simp [pullBack, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  exact apply_lift (pullBack_add type π) (by rw [corner, bar_half allowed difference])

/-- The form `Λ̄` vanishes on the columns of `(U; I)`. -/
def VanishesOnGraph (σ : F) (U : Matrix (Fin n) (Fin o) F) (Λ : Lifted F n o) : Prop :=
  let B : Matrix (Fin n ⊕ Fin o) (Fin o) F := fromRows U 1
  Bᵀ * bar σ Λ * B = 0

variable {π} in
/-- The oil space becomes the column space of `J U = (U; I)`. -/
theorem vanishesOn_pullBack_iff (inverse : π * U = 1) (Λ : Lifted F n o) :
    VanishesOn (pullBack type π Λ) (span F (Set.range U.col)) ↔ VanishesOnGraph type.sign U Λ := by
  have columns (M : Matrix (Fin n) (Fin n) F) : VanishesOn M (span F (Set.range U.col)) ↔ Uᵀ * (M * U) = 0 := by
    simp [vanishesOn_span_iff, ← Matrix.ext_iff, Matrix.mul_apply, dotProduct, mulVec]
  have graph : (fromRows U 1 : Matrix (Fin n ⊕ Fin o) (Fin o) F) = fromRows (1 : Matrix (Fin n) (Fin n) F) π * U := by
    rw [fromRows_mul, Matrix.one_mul, inverse]
  simp only [columns, VanishesOnGraph, graph, pullBack, bar_conj]
  simp only [transpose_mul, Matrix.mul_assoc]

end OilAndVinegar.Search
