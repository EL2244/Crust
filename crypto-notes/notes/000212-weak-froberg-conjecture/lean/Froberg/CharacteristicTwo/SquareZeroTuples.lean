import Froberg.Quadrics.Mixing
/-!
# Square-zero tuples

In characteristic two, squaring is additive. So every form of positive degree in Rₙ has square zero, and commuting
matrices of square zero still have square zero after they are mixed.
-/
noncomputable section
namespace Froberg
open ModSquares

variable {F : Type*} [Field F] {n m d : ℕ}

variable (F n m d) in
/-- A commuting tuple of `m` matrices of degree `d` over Rₙ, each of which has square zero. -/
structure SquareZeroTuple extends CommutingTuple (forms F n) fun _ : Fin m => d where
  mul_self : ∀ i, matrix i * matrix i = 0

/-- It does not matter how the rows and columns of the matrices are labelled. -/
theorem SquareZeroTuple.exists_of_matrices {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Fin m → Matrix ι ι (ModSquares F n)} (degree : ∀ i, HasDegree (forms F n) (A i) d)
    (commute : ∀ i l, Commute (A i) (A l)) (mul_self : ∀ i, A i * A i = 0) :
    ∃ B : SquareZeroTuple F n m d, B.series ≼ normalizedSeries (forms F n) A :=
  let labels : Fin (Fintype.card (ι × Unit)) ≃ ι × Unit := (Fintype.equivFin _).symm
  ⟨{ size := Fintype.card (ι × Unit)
     size_pos := Fintype.card_pos
     matrix i := onLeft labels (A i)
     degree i := (degree i).onLeft labels
     commute i l := (commute i l).map _
     mul_self i := by rw [← map_mul, mul_self, map_zero] }, normalizedSeries_onLeft_le labels A⟩

variable [CharP F 2]

variable (F) in
theorem add_self_eq_zero_of_charTwo {M : Type*} [AddCommGroup M] [Module F M] (v : M) : v + v = 0 := by
  rw [← two_smul F v, CharTwo.two_eq_zero, zero_smul]

variable (F) in
/-- The sum of two commuting elements of square zero has square zero. -/
theorem add_mul_self_eq_zero {R : Type*} [Ring R] [Algebra F R] {a b : R} (h : Commute a b) (ha : a * a = 0)
    (hb : b * b = 0) : (a + b) * (a + b) = 0 := by
  rw [add_mul, mul_add, mul_add, ha, hb, zero_add, add_zero, h.eq, add_self_eq_zero_of_charTwo F]

/-- Every form of positive degree in Rₙ has square zero. -/
theorem ModSquares.mul_self_eq_zero (hd : 1 ≤ d) {f : ModSquares F n} (hf : f ∈ forms F n d) : f * f = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let squareZero : Submodule F (ModSquares F n) :=
    { carrier := {a | a * a = 0}
      zero_mem' := mul_zero (0 : ModSquares F n)
      add_mem' ha hb := add_mul_self_eq_zero F (.all _ _) ha hb
      smul_mem' := fun c a (ha : a * a = 0) => show c • a * c • a = 0 by rw [smul_mul_smul_comm, ha, smul_zero] }
  refine generates.spans d squareZero (fun j a _ => show var F j * a * (var F j * a) = 0 from ?_) hf
  rw [mul_mul_mul_comm, var_mul_self, zero_mul]

/-- The cross term in the square of a Kronecker sum has a factor 2. -/
theorem pencil_mul_self {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
    [DecidableEq κ] (pairs : κ ≃ ι × ι') (s : F) {A : Matrix ι ι (ModSquares F n)} {B : Matrix ι' ι' (ModSquares F n)}
    (hA : A * A = 0) (hB : B * B = 0) : pencil pairs s A B * pencil pairs s A B = 0 := by
  refine add_mul_self_eq_zero F (((commute_onLeft_onRight pairs A B).smul_left (1 - s)).smul_right s) ?_ ?_
  · rw [smul_mul_smul_comm, ← map_mul, hA, map_zero, smul_zero]
  · rw [smul_mul_smul_comm, ← map_mul, hB, map_zero, smul_zero]

namespace SquareZeroTuple

/-- Forms are a square-zero tuple of size one. -/
def ofForms (hd : 1 ≤ d) (f : Fin m → ModSquares F n) (hf : ∀ i, f i ∈ forms F n d) : SquareZeroTuple F n m d where
  toCommutingTuple := .ofForms f hf
  mul_self i := show (f i • 1 : Matrix (Fin 1) (Fin 1) (ModSquares F n)) * f i • 1 = 0 by
    rw [smul_mul_smul_comm, ModSquares.mul_self_eq_zero hd (hf i), zero_smul]

/-- The mixture of two square-zero tuples is square-zero. -/
def mix (A B : SquareZeroTuple F n m d) (s : F) : SquareZeroTuple F n m d where
  toCommutingTuple := A.toCommutingTuple.mix B.toCommutingTuple s
  mul_self i := pencil_mul_self finProdFinEquiv.symm s (A.mul_self i) (B.mul_self i)

/-- **Lemma 6.3, for square-zero tuples.** -/
theorem exists_le_both [Infinite F] (A B : SquareZeroTuple F n m d) :
    ∃ C : SquareZeroTuple F n m d, C.series ≼ A.series ∧ C.series ≼ B.series :=
  (A.exists_mix_le B.toCommutingTuple).elim fun s hs => ⟨A.mix B s, hs⟩

end SquareZeroTuple
end Froberg
