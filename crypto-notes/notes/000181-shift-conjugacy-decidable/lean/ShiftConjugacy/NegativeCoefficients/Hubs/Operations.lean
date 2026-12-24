import ShiftConjugacy.NegativeCoefficients.Hubs.Bordered
/-!
A matrix with a distinguished vertex, the hub. There are two kinds of operation on it: moves on the row and the column
of the hub (`hubMove`), which leave the satellites alone, and words on the satellites (`act`). They commute up to a
change of the coefficients, and both keep the series of first returns to the hub.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter
noncomputable section
variable {τ ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- Loops `h` at the hub, edges `a` from it and `b` to it, and the presentation `W` of the graph on the other vertices,
the satellites. The coefficients may have either sign. -/
@[ext] structure Hub (ι : Type) where
  h : Series
  a : ι → Series
  b : ι → Series
  W : SeriesMatrix ι

namespace Hub
variable (D : Hub ι) (x y x' y' : ι → Series) (P Q P' Q' : SeriesMatrix ι) (e : ι ↪ κ)

/-- The whole matrix; the hub is the index `none`. -/
def mat : SeriesMatrix (Option ι) := bordered (1 - D.h) (-D.a) (-D.b) D.W

/-- The first returns to the hub: a loop, or an excursion through the satellites. -/
def firstReturns : Series := D.h + (D.a ᵥ* D.W⁻¹) ⬝ᵥ D.b

/-- Adds the combination `x` of the other rows to the row of the hub, and the combination `y` of the other columns to
its column. -/
def hubMove : Hub ι := ⟨D.h + x ⬝ᵥ D.b + (D.a - x ᵥ* D.W) ⬝ᵥ y, D.a - x ᵥ* D.W, D.b - D.W *ᵥ y, D.W⟩

/-- Multiplies the satellites' rows by `P` and their columns by `Q`. -/
def act : Hub ι := ⟨D.h, D.a ᵥ* Q, P *ᵥ D.b, P * D.W * Q⟩

/-- Adds isolated satellites. -/
protected def pad : Hub κ := ⟨D.h, padVec e D.a, padVec e D.b, pad e D.W⟩

/-- The transpose. -/
def flip : Hub ι := ⟨D.h, D.b, D.a, D.Wᵀ⟩

/-- All entries are polynomials. -/
structure IsPolynomial : Prop where
  h : D.h ∈ polys
  a : VectorIn polys D.a
  b : VectorIn polys D.b
  W : MatrixIn polys D.W

/-! ## How the operations combine -/

theorem one_sub_mat : 1 - D.mat = bordered D.h D.a D.b (1 - D.W) := by simp [← bordered_one, mat, bordered_sub]

theorem mat_flip : D.flip.mat = D.matᵀ := bordered_transpose.symm

@[simp] theorem hubMove_zero : D.hubMove 0 0 = D := by apply Hub.ext <;> simp [hubMove]

@[simp] theorem act_one : D.act 1 1 = D := by apply Hub.ext <;> simp [act]

theorem hubMove_hubMove : (D.hubMove x y).hubMove x' y' = D.hubMove (x + x') (y + y') := by
  apply Hub.ext <;> simp only [hubMove, add_vecMul, mulVec_add, sub_sub]
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_mulVec]; ring

theorem act_act : (D.act P Q).act P' Q' = D.act (P' * P) (Q * Q') := by apply Hub.ext <;> simp [act, mul_assoc]

theorem hubMove_act : (D.act P Q).hubMove x y = (D.hubMove (x ᵥ* P) (Q *ᵥ y)).act P Q := by
  apply Hub.ext <;> simp [act, hubMove, sub_vecMul, mulVec_sub, dotProduct_mulVec, mul_assoc]

theorem act_hubMove {P Q : SeriesMatrix ι} (hP : Word polys P) (hQ : Word polys Q) :
    (D.hubMove x y).act P Q = (D.act P Q).hubMove (x ᵥ* P⁻¹) (Q⁻¹ *ᵥ y) := by
  simp [hubMove_act, hP.inv_mul, hQ.mul_inv]

theorem pad_hubMove : (D.hubMove x y).pad e = (D.pad e).hubMove (padVec e x) (padVec e y) := by
  apply Hub.ext <;> simp only [hubMove, Hub.pad, vecMul_pad, pad_mulVec, ← padVec_sub, padVec_dot]

theorem pad_act : (D.act P Q).pad e = (D.pad e).act (pad e P) (pad e Q) := by
  apply Hub.ext <;> simp only [act, Hub.pad, vecMul_pad, pad_mulVec, pad_mul]

protected theorem pad_pad (f : κ ↪ μ) : (D.pad e).pad f = D.pad (e.trans f) := by
  apply Hub.ext <;> simp only [Hub.pad, padVec_padVec, pad_pad]

theorem flip_hubMove : (D.hubMove x y).flip = D.flip.hubMove y x := by
  apply Hub.ext <;> simp only [hubMove, flip, vecMul_transpose, mulVec_transpose]
  rw [dotProduct_comm y, dotProduct_comm _ x, dotProduct_sub, sub_dotProduct, dotProduct_mulVec]; ring

theorem flip_act : (D.act P Q).flip = D.flip.act Qᵀ Pᵀ := by
  apply Hub.ext <;> simp only [act, flip, vecMul_transpose, mulVec_transpose, transpose_mul, mul_assoc]

theorem pad_W : (D.pad e).W = pad e D.W := by simp only [Hub.pad]

theorem mat_pad : (D.pad e).mat = pad e.optionMap D.mat := by simp only [mat, Hub.pad, pad_bordered, padVec, mulVec_neg]

theorem mat_act : (D.act P Q).mat = onSatellites P * D.mat * onSatellites Q := by
  simp [mat, act, onSatellites, bordered_mul, neg_vecMul, mulVec_neg]

theorem mat_hubMove : (D.hubMove x y).mat = bordered 1 x 0 1 * D.mat * bordered 1 0 y 1 := by
  simp only [mat, bordered_mul, hubMove]
  apply bordered_congr <;> simp <;> ring

/-! ## What they keep -/

variable {D x y P Q}

theorem firstReturns_hubMove (h : IsUnit D.W.det) (x y) : (D.hubMove x y).firstReturns = D.firstReturns := by
  simp [firstReturns, hubMove, sub_vecMul, dotProduct_mulVec, mul_nonsing_inv _ h, nonsing_inv_mul _ h]

theorem firstReturns_act (hP : Word polys P) (hQ : Word polys Q) : (D.act P Q).firstReturns = D.firstReturns := by
  simp [firstReturns, act, Matrix.mul_inv_rev, dotProduct_mulVec, mul_nonsing_inv_cancel_left _ _ hQ.unit,
    nonsing_inv_mul_cancel_right _ _ hP.unit]

theorem firstReturns_pad (h : IsUnit D.W.det) (e : ι ↪ κ) : (D.pad e).firstReturns = D.firstReturns := by
  simp only [firstReturns, Hub.pad, pad_inv h, vecMul_pad, padVec_dot]

theorem IsPolynomial.mat (h : D.IsPolynomial) : MatrixIn polys D.mat :=
  .bordered (sub_mem (one_mem _) h.h) h.a.neg h.b.neg h.W

theorem IsPolynomial.hubMove (h : D.IsPolynomial) (hx : VectorIn polys x) (hy : VectorIn polys y) :
    (D.hubMove x y).IsPolynomial := by
  obtain ⟨_, _, _, _⟩ := h
  constructor <;> dsimp only [Hub.hubMove] <;> mem

theorem IsPolynomial.act (h : D.IsPolynomial) (hP : Word polys P) (hQ : Word polys Q) : (D.act P Q).IsPolynomial :=
  ⟨h.h, h.a.vecMul hQ.matrixIn, hP.matrixIn.mulVec h.b, (hP.matrixIn.mul h.W).mul hQ.matrixIn⟩

theorem IsPolynomial.pad (h : D.IsPolynomial) (e : ι ↪ κ) : (D.pad e).IsPolynomial :=
  ⟨h.h, h.a.padVec e, h.b.padVec e, h.W.pad e⟩

/-! ## They are moves on the whole matrix -/

theorem move_row (D : Hub ι) (hx : VectorIn polys x) : DifferByMove D.mat (D.hubMove x 0).mat 1 :=
  ⟨_, by mem, separated_row x,
    .inl ⟨by rw [mat_hubMove, bordered_one, mul_one, ← one_add_mul, ← bordered_one, bordered_add]; simp, rfl⟩⟩

theorem move_col (D : Hub ι) (x : ι → Series) (hy : VectorIn polys y) :
    DifferByMove (D.hubMove x 0).mat (D.hubMove x y).mat (hubCol y) :=
  ⟨_, by mem, separated_col y,
    .inr ⟨by rw [mat_hubMove, mat_hubMove, bordered_one, mul_one, ← mul_one_add, ← bordered_one, bordered_add]; simp,
      by simp [hubCol, ← bordered_one, bordered_add]⟩⟩

theorem move_left {i j : ι} {z : Series} (h : i ≠ j) (hz : z ∈ polys) (D : Hub ι) :
    DifferByMove D.mat (D.act (𝐞 i j z) 1).mat (onSatellites 1) :=
  ⟨_, by mem, (separated_single (a := z) h).bordered, .inl ⟨by
    simp [mat, act, bordered_mul, bordered_add, transvection, add_mul, add_mulVec, mulVec_neg, -neg_add_rev, neg_add],
      onSatellites_one⟩⟩

theorem move_right {i j : ι} {z : Series} (h : i ≠ j) (hz : z ∈ polys) (D : Hub ι) :
    DifferByMove D.mat (D.act 1 (𝐞 i j z)).mat (onSatellites (𝐞 i j z)) :=
  ⟨_, by mem, (separated_single (a := z) h).bordered, .inr ⟨by
    simp [mat, act, bordered_mul, bordered_add, transvection, mul_add, vecMul_add, neg_vecMul, -neg_add_rev, neg_add],
    by simp [onSatellites, transvection, ← bordered_one, bordered_add]⟩⟩

end Hub

variable {D : Hub ι} {m m' : Matrix τ (Option ι) Series}

theorem SameModRows.act {P : SeriesMatrix ι} (h : m ≡ m' [ROWS D.mat]) (hP : Word polys P) (Q : SeriesMatrix ι) :
    m * onSatellites Q ≡ m' * onSatellites Q [ROWS (D.act P Q).mat] := D.mat_act P Q ▸ h.words hP.onSatellites _

theorem SameModRows.hubMove {x : ι → Series} (h : m ≡ m' [ROWS D.mat]) (hx : VectorIn polys x) (y : ι → Series) :
    m * hubCol y ≡ m' * hubCol y [ROWS (D.hubMove x y).mat] := D.mat_hubMove x y ▸ h.words (word_row hx) _

/-- The effect on markings of `Hub.act_hubMove`. -/
theorem mul_hubCol_mul_onSatellites {Q : SeriesMatrix ι} (hQ : Word polys Q) (m : Matrix τ (Option ι) Series)
    (y : ι → Series) : m * hubCol y * onSatellites Q = m * onSatellites Q * hubCol (Q⁻¹ *ᵥ y) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, onSatellites_mul_hubCol, mulVec_mulVec, hQ.mul_inv, one_mulVec]

end
end ShiftConjugacy
