import ShiftConjugacy.CommonLimit.MatchedHubs.Matched
/-!
# A new hub in the middle of a set of paths

A row vector a and a column vector b describe the paths b · a of a graph. We lengthen both halves by a factor s, and put
a new hub where they meet. If the vectors for two graphs correspond under an equivalence, the two new hubs match.

This is clear when the equivalence takes the vectors exactly to one another. But they correspond only modulo the rows
and columns of the graph, and a move that changes them also changes the product b · a that was subtracted. The way round
is one more satellite (`auxiliaryHub`), in which a and b appear without being multiplied.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter
noncomputable section
variable {τ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A new hub, through which the paths (s b)(s a) of the graph of `D.W` are led. -/
def insertHub (s : Series) (D : Hub ι) : Hub ι := ⟨0, s • D.a, s • D.b, D.W + vecMulVec (s • D.b) (s • D.a)⟩

theorem insertHub_pad (s : Series) (D : Hub ι) (e : ι ↪ κ) : (insertHub s D).pad e = insertHub s (D.pad e) := by
  simp only [insertHub, Hub.pad, pad_add_vecMulVec, padVec_smul]

theorem insertHub_act (s : Series) (D : Hub ι) (P Q : SeriesMatrix ι) :
    (insertHub s D).act P Q = insertHub s (D.act P Q) := by
  simp only [insertHub, Hub.act, mul_add, add_mul, mul_vecMulVec, vecMulVec_mul, smul_vecMul, mulVec_smul]

theorem insertHub_flip (s : Series) (D : Hub ι) : (insertHub s D).flip = insertHub s D.flip := by
  simp only [insertHub, Hub.flip, transpose_add, transpose_vecMulVec]

/-- One more satellite plays the hub, so that moves on its row and column become words on the satellites. -/
def auxiliaryHub (s : Series) (D : Hub ι) : Hub (Option ι) :=
  ⟨1, -Pi.single none 1, Pi.single none 1, bordered (1 + s * s * D.h) (s • D.a) (-(s • D.b)) D.W⟩

variable {s : Series} {D : Hub ι} {m n : Matrix τ ι Series}

theorem offHub_mul_bordered (m : Matrix τ ι Series) (h : Series) (a : ι → Series) (W : SeriesMatrix ι) :
    offHub m * bordered h a 0 W = offHub (m * W) :=
  Matrix.ext (by rintro s (_ | j) <;> simp [offHub, Matrix.mul_apply, Fintype.sum_option])

/-- The new hub does not change the module. -/
theorem SameModRows.insertHub (c : m ≡ n [ROWS D.W]) (hb : VectorIn polys (s • D.b)) :
    offHub m ≡ offHub n [ROWS (insertHub s D).mat] := by
  obtain ⟨Y, hY, rfl⟩ := c
  refine (sameModRows_word_mul (word_col hb)).1 ⟨offHub Y, padCols_some Y ▸ hY.padCols _, ?_⟩
  rw [show bordered 1 0 (s • D.b) 1 * (ShiftConjugacy.insertHub s D).mat = bordered 1 (-(s • D.a)) 0 D.W by
    simp [ShiftConjugacy.insertHub, Hub.mat, bordered_mul], offHub_mul_bordered]
  exact Matrix.ext (by rintro s (_ | j) <;> simp [offHub])

/-- In the auxiliary form, the vectors matter only up to moves at the hub. -/
theorem auxiliaryHub_hubMove (hs : s ∈ polys) (D : Hub ι) (hm : MatrixIn polys m) {x y : ι → Series}
    (hx : VectorIn polys x) (hy : VectorIn polys y) :
    HubRelated (auxiliaryHub s D) (offHub (offHub m)) (auxiliaryHub s (D.hubMove x y)) (offHub (offHub m)) := by
  have hubs : auxiliaryHub s (D.hubMove x y) =
      (auxiliaryHub s D).act (bordered 1 (-(s • x)) 0 1) (bordered 1 0 (s • y) 1) := by
    apply Hub.ext <;> simp only [auxiliaryHub, Hub.act, Hub.hubMove, bordered_mul, neg_vecMul]
    · funext i; cases i <;> simp
    · funext i; cases i <;> simp
    · apply bordered_congr <;> simp [smul_vecMul, mulVec_smul, smul_sub] <;> first | module | ring
  refine ⟨_, _, 0, 0, word_row (hx.smul hs).neg, word_col (hy.smul hs), .zero, .zero,
    by rw [Hub.hubMove_zero, hubs], ?_⟩
  -- The row of the hub says that the generator of the extra satellite is 0.
  rw [hubCol_zero, Matrix.mul_one, offHub_mul_onSatellites]
  refine ⟨of fun k i => i.elim (-(m k ⬝ᵥ (s • y))) 0, ?_, Matrix.ext ?_⟩
  · rintro k (_ | i); exacts [neg_mem (VectorIn.dot (hm k) (hy.smul hs)), zero_mem _]
  · rintro k (_ | _ | j) <;>
      simp [offHub, Matrix.mul_apply, Fintype.sum_option, auxiliaryHub, Hub.mat, dotProduct, Matrix.one_apply]

/-- Pivoting at the extra satellite isolates it, and leaves the new hub. -/
theorem auxiliaryHub_insertHub (hs : s ∈ polys) (m : Matrix τ ι Series) (ha : VectorIn polys D.a)
    (hb : VectorIn polys D.b) (loopless : D.h = 0) :
    HubRelated (auxiliaryHub s D) (offHub (offHub m)) ((insertHub s D).pad .some) (offHub (offHub m)) := by
  refine ⟨_, _, -Pi.single none 1, Pi.single none 1, word_col (hb.smul hs), word_row (ha.smul hs).neg,
    by mem, by mem, ?_, .of_eq ?_⟩
  · simp only [auxiliaryHub, insertHub, loopless, mul_zero, add_zero]
    generalize s • D.a = a
    generalize s • D.b = b
    have pivot : bordered 1 0 b 1 * bordered 1 a (-b) D.W * bordered 1 (-a) 0 1 =
        bordered 1 0 0 (D.W + vecMulVec b a) := by simp [bordered_mul, add_comm]
    have padded (a : ι → Series) : padVec .some a = fun i => i.elim 0 a := funext fun
      | none => padVec_out _ _ Option.some_ne_none
      | some i => padVec_apply .some a i
    apply Hub.ext <;> simp only [Hub.act, Hub.hubMove, Hub.pad, pivot, padded, neg_vecMul, pad_some]
    · simp
    · funext i; cases i <;> simp
    · funext i; cases i <;> simp
  · rw [offHub_mul_onSatellites, offHub_mul_bordered, Matrix.mul_one]
    refine Matrix.ext ?_
    rintro k (_ | _ | j) <;> simp [offHub, hubCol, Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply]

/-- Words take the marked matrix `D.W` to the marked matrix `E.W`, and take the row `D.a` and the column `D.b` to those
of `E`, up to moves at the hub. -/
def VectorsCorrespond (D : Hub ι) (m : Matrix τ ι Series) (E : Hub κ) (m' : Matrix τ κ Series) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν) (e : ι ↪ ν) (e' : κ ↪ ν) (P Q : SeriesMatrix ν) (x y : ν → Series),
    Word polys P ∧ Word polys Q ∧ VectorIn polys x ∧ VectorIn polys y ∧ E.pad e' = ((D.pad e).act P Q).hubMove x y ∧
      padCols e m * Q ≡ padCols e' m' [ROWS (E.pad e').W]

/-- **Corresponding vectors give matched hubs.** Apply the words, pass to the auxiliary form, make the moves there, and
come back. -/
theorem VectorsCorrespond.matched {E : Hub κ} {m' : Matrix τ κ Series} (h : VectorsCorrespond D m E m') (hs : s ∈ polys)
    (hD : D.IsPolynomial) (hm : MatrixIn polys m) (looplessD : D.h = 0) (looplessE : E.h = 0) :
    Matched (insertHub s D) m (insertHub s E) m' := by
  obtain ⟨ν, _, _, e, e', P, Q, x, y, hP, hQ, hx, hy, h, c⟩ := h
  have before := (hD.pad e).act hP hQ
  have after : (E.pad e').IsPolynomial := h ▸ before.hubMove hx hy
  have words := hubRelated_pad_act (insertHub s (D.pad e)) (padCols e m) hP hQ .some
  have moves := auxiliaryHub_hubMove hs ((D.pad e).act P Q) ((hm.padCols e).mul hQ.matrixIn) hx hy
  have marks := (c.insertHub (after.b.smul hs)).pad (.optionMap .some)
  rw [← h] at moves
  simp only [insertHub_act, ← Hub.mat_pad, padCols_offHub, padCols_some] at words marks
  refine ⟨Option ν, inferInstance, inferInstance, e.trans .some, e'.trans .some, ?_⟩
  rw [← Hub.pad_pad, ← Hub.pad_pad, insertHub_pad s D, insertHub_pad s E, ← padCols_padCols, ← padCols_padCols,
    padCols_some, padCols_some]
  exact (((words.trans (auxiliaryHub_insertHub hs _ before.a before.b looplessD).symm).trans moves).trans
    (auxiliaryHub_insertHub hs _ after.a after.b looplessE)).trans marks.hubRelated

end
end ShiftConjugacy
