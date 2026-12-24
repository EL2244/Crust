import ShiftConjugacy.NegativeCoefficients.Class.SafeLetters
import ShiftConjugacy.NegativeCoefficients.Class.OnGraphs
/-!
# Matrices with negative coefficients present shifts (Section 6)

Positivity can be relaxed to an open condition, in three steps.

1. `Doubling`. A negative edge is read as a forbidden path. A graph N_{Y,Z} of twice the size enforces the prohibition
   (`Suitable.presentation`), and a move on N is a move on this graph (`Suitable.move`).
2. `Room`. The paths that circle at a hub are so many that they can match the negative terms of any series of small
   norm Σ |x_k| r^k (`exists_room`, Lemma 6.2).
3. `Class/`. This gives a class χ, called `signedClass`, to marked matrices with coefficients of either sign
   (Proposition 6.1).

The rest of the proof uses three properties of χ.

* On a rich graph it is the class of the graph (`class_of_richHub`).
* All moves on the row and the column of the hub keep it (`class_hubMove`).
* Safe letters on the other vertices keep it (`class_kept`, below).

The paper defines χ on one set Ω, for a fixed size and one length m of the edges at the hub. Here the whole matrix is
given as a `Hub`, and a satellite is any vertex other than the hub. Each satellite has its own length, and the row and
column of the hub may first be moved into place. The condition then bears on the satellites alone (`Safe`, in
`SafeSteps`), with a constant that does not depend on their number.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Signed
variable [Radius] {τ ι : Type} [Fintype ι] [DecidableEq ι] {f : Series}
variable (P : Room f) {D : Hub ι} {mark : Matrix τ (Option ι) Series}

/-- A pair (I + WT, (I + TW)⁻¹), which fixes the satellites, has the same effect on the marked matrix as two moves at
the hub. -/
theorem Hub.fixing_pair {T Q : SeriesMatrix ι} (hT : MatrixIn polys T) (hQ : MatrixIn polys Q)
    (e : Q * (1 + T * D.W) = 1) : D.act (1 + D.W * T) Q = D.hubMove (D.a ᵥ* Q ᵥ* T) (-(T *ᵥ D.b)) ∧
      onSatellites Q ≡ hubCol (-(T *ᵥ D.b)) [ROWS (D.act (1 + D.W * T) Q).mat] := by
  have hW : (1 + D.W * T) * D.W * Q = D.W := by
    rw [show (1 + D.W * T) * D.W = D.W * (1 + T * D.W) by noncomm_ring, mul_assoc, mul_eq_one_comm.1 e, mul_one]
  have ha : D.a - D.a ᵥ* Q ᵥ* T ᵥ* D.W = D.a ᵥ* Q := by
    rw [sub_eq_iff_eq_add, vecMul_vecMul, vecMul_vecMul, ← vecMul_add, ← mul_one_add, e, vecMul_one]
  have hb : Q * T * (1 + D.W * T) = T := by
    rw [show Q * T * (1 + D.W * T) = Q * (1 + T * D.W) * T by noncomm_ring, e, one_mul]
  rw [mul_one_add, ← mul_assoc] at e
  refine ⟨?_, bordered 0 0 0 (Q * T), by mem, ?_⟩
  · apply Hub.ext <;> simp only [Hub.act, Hub.hubMove, ha, hW]
    · simp [dotProduct_mulVec]
    · simp [add_mulVec, mulVec_neg]
  · simp [Hub.mat, Hub.act, hubCol, onSatellites, bordered_mul, bordered_add, mulVec_neg, hW, hb, e]

/-- **Safe letters on the satellites keep χ**, and so do the pairs that fix the satellites. -/
theorem class_kept (hD : D.IsPolynomial) (hf : D.firstReturns = f) (hm : MatrixIn polys mark)
    (target : Set (Marked τ)) :
    KeptBySafeSteps P.c D.W fun A B => signedClass P (D.act A B) (mark * onSatellites B) = target where
  row A B i j z hA hB hij hz safe := Eq.congr_left <| by
    simpa [Hub.act_act] using
      class_safe_row (mark * onSatellites B) (hD.act hA hB) ((Hub.firstReturns_act hA hB).trans hf) hij hz safe
  col A B i j z hA hB hij hz safe := Eq.congr_left <| by
    simpa [Hub.act_act, Matrix.mul_assoc, onSatellites_mul] using
      class_safe_col (mark * onSatellites B) (hD.act hA hB) ((Hub.firstReturns_act hA hB).trans hf) hij hz safe
  fix A B T Q hA hB hT hQ e := by
    obtain ⟨hubs, marks⟩ := Hub.fixing_pair hT hQ e
    rw [← Hub.act_act, ← onSatellites_mul, ← Matrix.mul_assoc, class_congr P ((marks.mul_left hm).act hA B), hubs,
      class_hubMove_act ((hD.a.vecMul hQ).vecMul hT) (hT.mulVec hD.b).neg hA hB]

end ShiftConjugacy
