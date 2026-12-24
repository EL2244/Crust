import SearchToDecision.Codes.Shortening
import SearchToDecision.Circuits.Echelon
import SearchToDecision.Circuits.Estimates

/-!
# Row reduction by a circuit

To turn independent columns `P` into the first unit vectors, stack a left inverse of `P` on a basis of the vectors that vanish
on `P`.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix LinearCode
open Fintype (card)

variable {F E ρ ρ' ι α : Type} [Field F] [Fintype E] [DecidableEq E] [Fintype ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype ι]

variable (ρ) in
/-- A basis of the row space of a matrix of rank `card ρ`: its echelon form, for some numbering of the columns. -/
def rowBasis (Y : Matrix ρ' ι F) : Matrix ρ ι F :=
  (echelonForm (card ρ) (Y.submatrix id (Fintype.equivFin ι).symm)).submatrix (Fintype.equivFin ρ) (Fintype.equivFin ι)

theorem ofGenerator_rowBasis {Y : Matrix ρ' ι F} (rank : Y.rank = card ρ) : ofGenerator (rowBasis ρ Y) = ofGenerator Y := by
  obtain ⟨Y, rfl⟩ : ∃ Y' : Matrix ρ' _ F, Y = Y'.submatrix id (Fintype.equivFin ι) :=
    ⟨Y.submatrix id (Fintype.equivFin ι).symm, by simp⟩
  replace rank : Y.rank = card ρ := (rank_submatrix Y (.refl ρ') (Fintype.equivFin ι)).symm.trans rank
  have same := (echelon_spec ((dim_ofGenerator_eq_rank Y).trans rank)).2
  have basis : rowBasis ρ (Y.submatrix id (Fintype.equivFin ι)) =
      (echelon (card ρ) (ofGenerator Y)).submatrix (Fintype.equivFin ρ) (Fintype.equivFin ι) := by
    simp [rowBasis, echelon_ofGenerator rank]
  obtain ⟨S, forth⟩ := ofGenerator_le_iff_exists_mul.1 same.le
  obtain ⟨C, back⟩ := ofGenerator_le_iff_exists_mul.1 same.ge
  rw [basis]
  exact le_antisymm (ofGenerator_le_iff_exists_mul.2 ⟨S.submatrix (Fintype.equivFin ρ) id, by rw [forth]; rfl⟩)
    (ofGenerator_le_iff_exists_mul.2 ⟨C.submatrix id (Fintype.equivFin ρ), by rw [submatrix_mul_equiv, ← back]⟩)

variable [DecidableEq ρ]

/-- A row operation that turns the columns `P` into the first unit vectors. -/
def reducer (P : Matrix (E ⊕ ρ) E F) : Matrix (E ⊕ ρ) (E ⊕ ρ) F := fromRows (generalizedInverse P) (rowBasis ρ (leftKernel P))

theorem rowReduces_reducer {P : Matrix (E ⊕ ρ) E F} (full : P.rank = card E) : RowReduces (reducer P) P := by
  have rank : (leftKernel P).rank = card ρ := by
    have upper := rank_add_rank_le_card_of_mul_eq_zero (leftKernel_mul P)
    have lower := rank_add_le (leftKernel P) (P * generalizedInverse P)
    have := rank_mul_le_left P (generalizedInverse P)
    rw [show leftKernel P + P * generalizedInverse P = 1 from sub_add_cancel .., rank_one] at lower
    rw [Fintype.card_sum] at upper lower
    omega
  obtain ⟨S, forth⟩ := ofGenerator_le_iff_exists_mul.1 (ofGenerator_rowBasis rank).le
  obtain ⟨C, back⟩ := ofGenerator_le_iff_exists_mul.1 (ofGenerator_rowBasis rank).ge
  refine ⟨.of_mul_eq_one_right (fromCols P C) ?_, ?_⟩
  · rw [reducer, fromCols_mul_fromRows, ← back, leftKernel, add_sub_cancel]
  · obtain ⟨_, left⟩ := rank_eq_card_width_iff_exists_left_inverse.1 full
    rw [reducer, fromRows_mul, generalizedInverse_mul_eq_one left, forth, Matrix.mul_assoc, leftKernel_mul, Matrix.mul_zero]

namespace Machine
variable [Bits F] {M : Machine F}

omit [Field F] [DecidableEq ρ] in
theorem Fits.of_le (fits : M.Fits ρ) (le : card ι ≤ card ρ) : M.Fits ι := ⟨le.trans fits.card_le⟩

variable [Fintype F] [Bits α] [fits : M.Fits (E ⊕ ρ)] {s t u : ℝ} {P : α → Matrix (E ⊕ ρ) E F} {Z : α → Matrix (E ⊕ ρ) ι F}

protected theorem Computes.reducer (hP : M.Computes P t) : M.Computes (fun x => reducer (P x)) (t + 2) := by
  have : M.Fits E := fits.of_le (by simp)
  have : M.Fits (Fin (card ρ)) := fits.of_le (by simp)
  have : M.Fits (Fin (card (E ⊕ ρ))) := fits.of_le (Fintype.card_fin _).le
  have top : M.Computes (fun P : Matrix (E ⊕ ρ) E F => generalizedInverse P) 1 := Poly.id.generalizedInverse.computes
  have bottom : M.Computes (fun P : Matrix (E ⊕ ρ) E F => rowBasis ρ (leftKernel P)) 1 :=
    (((Poly.id.leftKernel.submatrix (fun i => i) (Fintype.equivFin (E ⊕ ρ)).symm).echelonForm (k := card ρ)).submatrix
      (Fintype.equivFin ρ) (Fintype.equivFin (E ⊕ ρ))).computes
  exact ((top.fromRows bottom).comp hP).mono (by linarith)

/-- An estimate that is used only when the columns `P` are independent. -/
theorem Estimates.if_independent {y : α → ℝ} (hy : M.Estimates y s) (hP : M.Computes P t) :
    M.Estimates (fun x => if (P x).rank = card E then y x else 0) (s + t + 2) := by
  have : M.Fits E := fits.of_le (by simp)
  have test : M.Computes (fun P : Matrix (E ⊕ ρ) E F => decide (P.rank = card E)) 1 := Poly.id.independent_columns.poly.computes
  exact (((Estimates.indicator (test.comp hP)).mul hy).mono (by linarith)).congr fun x => by simp

variable [M.Fits ι]

protected theorem Estimates.reduced {Θ : Matrix E ι F → Matrix ρ ι F → ℝ}
    (hΘ : M.Estimates (fun x : Matrix E ι F × Matrix ρ ι F => Θ x.1 x.2) s) (invariant : BlockInvariant Θ)
    (hP : M.Computes P t) (hZ : M.Computes Z u) : M.Estimates (fun x => reduced Θ (P x) (Z x)) (s + t + u + 10) := by
  have input : M.Computes (fun x : Matrix (E ⊕ ρ) E F × Matrix (E ⊕ ρ) ι F => x) 0 := .id
  have blocks : M.Computes (fun W : Matrix (E ⊕ ρ) ι F => (W.toRows₁, W.toRows₂)) (0 + 0) :=
    Computes.id.toRows₁.pair Computes.id.toRows₂
  have value := (((hΘ.comp blocks).comp (input.fst.reducer.mul input.snd)).if_independent input.fst).comp (hP.pair hZ)
  refine (value.mono (by linarith)).congr fun x => ?_
  split
  · next full => exact reduced_eq invariant (rowReduces_reducer full) _
  · next dependent => exact reduced_of_rank_ne Θ dependent _

protected theorem Estimates.shortened {y : Matrix ρ ι F → ℝ} (hy : M.Estimates y s) (invariant : RowInvariant y)
    (hP : M.Computes P t) (hZ : M.Computes Z u) : M.Estimates (fun x => shortened y (P x) (Z x)) (s + t + u + 10) :=
  Estimates.reduced (Θ := fun _ A => y A) ((hy.comp Computes.id.snd).mono (add_zero s).le) invariant.blockInvariant hP hZ

end Machine

end SearchToDecision
