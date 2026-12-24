import DeterminantPCP.Statements
import DeterminantPCP.Directions.Degree
import Shared.LinearAlgebra.Rank

/-!
# Determinants in place of products

A determinant has degree at most one along a direction of rank one, however large the matrix is. This is the idea on which the
whole proof turns (Section 2.2 and Lemma 6.4(c)).
-/

noncomputable section

namespace DeterminantPCP

open Matrix

variable {F n : Type} [Field F] [Fintype n] [DecidableEq n]

/-- Row operations clear `t` from all rows of `M + t u vᵀ` but one, and the determinant is linear in that row. -/
theorem degreeAlong_det (u v : n → F) : DegreeAlong F (fun M : Matrix n n F => M.det) 1 (vecMulVec u v) := by
  refine .of_affine fun M => ?_
  by_cases hu : ∀ k, u k = 0
  · have zero : vecMulVec u v = 0 := by ext i j; simp [vecMulVec_apply, hu]
    exact ⟨0, by simp [zero]⟩
  obtain ⟨k, hk⟩ := not_forall.1 hu
  let c (i : n) : F := if i = k then 0 else u i / u k
  let N : Matrix n n F := of fun i j => M i j - c i * M k j
  have cleared (t : F) : (M + t • vecMulVec u v).det = (N.updateRow k (M k + t • u k • v)).det := by
    refine det_eq_of_forall_row_eq_smul_add_const c k (by simp [c]) fun i j => ?_
    by_cases hi : i = k
    · simp [c, hi, vecMulVec_apply]
    · simp [N, c, hi, vecMulVec_apply]
      field_simp
      ring
  have at_zero : M.det = (N.updateRow k (M k)).det := by simpa using cleared 0
  exact ⟨(N.updateRow k (u k • v)).det, fun t => by
    rw [cleared, at_zero, det_updateRow_add, det_updateRow_smul, smul_eq_mul]⟩

theorem minorsHaveDegreeOne : MinorsHaveDegreeOne := fun _ _ _ _ rows columns h rankOne M => by
  obtain ⟨u, v, rfl⟩ := Matrix.rank_le_one_iff.1 rankOne
  exact degreeAlong_det (u ∘ rows) (v ∘ columns) (M.submatrix rows columns)

/-- The determinant that takes its rows in `I` from `M`, and its other rows from a constant matrix `C`. When the rows of `C` are
unit vectors, this is a minor of `M` up to sign. Padding a minor to full size like this spares us from renumbering rows. -/
def minor (I : Finset n) (C M : Matrix n n F) : F := det (of fun i j => if i ∈ I then M i j else C i j)

/-- The principal minor `D_I`, with rows and columns in `I`. -/
def principalMinor (I : Finset n) (M : Matrix n n F) : F := minor I 1 M

theorem principalMinor_eq_det (I : Finset n) (M : Matrix n n F) :
    principalMinor I M = (M.submatrix (fun i : I => i.val) fun i : I => i.val).det := by
  refine Eq.trans (congrArg det ?_) (det_piecewise_one_eq_submatrix_det M I)
  ext i j
  by_cases hi : i ∈ I <;> simp [hi]

theorem degreeAlong_minor (I : Finset n) (C : Matrix n n F) {h : Matrix n n F} (rankOne : h.rank ≤ 1) :
    DegreeAlong F (minor I C) 1 h := fun M => by
  obtain ⟨u, v, rfl⟩ := Matrix.rank_le_one_iff.1 rankOne
  obtain ⟨y, hy⟩ := degreeAlong_det (fun i => if i ∈ I then u i else 0) v (of fun i j => if i ∈ I then M i j else C i j)
  refine ⟨y, fun t => Eq.trans (congrArg det ?_) (hy t)⟩
  ext i j
  by_cases hi : i ∈ I <;> simp [hi, vecMulVec_apply]

/-- Along a direction of rank `r`, a minor has degree at most `r`. -/
theorem degreeAlong_minor_sum {ι : Type} (I : Finset n) (C : Matrix n n F) (s : Finset ι) (u v : ι → n → F) :
    DegreeAlong F (minor I C) s.card (∑ b ∈ s, vecMulVec (u b) (v b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact show DegreeAlong F (minor I C) 0 0 from fun M => ⟨fun _ => minor I C M, by simp⟩
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.card_insert_of_notMem hb, add_comm (vecMulVec _ _)]
    exact ih.add_direction (degreeAlong_minor I C (rank_vecMulVec_le _ _))

/-- On diagonal matrices, a principal minor is a monomial. -/
theorem principalMinor_diagonal (I : Finset n) (x : n → F) : principalMinor I (diagonal x) = ∏ i ∈ I, x i := by
  have : principalMinor I (diagonal x) = det (diagonal fun i => if i ∈ I then x i else 1) := by
    refine congrArg det ?_
    ext i j
    by_cases hi : i ∈ I <;> simp [hi, diagonal_apply, Matrix.one_apply]
  simp [this]

@[simp] theorem principalMinor_empty (M : Matrix n n F) : principalMinor ∅ M = 1 :=
  (congrArg det (by ext; simp)).trans det_one

/-- Laplace expansion along row `i`. The cofactors off the diagonal are again minors. -/
theorem principalMinor_expand {I : Finset n} {i : n} (hi : i ∈ I) (M : Matrix n n F) :
    principalMinor I M = M i i * principalMinor (I.erase i) M +
      ∑ j ∈ Finset.univ.erase i, M i j * minor (I.erase i) (updateRow 1 i ((1 : Matrix n n F) j)) M := by
  let N : Matrix n n F := of fun i j => if i ∈ I then M i j else (1 : Matrix n n F) i j
  have cofactor (j : n) : N i j * N.adjugate j i = M i j * minor (I.erase i) (updateRow 1 i ((1 : Matrix n n F) j)) M := by
    refine congrArg₂ _ (ite_eq_left hi) ((adjugate_apply N j i).trans (congrArg det ?_))
    ext k j'
    by_cases hk : k = i <;> simp [N, hk, one_eq_pi_single]
  refine (N.det_eq_sum_mul_adjugate_row i).trans ?_
  simp only [cofactor]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), updateRow_eq_self]
  rfl

/-! ## Block-diagonal matrices -/

variable {β : Type} [Fintype β] [DecidableEq β]

/-- The set of indices that meets the block `b` in `I b`. -/
def blocks (I : β → Finset n) : Finset (n × β) := {p | p.1 ∈ I p.2}

theorem blocks_bijective : Function.Bijective (blocks : (β → Finset n) → Finset (n × β)) :=
  Function.bijective_iff_has_inverse.2
    ⟨fun S b => {i | (i, b) ∈ S}, fun I => by ext; simp [blocks], fun S => by ext; simp [blocks]⟩

/-- A product of principal minors, one from each block, is a single principal minor. -/
theorem principalMinor_blockDiagonal (I : β → Finset n) (M : β → Matrix n n F) :
    principalMinor (blocks I) (blockDiagonal M) = ∏ b, principalMinor (I b) (M b) := by
  refine Eq.trans (congrArg det ?_) (det_blockDiagonal _)
  ext ⟨i, b⟩ ⟨j, b'⟩
  by_cases hb : b = b' <;> simp [blocks, blockDiagonal_apply, Matrix.one_apply, hb]

/-- If each block moves in a direction of rank one, the degree of a minor is at most the number of blocks. -/
theorem degreeAlong_minor_blockDiagonal (I : Finset (n × β)) (C : Matrix (n × β) (n × β) F) {h : β → Matrix n n F}
    (rankOne : ∀ b, (h b).rank ≤ 1) : DegreeAlong F (minor I C) (Fintype.card β) (blockDiagonal h) := by
  choose u v huv using fun b => Matrix.rank_le_one_iff.1 (rankOne b)
  have : blockDiagonal h = ∑ b, vecMulVec (fun p : n × β => if p.2 = b then u b p.1 else 0)
      fun p : n × β => if p.2 = b then v b p.1 else 0 := by
    ext ⟨i, b⟩ ⟨j, b'⟩
    by_cases hb : b = b' <;> simp [blockDiagonal_apply, Matrix.sum_apply, vecMulVec_apply, huv, hb]
  rw [this]
  exact degreeAlong_minor_sum I C Finset.univ _ _

end DeterminantPCP
