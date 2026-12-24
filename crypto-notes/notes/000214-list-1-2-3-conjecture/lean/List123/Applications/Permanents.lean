import List123.Criterion
import List123.Splitting
import Shared.LinearAlgebra.Determinant

/-! # The permanent conjectures of Kahn and of Yu (Section 6.1) -/

open Finset MvPolynomial

namespace List123

variable {K ι σ τ : Type*} [Field K] [Fintype σ] [Fintype τ]

/-- **Theorem 6.1.** With one spare value for each variable, the criterion gives a squarefree monomial. Its coefficient is a
permanent. -/
theorem hasFullPermanentRank_of_count [CharZero K] [Fintype ι] [DecidableEq ι] (A : Matrix ι σ K)
    (h : ∀ J : Finset ι, J.Nonempty → 2 * #J - 1 ≤ #(occurring A J)) : HasFullPermanentRank A := by
  have hmon : HasMonomialDividing (∏ j, rowForm A j) fun _ => 1 := by
    simpa using hasMonomialDividing_of_count A (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) (by simpa [two_mul] using h)
  obtain ⟨cols, hper, -⟩ := hmon.exists_permanent_ne_zero fun _ => le_rfl
  exact ⟨cols, hper⟩

theorem nonzero_permanent : NonzeroPermanent := fun _ _ _ _ _ => hasFullPermanentRank_of_count

/-- An invertible matrix has a nonzero generalized diagonal. -/
theorem hasNonzeroDiagonal_of_det_ne_zero [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K} (h : A.det ≠ 0) :
    HasNonzeroDiagonal A :=
  Matrix.exists_perm_ne_zero_of_det_ne_zero (A := A.transpose) (by rwa [Matrix.det_transpose])

theorem occurring_fromCols (A : Matrix ι σ K) (B : Matrix ι τ K) (J : Finset ι) :
    occurring (A.fromCols B) J = (occurring A J).disjSum (occurring B J) := by
  ext (i | i) <;> simp [Matrix.fromCols]

/-- Two nonzero generalized diagonals are all that Theorem 6.1 needs for the matrix `(A | B)`: any `k` rows have nonzero entries in
`k` columns of `A`, and in `k` more of `B`. -/
theorem HasNonzeroDiagonal.hasFullPermanentRank_fromCols [CharZero K] [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι K}
    (hA : HasNonzeroDiagonal A) (hB : HasNonzeroDiagonal B) : HasFullPermanentRank (A.fromCols B) := by
  refine hasFullPermanentRank_of_count _ fun J _ => ?_
  have := hA.card_le_card_occurring J
  have := hB.card_le_card_occurring J
  rw [occurring_fromCols, card_disjSum]
  omega

theorem kahn_yu : KahnYu := fun _ _ _ _ _ _ hA hB =>
  (hasNonzeroDiagonal_of_det_ne_zero hA).hasFullPermanentRank_fromCols (hasNonzeroDiagonal_of_det_ne_zero hB)

/-- Any `k` rows have nonzero entries in `k` columns of `A`, and in `k - 1` more of `B`. -/
theorem saxton_yu : SaxtonYu := by
  rintro K _ _ n A B hA ⟨row, hB⟩
  refine hasFullPermanentRank_of_count _ fun J _ => ?_
  have := hA.card_le_card_occurring J
  have cover : J ⊆ (occurring B J).map row ∪ (univ.map row)ᶜ := fun j hj => by
    rw [mem_union, mem_compl, or_iff_not_imp_right, not_not, mem_map]
    rintro ⟨i, -, rfl⟩
    exact mem_map_of_mem _ (mem_occurring.2 ⟨_, hj, hB i⟩)
  have := (card_le_card cover).trans (card_union_le _ _)
  simp only [card_map, card_compl, card_univ, Fintype.card_fin] at this
  rw [occurring_fromCols, card_disjSum]
  omega

/-- A squarefree monomial in a copy of the forms `S`, on variables of their own, is a nonzero permanent on the rows `S`. -/
theorem exists_permanent_ne_zero_of_rename {A : Matrix ι σ K} {S : Finset ι} {f : σ → τ} (hf : f.Injective)
    (h : HasMonomialDividing (∏ j ∈ S, rename f (rowForm A j)) fun _ => 1) :
    ∃ (J : Fin #S ↪ ι) (I : Fin #S ↪ σ), (A.submatrix J I).permanent ≠ 0 := by
  obtain ⟨J, hJ⟩ : ∃ J : Fin #S ↪ ι, univ.map J = S := Function.Embedding.exists_of_card_eq_finset (Fintype.card_fin _)
  obtain ⟨d, hd, hc⟩ := h
  rw [← map_prod] at hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero f _ d hd
  have hmon : HasMonomialDividing (∏ r, rowForm (A.submatrix J id) r) fun _ => 1 :=
    ⟨u, by rwa [← hJ, prod_map] at hu, fun i => by simpa [Finsupp.mapDomain_apply_of_injective hf] using hc (f i)⟩
  obtain ⟨I, hI, -⟩ := hmon.exists_permanent_ne_zero fun _ => le_rfl
  exact ⟨J, I, hI⟩

/-- Expand a nonzero permanent of `(A | A)` along the columns of the first copy. One of the two factors has at least half of the
rows. -/
theorem exists_half_permanent [Fintype ι] [DecidableEq ι] {A : Matrix ι σ K} (h : HasFullPermanentRank (A.fromCols A)) :
    ∃ (k : ℕ) (J : Fin k ↪ ι) (I : Fin k ↪ σ), Fintype.card ι ≤ 2 * k ∧ (A.submatrix J I).permanent ≠ 0 := by
  classical
  obtain ⟨cols, hper⟩ := h
  have split (j) : rowForm (A.fromCols A) j = rename Sum.inl (rowForm A j) + rename Sum.inr (rowForm A j) := by
    simp [rowForm_eq_sum, Matrix.fromCols]
  rw [← coeff_prod_rowForm_eq_permanent] at hper
  simp only [split, prod_add, coeff_sum] at hper
  obtain ⟨S, -, hS⟩ := exists_ne_zero_of_sum_ne_zero hper
  have hmon : HasMonomialDividing _ fun _ => 1 := ⟨_, hS, fun i => (picked_apply cols i).trans_le <|
    card_le_one.2 fun j hj j' hj' => cols.injective ((mem_filter.1 hj).2.trans (mem_filter.1 hj').2.symm)⟩
  have total : #(univ \ S) + #S = Fintype.card ι := card_sdiff_add_card_eq_card (subset_univ S)
  obtain hle | hle := le_total #(univ \ S) #S
  · obtain ⟨J, I, h⟩ := exists_permanent_ne_zero_of_rename Sum.inl_injective (hmon.of_dvd (dvd_mul_right _ _))
    exact ⟨_, J, I, by omega, h⟩
  · obtain ⟨J, I, h⟩ := exists_permanent_ne_zero_of_rename Sum.inr_injective (hmon.of_dvd (dvd_mul_left _ _))
    exact ⟨_, J, I, by omega, h⟩

theorem tarsi_shader : TarsiShader := fun _ _ _ _ _ hA =>
  have h := hA.hasFullPermanentRank_fromCols hA
  ⟨h, by simpa using exists_half_permanent h⟩

end List123
