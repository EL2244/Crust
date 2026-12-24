import GowersFour.Background.Dimension
/-!
# The rank of a matrix modulo some columns and some rows (Section 7.1)

A matrix can be erased from the left or from the right. What is said here about columns is a fact about subspaces,
and the same fact about rows follows by transposing.
-/

noncomputable section

open Matrix

namespace GowersFour

variable {F ι κ ν : Type} [Field F] [Fintype κ] [Fintype ν]

/-- The column space. The row space of `M` is `cols Mᵀ`. -/
def cols (M : Matrix ι κ F) : Submodule F (ι → F) := LinearMap.range M.mulVecLin

theorem dim_cols (M : Matrix ι κ F) : dim (cols M) = M.rank := rfl

theorem mulVec_mem_cols (M : Matrix ι κ F) (v : κ → F) : M *ᵥ v ∈ cols M := ⟨v, rfl⟩

theorem cols_le_iff {M : Matrix ι κ F} {A : Submodule F (ι → F)} : cols M ≤ A ↔ ∀ v, M *ᵥ v ∈ A :=
  ⟨fun h v => h ⟨v, rfl⟩, fun h _ ⟨v, e⟩ => e ▸ h v⟩

@[simp] theorem cols_neg (M : Matrix ι κ F) : cols (-M) = cols M :=
  eq_of_forall_ge_iff fun A => by simp [cols_le_iff, neg_mulVec]

theorem cols_mul_le (M : Matrix ι κ F) (N : Matrix κ ν F) : cols (M * N) ≤ cols M := range_mulVecLin_mul_le M N

variable [Fintype ι]

theorem rank_le_dim {M : Matrix ι κ F} {A : Submodule F (ι → F)} (h : cols M ≤ A) : M.rank ≤ dim A :=
  dim_cols M ▸ dim_mono _ _ h

/-! ## Erasing a subspace -/

theorem exists_eraser (A : Submodule F (ι → F)) :
    ∃ P : Matrix ι ι F, (∀ v ∈ A, P *ᵥ v = 0) ∧ ∀ v, v - P *ᵥ v ∈ A := by
  classical
  obtain ⟨π, mem, fix⟩ := exists_projection A
  refine ⟨LinearMap.toMatrix' (LinearMap.id - π), fun v hv => ?_, fun v => ?_⟩ <;> rw [LinearMap.toMatrix'_mulVec]
  · simp [fix v hv]
  · simpa using mem v

/-- A projection whose kernel is `A`. -/
def eraser (A : Submodule F (ι → F)) : Matrix ι ι F := (exists_eraser A).choose

theorem sub_eraser_mem (A : Submodule F (ι → F)) (v : ι → F) : v - eraser A *ᵥ v ∈ A :=
  (exists_eraser A).choose_spec.2 v

theorem eraser_mulVec_eq_zero {A : Submodule F (ι → F)} {v : ι → F} : eraser A *ᵥ v = 0 ↔ v ∈ A :=
  ⟨fun h => by simpa [h] using sub_eraser_mem A v, (exists_eraser A).choose_spec.1 v⟩

theorem eraser_mul_eq_zero {A : Submodule F (ι → F)} {M : Matrix ι κ F} (h : cols M ≤ A) : eraser A * M = 0 :=
  ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, zero_mulVec, eraser_mulVec_eq_zero]; exact cols_le_iff.1 h v

theorem rank_eraser_mul (A : Submodule F (ι → F)) (M : Matrix ι κ F) : (eraser A * M).rank = condDim (cols M) A := by
  have ker : LinearMap.ker (eraser A).mulVecLin = A := Submodule.ext fun _ => eraser_mulVec_eq_zero
  rw [← dim_cols, cols, mulVecLin_mul, LinearMap.range_comp, dim_map, ker, cols]

theorem rank_sub_eraser_mul_le (A : Submodule F (ι → F)) (M : Matrix ι κ F) : (M - eraser A * M).rank ≤ dim A :=
  rank_le_dim (cols_le_iff.2 fun v => by rw [sub_mulVec, ← mulVec_mulVec]; exact sub_eraser_mem A _)

/-! ## Erasing on both sides -/

variable (M : Matrix ι κ F) (A : Submodule F (ι → F)) (B : Submodule F (κ → F))

/-- `rank (M | A, B)`, the rank of `M` with its columns taken modulo `A` and its rows modulo `B` (Definition 7.2). -/
def rankMod : ℝ := (eraser A * M * (eraser B)ᵀ).rank

theorem rank_sub_erased_le : (M - eraser A * M * (eraser B)ᵀ).rank ≤ dim A + dim B := by
  have rows := rank_sub_eraser_mul_le B (eraser A * M)ᵀ
  rw [← rank_transpose, transpose_sub, transpose_mul (eraser B), transpose_transpose] at rows
  refine le_trans ?_ (add_le_add (rank_sub_eraser_mul_le A M) rows)
  exact_mod_cast rank_sub_le_rank_sub_add _ _ _

theorem rankMod_eq_condDim : rankMod M A B = condDim (cols (M * (eraser B)ᵀ)) A := by
  rw [rankMod, Matrix.mul_assoc, rank_eraser_mul]

theorem rankMod_transpose : rankMod Mᵀ B A = rankMod M A B := by
  rw [rankMod, ← rank_transpose]
  simp only [rankMod, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem rankMod_nonneg : 0 ≤ rankMod M A B := Nat.cast_nonneg _

@[simp] theorem rankMod_zero : rankMod 0 A B = 0 := by simp [rankMod]

@[simp] theorem rankMod_neg : rankMod (-M) A B = rankMod M A B := by simp [rankMod]

/-- A matrix in the horizontal stripe and a matrix in the vertical stripe make no difference. -/
theorem rankMod_add_stripes {P Q : Matrix ι κ F} (hP : cols P ≤ A) (hQ : cols Qᵀ ≤ B) :
    rankMod (M + P + Q) A B = rankMod M A B := by
  have right : Q * (eraser B)ᵀ = 0 := by simpa using congrArg transpose (eraser_mul_eq_zero hQ)
  simp only [rankMod, Matrix.mul_add, Matrix.add_mul, eraser_mul_eq_zero hP, Matrix.mul_assoc _ Q, right,
    Matrix.mul_zero, add_zero]

/-- Inequality (7.2). -/
theorem rankMod_le (A' : Submodule F (ι → F)) (B' : Submodule F (κ → F)) :
    rankMod M A B ≤ rankMod M A' B' + condDim A' A + condDim B' B := by
  have left := condDim_triangle (cols (M * (eraser B)ᵀ)) A' A
  have right := condDim_triangle (cols (Mᵀ * (eraser A')ᵀ)) B' B
  simp only [← rankMod_eq_condDim, rankMod_transpose] at left right
  linarith

/-- Inequality (7.3). -/
theorem rankMod_le_of_two_cols (A₁ A₂ : Submodule F (ι → F)) :
    rankMod M A B ≤ rankMod M (A₁ ⊔ A) B + rankMod M (A₂ ⊔ A) B + overlap A₁ A₂ A := by
  simp only [rankMod_eq_condDim]
  exact condDim_le_of_two _ _ _ _

theorem rankMod_le_of_two_rows (B₁ B₂ : Submodule F (κ → F)) :
    rankMod M A B ≤ rankMod M A (B₁ ⊔ B) + rankMod M A (B₂ ⊔ B) + overlap B₁ B₂ B := by
  simpa only [rankMod_transpose] using rankMod_le_of_two_cols Mᵀ B A B₁ B₂

end GowersFour
