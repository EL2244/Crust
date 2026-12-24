import Shared.LinearAlgebra.Subspaces

/-! # The rank of a matrix over a field

The meanings of full rank; the rank of sums and products; rank as the least inner dimension of a factorization, and as
the size of the largest nonzero minor. -/

open Module Submodule

namespace Matrix

variable {K ι l m m' n n' o : Type*} [Field K] [Fintype n]

/-! ## Rows, columns and the kernel -/

/-- **Rank and nullity.** -/
theorem rank_add_finrank_ker (A : Matrix m n K) : A.rank + finrank K (LinearMap.ker A.mulVecLin) = Fintype.card n :=
  A.mulVecLin.finrank_range_add_finrank_ker.trans (finrank_fintype_fun_eq_card K)

theorem finrank_ker_mulVecLin (A : Matrix m n K) : finrank K (LinearMap.ker A.mulVecLin) = Fintype.card n - A.rank := by
  have := A.rank_add_finrank_ker
  omega

theorem rank_le_finrank_of_col_mem {A : Matrix m n K} {S : Submodule K (m → K)} [FiniteDimensional K S]
    (h : ∀ j, A.col j ∈ S) : A.rank ≤ finrank K S :=
  A.rank_eq_finrank_span_cols.trans_le (finrank_mono (span_le.2 (Set.range_subset_iff.2 h)))

theorem rank_le_finrank_of_row_mem [Finite m] {A : Matrix m n K} {S : Submodule K (n → K)} (h : ∀ i, A i ∈ S) :
    A.rank ≤ finrank K S :=
  A.rank_eq_finrank_span_row.trans_le (finrank_mono (span_le.2 (Set.range_subset_iff.2 h)))

/-- A larger kernel means a smaller rank. -/
theorem rank_le_rank_of_ker {A : Matrix m n K} {B : Matrix l n K} (h : ∀ v, B *ᵥ v = 0 → A *ᵥ v = 0) :
    A.rank ≤ B.rank := by
  have := finrank_mono (show LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin from h)
  have := A.rank_add_finrank_ker
  have := B.rank_add_finrank_ker
  omega

theorem rank_eq_rank_of_ker {A : Matrix m n K} {B : Matrix l n K} (h : ∀ v, A *ᵥ v = 0 ↔ B *ᵥ v = 0) :
    A.rank = B.rank :=
  le_antisymm (rank_le_rank_of_ker fun v => (h v).2) (rank_le_rank_of_ker fun v => (h v).1)

@[simp] theorem rank_eq_zero_iff {A : Matrix m n K} : A.rank = 0 ↔ A = 0 := by
  rw [rank, finrank_eq_zero, LinearMap.range_eq_bot, LinearMap.ext_iff, ext_iff_mulVec]
  simp only [mulVecLin_apply, LinearMap.zero_apply, zero_mulVec]

theorem rank_pos_iff {A : Matrix m n K} : 0 < A.rank ↔ A ≠ 0 := Nat.pos_iff_ne_zero.trans rank_eq_zero_iff.not

/-! ## Full rank -/

theorem rank_eq_card_width_iff_injective {A : Matrix m n K} : A.rank = Fintype.card n ↔ Function.Injective A.mulVec := by
  have := A.rank_add_finrank_ker
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, ← finrank_eq_zero]
  omega

theorem rank_eq_card_width_iff {A : Matrix m n K} : A.rank = Fintype.card n ↔ ∀ v, A *ᵥ v = 0 → v = 0 :=
  rank_eq_card_width_iff_injective.trans (LinearMap.ker_eq_bot.symm.trans (LinearMap.ker_eq_bot' (f := A.mulVecLin)))

theorem rank_lt_card_width_iff {A : Matrix m n K} : A.rank < Fintype.card n ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = 0 := by
  rw [A.rank_le_card_width.lt_iff_ne, Ne, rank_eq_card_width_iff]
  simp only [not_forall, exists_prop, and_comm]

theorem rank_eq_card_height_iff [Fintype m] {A : Matrix m n K} : A.rank = Fintype.card m ↔ ∀ v, v ᵥ* A = 0 → v = 0 := by
  simp only [← A.rank_transpose, rank_eq_card_width_iff, mulVec_transpose]

theorem rank_lt_card_height_iff [Fintype m] {A : Matrix m n K} : A.rank < Fintype.card m ↔ ∃ v, v ≠ 0 ∧ v ᵥ* A = 0 := by
  simp only [← A.rank_transpose, rank_lt_card_width_iff, mulVec_transpose]

theorem rank_eq_card_height_iff_surjective [Fintype m] {A : Matrix m n K} :
    A.rank = Fintype.card m ↔ Function.Surjective A.mulVec := by
  rw [← coe_mulVecLin, ← LinearMap.range_eq_top, rank, ← finrank_fintype_fun_eq_card K]
  exact ⟨eq_top_of_finrank_eq, fun h => by rw [h, finrank_top]⟩

theorem rank_eq_card_width_iff_linearIndependent {A : Matrix m n K} :
    A.rank = Fintype.card n ↔ LinearIndependent K A.col := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, rank_eq_finrank_span_cols, eq_comm]

theorem rank_eq_card_height_iff_linearIndependent [Fintype m] {A : Matrix m n K} :
    A.rank = Fintype.card m ↔ LinearIndependent K A.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, rank_eq_finrank_span_row, eq_comm]

/-! ## Products -/

/-- Multiplication by `A` loses the part of the column space of `B` that `A` kills. -/
theorem rank_mul_add_finrank_inf [Fintype o] (A : Matrix m n K) (B : Matrix n o K) :
    (A * B).rank + finrank K (LinearMap.range B.mulVecLin ⊓ LinearMap.ker A.mulVecLin : Submodule K _) = B.rank := by
  rw [rank, mulVecLin_mul, LinearMap.range_comp]
  exact finrank_map_add_finrank_inf_ker _ _

theorem range_mulVecLin_mul_le [Fintype o] (A : Matrix m n K) (B : Matrix n o K) :
    LinearMap.range (A * B).mulVecLin ≤ LinearMap.range A.mulVecLin :=
  mulVecLin_mul A B ▸ LinearMap.range_comp_le_range _ _

theorem rank_mul_mul_le [Fintype m] [Fintype o] (P : Matrix l m K) (A : Matrix m n K) (Q : Matrix n o K) :
    (P * A * Q).rank ≤ A.rank := (rank_mul_le_left _ Q).trans (rank_mul_le_right P A)

/-- **Frobenius's rank inequality.** -/
theorem rank_mul_add_rank_mul_le [Fintype m] [Fintype o] (A : Matrix l m K) (B : Matrix m n K) (C : Matrix n o K) :
    (A * B).rank + (B * C).rank ≤ (A * B * C).rank + B.rank := by
  have := rank_mul_add_finrank_inf A B
  have := rank_mul_add_finrank_inf A (B * C)
  have := finrank_mono (inf_le_inf_right (LinearMap.ker A.mulVecLin) (range_mulVecLin_mul_le B C))
  rw [Matrix.mul_assoc]
  omega

/-- **Sylvester's rank inequality.** -/
theorem rank_add_rank_le_rank_mul_add_card [Fintype o] (A : Matrix m n K) (B : Matrix n o K) :
    A.rank + B.rank ≤ (A * B).rank + Fintype.card n := by
  classical
  simpa only [Matrix.mul_one, Matrix.one_mul, rank_one] using rank_mul_add_rank_mul_le A 1 B

theorem rank_mul_eq_left_of_rank_eq [Fintype o] (A : Matrix m n K) {B : Matrix n o K} (h : B.rank = Fintype.card n) :
    (A * B).rank = A.rank :=
  le_antisymm (rank_mul_le_left A B) (by have := rank_add_rank_le_rank_mul_add_card A B; omega)

theorem rank_mul_eq_right_of_rank_eq [Fintype o] {A : Matrix m n K} (h : A.rank = Fintype.card n) (B : Matrix n o K) :
    (A * B).rank = B.rank :=
  le_antisymm (rank_mul_le_right A B) (by have := rank_add_rank_le_rank_mul_add_card A B; omega)

/-- The columns of `B` lie in the column space of `A` exactly when `B = A X` for some `X`. -/
theorem range_mulVecLin_le_iff [Fintype o] {A : Matrix m n K} {B : Matrix m o K} :
    LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin ↔ ∃ X : Matrix n o K, B = A * X := by
  refine ⟨fun h => ?_, fun ⟨X, h⟩ => h ▸ range_mulVecLin_mul_le A X⟩
  have : ∀ j, ∃ x, A *ᵥ x = B.col j := fun j => h (B.range_mulVecLin ▸ subset_span ⟨j, rfl⟩)
  choose x hx using this
  exact ⟨of fun k j => x j k, ext fun i j => (congrFun (hx j) i).symm⟩

/-- `B` kills the kernel of `A` exactly when `B = X A` for some `X`. -/
theorem ker_mulVecLin_le_iff [Fintype l] [Fintype m] {A : Matrix m n K} {B : Matrix l n K} :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔ ∃ X : Matrix l m K, B = X * A := by
  rw [← A.transpose_transpose, ← B.transpose_transpose, ← perp_range_mulVecLin, ← perp_range_mulVecLin,
    perp_le_perp_iff, range_mulVecLin_le_iff]
  exact ⟨fun ⟨X, h⟩ => ⟨Xᵀ, by rw [h, transpose_mul]⟩, fun ⟨X, h⟩ => ⟨Xᵀ, (congrArg transpose h).trans (transpose_mul _ _)⟩⟩

theorem rank_eq_card_height_iff_exists_right_inverse [Fintype m] [DecidableEq m] {A : Matrix m n K} :
    A.rank = Fintype.card m ↔ ∃ B : Matrix n m K, A * B = 1 := by
  refine ⟨fun h => ?_, fun ⟨B, h⟩ => A.rank_le_card_height.antisymm ?_⟩
  · exact (range_mulVecLin_le_iff.1 fun v _ => rank_eq_card_height_iff_surjective.1 h v).imp fun _ => Eq.symm
  · simpa only [h, rank_one] using rank_mul_le_left A B

theorem rank_eq_card_width_iff_exists_left_inverse [Fintype m] [DecidableEq n] {A : Matrix m n K} :
    A.rank = Fintype.card n ↔ ∃ B : Matrix n m K, B * A = 1 := by
  rw [← rank_transpose, rank_eq_card_height_iff_exists_right_inverse]
  constructor <;> exact fun ⟨B, h⟩ => ⟨Bᵀ, by simpa using congrArg transpose h⟩

/-- A square matrix is invertible exactly when it has full rank. -/
theorem rank_eq_card_iff_isUnit [DecidableEq n] {A : Matrix n n K} : A.rank = Fintype.card n ↔ IsUnit A :=
  rank_eq_card_height_iff_exists_right_inverse.trans
    ⟨fun ⟨_, h⟩ => (isUnit_iff_isUnit_det A).2 (isUnit_det_of_right_inverse h), IsUnit.exists_right_inv⟩

theorem rank_eq_card_iff_det_ne_zero [DecidableEq n] {A : Matrix n n K} : A.rank = Fintype.card n ↔ A.det ≠ 0 := by
  rw [rank_eq_card_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

@[simp] theorem rank_mul_unit [DecidableEq n] (A : Matrix m n K) (Q : (Matrix n n K)ˣ) :
    (A * (Q : Matrix n n K)).rank = A.rank := rank_mul_eq_left_of_rank_eq A (rank_unit Q)

@[simp] theorem rank_unit_mul [Fintype m] [DecidableEq m] (P : (Matrix m m K)ˣ) (A : Matrix m n K) :
    ((P : Matrix m m K) * A).rank = A.rank := rank_mul_eq_right_of_rank_eq (rank_unit P) A

/-! ## Sums -/

theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank :=
  (finrank_mono (mulVecLin_add A B ▸ LinearMap.range_add_le _ _)).trans (finrank_add_le_finrank_add_finrank _ _)

theorem rank_smul_le (c : K) (A : Matrix m n K) : (c • A).rank ≤ A.rank :=
  rank_le_rank_of_ker fun v h => by rw [smul_mulVec, h, smul_zero]

theorem rank_smul {c : K} (hc : c ≠ 0) (A : Matrix m n K) : (c • A).rank = A.rank :=
  (rank_smul_le c A).antisymm (by simpa only [inv_smul_smul₀ hc] using rank_smul_le c⁻¹ (c • A))

@[simp] theorem rank_neg (A : Matrix m n K) : (-A).rank = A.rank :=
  rank_eq_rank_of_ker fun v => by rw [neg_mulVec, neg_eq_zero]

theorem rank_sub_comm (A B : Matrix m n K) : (A - B).rank = (B - A).rank := by rw [← neg_sub, rank_neg]

theorem rank_sub_le (A B : Matrix m n K) : (A - B).rank ≤ A.rank + B.rank := by
  simpa only [← sub_eq_add_neg, rank_neg] using rank_add_le A (-B)

theorem rank_le_rank_add_add_rank (A B : Matrix m n K) : A.rank ≤ (A + B).rank + B.rank := by
  simpa only [add_sub_cancel_right] using rank_sub_le (A + B) B

/-- The triangle inequality for the rank distance. -/
theorem rank_sub_le_rank_sub_add (A B C : Matrix m n K) : (A - C).rank ≤ (A - B).rank + (B - C).rank :=
  sub_add_sub_cancel A B C ▸ rank_add_le _ _

theorem rank_sum_le (s : Finset ι) (A : ι → Matrix m n K) : (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank :=
  Finset.le_sum_of_subadditive (rank : Matrix m n K → ℕ) (rank_eq_zero_iff.2 rfl).le rank_add_le s A

/-! ## Zero rows and columns -/

/-- The rank is at most the number of nonzero rows. -/
theorem rank_le_card_of_row_eq_zero {A : Matrix m n K} (s : Finset m) (h : ∀ i ∉ s, A i = 0) : A.rank ≤ s.card :=
  A.rank_le_card_of_support_subset s (Function.support_subset_iff'.2 h)

/-- The rank is at most the number of nonzero columns. -/
theorem rank_le_card_of_col_eq_zero [Fintype m] {A : Matrix m n K} (s : Finset n) (h : ∀ j ∉ s, ∀ i, A i j = 0) :
    A.rank ≤ s.card := A.rank_transpose ▸ rank_le_card_of_row_eq_zero s fun j hj => funext (h j hj)

/-! ## Factorizations -/

/-- A matrix has rank at most `r` exactly when it is the product of a matrix with `r` columns and one with `r` rows. -/
theorem rank_le_card_iff_exists_mul [Fintype ι] {A : Matrix m n K} :
    A.rank ≤ Fintype.card ι ↔ ∃ (B : Matrix m ι K) (C : Matrix ι n K), A = B * C := by
  refine ⟨fun h => ?_, fun ⟨B, C, h⟩ => h ▸ (rank_mul_le_left B C).trans B.rank_le_card_width⟩
  obtain ⟨b, -, hb⟩ := (LinearMap.range A.mulVecLin).exists_linearIndependent_span_eq (d := A.rank) rfl
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
  refine ⟨(of (Function.extend e b 0))ᵀ, range_mulVecLin_le_iff.1 ?_⟩
  rw [← hb, range_mulVecLin]
  exact span_mono (Set.range_subset_iff.2 fun k => ⟨e k, e.injective.extend_apply b 0 k⟩)

theorem rank_le_iff_exists_mul {A : Matrix m n K} {r : ℕ} :
    A.rank ≤ r ↔ ∃ (B : Matrix m (Fin r) K) (C : Matrix (Fin r) n K), A = B * C := by
  rw [← rank_le_card_iff_exists_mul, Fintype.card_fin]

/-- A matrix has rank at most `r` exactly when it is a sum of `r` outer products. -/
theorem rank_le_iff_exists_sum {A : Matrix m n K} {r : ℕ} :
    A.rank ≤ r ↔ ∃ (u : Fin r → m → K) (v : Fin r → n → K), ∀ i j, A i j = ∑ k, u k i * v k j :=
  rank_le_iff_exists_mul.trans ⟨fun ⟨B, C, h⟩ => ⟨Bᵀ, C, fun _ _ => h ▸ rfl⟩, fun ⟨u, v, h⟩ => ⟨(of u)ᵀ, of v, ext h⟩⟩

theorem rank_le_iff_exists_sum_vecMulVec {A : Matrix m n K} {r : ℕ} :
    A.rank ≤ r ↔ ∃ (u : Fin r → m → K) (v : Fin r → n → K), A = ∑ k, vecMulVec (u k) (v k) := by
  simp only [rank_le_iff_exists_sum, ← Matrix.ext_iff, Matrix.sum_apply, vecMulVec_apply]

theorem rank_le_one_iff {A : Matrix m n K} : A.rank ≤ 1 ↔ ∃ u v, A = vecMulVec u v := by
  simp only [rank_le_iff_exists_sum_vecMulVec, Fin.sum_univ_one]
  exact ⟨fun ⟨u, v, h⟩ => ⟨u 0, v 0, h⟩, fun ⟨u, v, h⟩ => ⟨fun _ => u, fun _ => v, h⟩⟩

theorem rank_le_card_of_eq_sum {A : Matrix m n K} (s : Finset ι) (u : ι → m → K) (v : ι → n → K)
    (h : ∀ i j, A i j = ∑ k ∈ s, u k i * v k j) : A.rank ≤ s.card :=
  Fintype.card_coe s ▸ rank_le_card_iff_exists_mul.2 ⟨of fun i k => u k i, of fun k j => v k j,
    ext fun i j => (h i j).trans (Finset.sum_coe_sort s _).symm⟩

/-- **Rank factorization**: both factors have full rank. -/
theorem exists_rank_factorization {A : Matrix m n K} {r : ℕ} (h : A.rank = r) :
    ∃ (B : Matrix m (Fin r) K) (C : Matrix (Fin r) n K), A = B * C ∧ B.rank = r ∧ C.rank = r := by
  obtain ⟨B, C, rfl⟩ := rank_le_iff_exists_mul.1 h.le
  exact ⟨B, C, rfl, (B.rank_le_card_width.trans_eq (Fintype.card_fin r)).antisymm (h.ge.trans (rank_mul_le_left B C)),
    (C.rank_le_card_height.trans_eq (Fintype.card_fin r)).antisymm (h.ge.trans (rank_mul_le_right B C))⟩

/-! ## Minors -/

/-- A matrix of rank at least `r` has `r` independent columns. -/
theorem exists_cols_rank_eq {A : Matrix m n K} {r : ℕ} (h : r ≤ A.rank) :
    ∃ c : Fin r ↪ n, (A.submatrix id c).rank = r :=
  (exists_linearIndependent_comp_of_le_finrank A.col (h.trans_eq A.rank_eq_finrank_span_cols)).imp fun _ hc =>
    (rank_eq_card_width_iff_linearIndependent.2 hc).trans (Fintype.card_fin r)

/-- A matrix of rank at least `r` has `r` independent rows. -/
theorem exists_rows_rank_eq [Fintype m] {A : Matrix m n K} {r : ℕ} (h : r ≤ A.rank) :
    ∃ f : Fin r ↪ m, (A.submatrix f id).rank = r :=
  (exists_cols_rank_eq (h.trans A.rank_transpose.ge)).imp fun _ hf => (rank_transpose _).symm.trans hf

/-- The rank is the size of the largest nonzero minor. -/
theorem le_rank_iff_exists_minor [Fintype m] {A : Matrix m n K} {r : ℕ} :
    r ≤ A.rank ↔ ∃ (f : Fin r ↪ m) (c : Fin r ↪ n), (A.submatrix f c).det ≠ 0 := by
  simp only [← rank_eq_card_iff_det_ne_zero, Fintype.card_fin]
  refine ⟨fun h => ?_, fun ⟨f, c, h⟩ => h.ge.trans (rank_submatrix_le A f c)⟩
  obtain ⟨c, hc⟩ := exists_cols_rank_eq h
  obtain ⟨f, hf⟩ := exists_rows_rank_eq hc.ge
  exact ⟨f, c, hf⟩

theorem card_le_rank_of_det_submatrix_ne_zero [Fintype ι] [DecidableEq ι] {A : Matrix m n K} (f : ι → m) (c : ι → n)
    (h : (A.submatrix f c).det ≠ 0) : Fintype.card ι ≤ A.rank :=
  (rank_eq_card_iff_det_ne_zero.2 h).ge.trans (rank_submatrix_le A f c)

/-- A triangular submatrix with nonzero diagonal bounds the rank from below. The order is given by a weight `w`. -/
theorem card_le_rank_of_triangular {α : Type*} [Fintype ι] [LinearOrder α] {A : Matrix m n K} (f : ι → m) (c : ι → n)
    (w : ι → α) (diag : ∀ i, A (f i) (c i) ≠ 0) (tri : ∀ i j, i ≠ j → A (f i) (c j) ≠ 0 → w i < w j) :
    Fintype.card ι ≤ A.rank := by
  classical
  refine (rank_eq_card_width_iff.2 fun v hv => funext fun k => by_contra fun hk => ?_).ge.trans (rank_submatrix_le A f c)
  obtain ⟨i, hi, max⟩ := (Finset.univ.filter (v · ≠ 0)).exists_max_image w ⟨k, by simpa using hk⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi max
  refine mul_ne_zero (diag i) hi (Eq.trans (Fintype.sum_eq_single (f := fun j => A (f i) (c j) * v j) i ?_).symm (congrFun hv i))
  exact fun j hj => by_contra fun h => (tri i j hj.symm (left_ne_zero_of_mul h)).not_ge (max j (right_ne_zero_of_mul h))

end Matrix
