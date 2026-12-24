import Shared.LinearAlgebra.OperatorNorm

/-! # The operator norm of structured matrices

Diagonal matrices, matrices of rank one, submatrices, Schur's test, sums with orthogonal parts, and Kronecker products. -/

noncomputable section

open Finset RCLike
open scoped Kronecker

namespace Matrix

variable {𝕜 l m n m' n' ι : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] {c : ℝ}

theorem mul_opNorm_le_bound {A : Matrix m n 𝕜} {a : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ v, a * l2Norm (A *ᵥ v) ≤ c * l2Norm v) : a * A.opNorm ≤ c := by
  rw [← abs_of_nonneg ha, ← opNorm_real_smul]
  exact opNorm_le_bound hc fun v => by rw [smul_mulVec, l2Norm_real_smul, abs_of_nonneg ha]; exact h v

/-! ## Diagonal matrices, rank one, and submatrices -/

theorem opNorm_diagonal_le [DecidableEq n] {d : n → 𝕜} (hc : 0 ≤ c) (h : ∀ i, ‖d i‖ ≤ c) : (diagonal d).opNorm ≤ c :=
  opNorm_le_bound hc fun v => l2Norm_le_mul_of_forall hc fun i => by
    rw [mulVec_diagonal, norm_mul]
    exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

theorem opNorm_diagonal_le_iff [DecidableEq n] {d : n → 𝕜} (hc : 0 ≤ c) : (diagonal d).opNorm ≤ c ↔ ∀ i, ‖d i‖ ≤ c :=
  ⟨fun h i => le_trans (by simpa only [diagonal_apply_eq] using norm_apply_le_opNorm (diagonal d) i i) h,
    opNorm_diagonal_le hc⟩

/-- The norm of a diagonal matrix is the largest absolute value of an entry. -/
theorem opNorm_diagonal [DecidableEq n] (d : n → 𝕜) : (diagonal d).opNorm = ‖d‖ :=
  le_antisymm (opNorm_diagonal_le (norm_nonneg d) (norm_le_pi_norm d))
    ((pi_norm_le_iff_of_nonneg (opNorm_nonneg _)).2 ((opNorm_diagonal_le_iff (opNorm_nonneg _)).1 le_rfl))

theorem opNorm_vecMulVec (u : m → 𝕜) (v : n → 𝕜) : (vecMulVec u v).opNorm = l2Norm u * l2Norm v := by
  have e (w : n → 𝕜) : l2Norm (vecMulVec u v *ᵥ w) = l2Norm u * ‖v ⬝ᵥ w‖ := by
    rw [vecMulVec_mulVec, op_smul_eq_smul, l2Norm_smul, mul_comm]
  refine le_antisymm (opNorm_le_bound (by positivity) fun w => ?_) ?_
  · rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_dotProduct_le v w) (l2Norm_nonneg u)
  obtain rfl | hv := eq_or_ne v 0
  · rw [l2Norm_zero, mul_zero]; positivity
  have h := l2Norm_mulVec_le (vecMulVec u v) (star v)
  rw [e, dotProduct_comm, star_dotProduct_self_eq_l2Norm_sq, norm_ofReal, abs_of_nonneg (sq_nonneg _), l2Norm_star, sq,
    ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (l2Norm_pos.2 hv)

/-- Deleting rows and columns does not increase the norm. -/
theorem opNorm_submatrix_le (A : Matrix m n 𝕜) {f : m' → m} {g : n' → n} (hf : f.Injective) (hg : g.Injective) :
    (A.submatrix f g).opNorm ≤ A.opNorm := by
  have rows : (A.submatrix f id).opNorm ≤ A.opNorm :=
    opNorm_le_bound (opNorm_nonneg _) fun v => (l2Norm_comp_le (A *ᵥ v) hf).trans (l2Norm_mulVec_le A v)
  rw [← opNorm_transpose] at rows ⊢
  exact opNorm_le_bound (opNorm_nonneg _) fun v =>
    (l2Norm_comp_le ((A.submatrix f id)ᵀ *ᵥ v) hg).trans (l2Norm_mulVec_le_of_opNorm_le rows v)

theorem opNorm_submatrix_equiv (A : Matrix m n 𝕜) (e : m' ≃ m) (f : n' ≃ n) : (A.submatrix e f).opNorm = A.opNorm :=
  le_antisymm (opNorm_submatrix_le A e.injective f.injective) <| by
    simpa using opNorm_submatrix_le (A.submatrix e f) e.symm.injective f.symm.injective

theorem opNorm_reindex (e : m ≃ m') (f : n ≃ n') (A : Matrix m n 𝕜) : (reindex e f A).opNorm = A.opNorm :=
  opNorm_submatrix_equiv A e.symm f.symm

/-! ## Bounds from the entries -/

private theorem norm_mulVec_apply_le (A : Matrix m n 𝕜) (v : n → 𝕜) (i : m) : ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ :=
  (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)

/-- A matrix has no larger norm than a nonnegative matrix that dominates it entry by entry. -/
theorem opNorm_le_of_norm_apply_le {A : Matrix m n 𝕜} {B : Matrix m n ℝ} (h : ∀ i j, ‖A i j‖ ≤ B i j) :
    A.opNorm ≤ B.opNorm := by
  refine opNorm_le_bound (opNorm_nonneg B) fun v => ?_
  rw [← l2Norm_norm v]
  refine le_trans (l2Norm_mono fun i => (norm_mulVec_apply_le A v i).trans ?_) (l2Norm_mulVec_le B _)
  exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h i j) (norm_nonneg (v j))).trans (le_abs_self _)

/-- Schur's test, with weights `p` on the rows and `q` on the columns. -/
theorem opNorm_le_schur_weighted {A : Matrix m n 𝕜} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : m → ℝ) (q : n → ℝ)
    (hq : ∀ j, 0 < q j) (row : ∀ i, ∑ j, ‖A i j‖ * q j ≤ a * p i) (col : ∀ j, ∑ i, ‖A i j‖ * p i ≤ b * q j) :
    A.opNorm ≤ √(a * b) := by
  refine Real.le_sqrt_of_sq_le ((opNorm_sq_le_iff (mul_nonneg ha hb)).2 fun v => ?_)
  have hw (j : n) : 0 ≤ ‖v j‖ ^ 2 / q j := div_nonneg (sq_nonneg _) (hq j).le
  have entry (i : m) : ‖(A *ᵥ v) i‖ ^ 2 ≤ a * p i * ∑ j, ‖A i j‖ * (‖v j‖ ^ 2 / q j) :=
    calc _ ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_apply_le A v i) 2
      _ ≤ (∑ j, ‖A i j‖ * q j) * ∑ j, ‖A i j‖ * (‖v j‖ ^ 2 / q j) :=
        sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => mul_nonneg (norm_nonneg _) (hq j).le)
          (fun j _ => mul_nonneg (norm_nonneg _) (hw j)) fun j _ => le_of_eq (by have := (hq j).ne'; field_simp)
      _ ≤ _ := mul_le_mul_of_nonneg_right (row i) (sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hw j))
  rw [l2Norm_sq, l2Norm_sq]
  calc _ ≤ ∑ i, a * p i * ∑ j, ‖A i j‖ * (‖v j‖ ^ 2 / q j) := sum_le_sum fun i _ => entry i
    _ = ∑ j, a * (‖v j‖ ^ 2 / q j) * ∑ i, ‖A i j‖ * p i := by
      simp only [Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j, a * (‖v j‖ ^ 2 / q j) * (b * q j) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (col j) (mul_nonneg ha (hw j))
    _ = _ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun j _ => by have := (hq j).ne'; field_simp

/-- Schur's test: the norm is at most the geometric mean of the largest row sum and the largest column sum. -/
theorem opNorm_le_schur {A : Matrix m n 𝕜} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (row : ∀ i, ∑ j, ‖A i j‖ ≤ a)
    (col : ∀ j, ∑ i, ‖A i j‖ ≤ b) : A.opNorm ≤ √(a * b) :=
  opNorm_le_schur_weighted ha hb (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (by simpa only [mul_one] using row)
    (by simpa only [mul_one] using col)

theorem opNorm_le_of_row_col_sums {A : Matrix m n 𝕜} (hc : 0 ≤ c) (row : ∀ i, ∑ j, ‖A i j‖ ≤ c)
    (col : ∀ j, ∑ i, ‖A i j‖ ≤ c) : A.opNorm ≤ c :=
  (opNorm_le_schur hc hc row col).trans_eq (Real.sqrt_mul_self hc)

theorem IsHermitian.opNorm_le_of_row_sums {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hc : 0 ≤ c)
    (row : ∀ i, ∑ j, ‖A i j‖ ≤ c) : A.opNorm ≤ c :=
  opNorm_le_of_row_col_sums hc row fun j =>
    le_of_eq_of_le (sum_congr rfl fun i _ => by rw [← hA.apply i j]; exact norm_conj _) (row j)

/-- A real matrix has the same norm as a complex matrix. -/
theorem opNorm_map_ofReal (A : Matrix m n ℝ) : (A.map ((↑) : ℝ → 𝕜)).opNorm = A.opNorm := by
  refine le_antisymm ((opNorm_le_iff_sq (opNorm_nonneg A)).2 fun v => ?_) (opNorm_le_bound (opNorm_nonneg _) fun v => ?_)
  · have h₁ := l2Norm_mulVec_sq_le A fun j => re (v j)
    have h₂ := l2Norm_mulVec_sq_le A fun j => im (v j)
    simp only [l2Norm_sq_real, mulVec, dotProduct] at h₁ h₂
    simp only [l2Norm_sq, norm_sq_eq_def, ← sq, sum_add_distrib, mulVec, dotProduct, map_sum, map_apply, re_ofReal_mul,
      im_ofReal_mul]
    linarith
  · rw [← l2Norm_ofReal (𝕜 := 𝕜) v, ← l2Norm_ofReal (𝕜 := 𝕜) (A *ᵥ v)]
    refine le_of_eq_of_le (congrArg _ (funext fun i => ?_)) (l2Norm_mulVec_le _ _)
    simp only [mulVec, dotProduct, map_apply, ofReal_sum, ofReal_mul]

/-! ## Sums and blocks -/

/-- The inequality of Cauchy and Schwarz for operators. -/
theorem opNorm_sum_mul_le (s : Finset ι) (A : ι → Matrix l m 𝕜) (B : ι → Matrix m n 𝕜) :
    (∑ k ∈ s, A k * B k).opNorm ≤ √(∑ k ∈ s, A k * (A k)ᴴ).opNorm * √(∑ k ∈ s, (B k)ᴴ * B k).opNorm := by
  refine opNorm_le_of_forall_re_le (by positivity) fun u v => ?_
  have hu : ∑ k ∈ s, l2Norm ((A k)ᴴ *ᵥ u) ^ 2 ≤ (∑ k ∈ s, A k * (A k)ᴴ).opNorm * l2Norm u ^ 2 := by
    refine le_of_eq_of_le ?_ ((le_abs_self _).trans (abs_re_star_dotProduct_mulVec_le _ u))
    simp only [l2Norm_mulVec_sq, conjTranspose_conjTranspose, sum_mulVec, dotProduct_sum, map_sum]
  have hv : ∑ k ∈ s, l2Norm (B k *ᵥ v) ^ 2 ≤ (∑ k ∈ s, (B k)ᴴ * B k).opNorm * l2Norm v ^ 2 := by
    refine le_of_eq_of_le ?_ ((le_abs_self _).trans (abs_re_star_dotProduct_mulVec_le _ v))
    simp only [l2Norm_mulVec_sq, sum_mulVec, dotProduct_sum, map_sum]
  rw [sum_mulVec, dotProduct_sum, map_sum]
  calc _ ≤ ∑ k ∈ s, l2Norm ((A k)ᴴ *ᵥ u) * l2Norm (B k *ᵥ v) := sum_le_sum fun k _ => by
        refine le_of_eq_of_le ?_ (re_star_dotProduct_le _ _)
        rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (opNorm_nonneg _), Real.sqrt_mul (opNorm_nonneg _), Real.sqrt_sq (l2Norm_nonneg u),
        Real.sqrt_sq (l2Norm_nonneg v)]
      ring

private theorem l2Norm_sum_mulVec_sq {s : Finset ι} {A : ι → Matrix m n 𝕜}
    (h : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → (A k)ᴴ * A k' = 0) (v : ι → n → 𝕜) :
    l2Norm (∑ k ∈ s, A k *ᵥ v k) ^ 2 = ∑ k ∈ s, l2Norm (A k *ᵥ v k) ^ 2 :=
  l2Norm_sum_sq_of_orthogonal fun k hk k' hk' hne => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h k hk k' hk' hne, zero_mulVec, dotProduct_zero]

/-- For matrices with orthogonal ranges, the squares of the norms add at worst. -/
theorem opNorm_sum_sq_le_of_orthogonal {s : Finset ι} {A : ι → Matrix m n 𝕜}
    (h : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → (A k)ᴴ * A k' = 0) : (∑ k ∈ s, A k).opNorm ^ 2 ≤ ∑ k ∈ s, (A k).opNorm ^ 2 :=
  (opNorm_sq_le_iff (sum_nonneg fun _ _ => sq_nonneg _)).2 fun v => by
    rw [sum_mulVec, l2Norm_sum_mulVec_sq h fun _ => v, Finset.sum_mul]
    exact sum_le_sum fun k _ => l2Norm_mulVec_sq_le (A k) v

/-- For matrices with orthogonal ranges and orthogonal row spaces, the norm of the sum is at most the largest norm. -/
theorem opNorm_sum_le_of_orthogonal {s : Finset ι} {A : ι → Matrix m n 𝕜} (hc : 0 ≤ c)
    (h₁ : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → (A k)ᴴ * A k' = 0) (h₂ : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → A k * (A k')ᴴ = 0)
    (h : ∀ k ∈ s, (A k).opNorm ≤ c) : (∑ k ∈ s, A k).opNorm ≤ c := by
  refine opNorm_le_bound hc fun v => ?_
  have e : l2Norm ((∑ k ∈ s, A k) *ᵥ v) ^ 2 = ∑ k ∈ s, l2Norm (A k *ᵥ v) ^ 2 := by
    rw [sum_mulVec, l2Norm_sum_mulVec_sq h₁ fun _ => v]
  have back : l2Norm (∑ k ∈ s, (A k)ᴴ *ᵥ A k *ᵥ v) ≤ c * l2Norm ((∑ k ∈ s, A k) *ᵥ v) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [l2Norm_sum_mulVec_sq (by simpa only [conjTranspose_conjTranspose] using h₂), mul_pow, e, Finset.mul_sum]
    exact sum_le_sum fun k hk => (opNorm_le_iff_sq hc).1 ((opNorm_conjTranspose _).trans_le (h k hk)) _
  have cs : l2Norm ((∑ k ∈ s, A k) *ᵥ v) ^ 2 ≤ l2Norm v * l2Norm (∑ k ∈ s, (A k)ᴴ *ᵥ A k *ᵥ v) := by
    refine le_of_eq_of_le (e.trans ?_) (re_star_dotProduct_le _ _)
    simp only [l2Norm_mulVec_sq, dotProduct_sum, map_sum, mulVec_mulVec]
  obtain h0 | h0 := (l2Norm_nonneg ((∑ k ∈ s, A k) *ᵥ v)).eq_or_lt
  · rw [← h0]; positivity
  refine le_of_mul_le_mul_right ?_ h0
  linarith [mul_le_mul_of_nonneg_left back (l2Norm_nonneg v)]

/-- If the rows and the columns carry labels and `A` joins only equal labels, it suffices to test vectors that are
supported on one label. -/
theorem opNorm_le_of_fibers {A : Matrix m n 𝕜} (f : m → ι) (g : n → ι) (hc : 0 ≤ c) (hA : ∀ i j, f i ≠ g j → A i j = 0)
    (h : ∀ k v, (∀ j, g j ≠ k → v j = 0) → l2Norm (A *ᵥ v) ≤ c * l2Norm v) : A.opNorm ≤ c := by
  classical
  refine (opNorm_le_iff_sq hc).2 fun v => ?_
  let w (k : ι) (j : n) : 𝕜 := if g j = k then v j else 0
  have e (i : m) : (A *ᵥ v) i = (A *ᵥ w (f i)) i := sum_congr rfl fun j _ => by
    by_cases hj : g j = f i
    · simp only [w, ite_eq_left hj]
    · simp only [hA i j (Ne.symm hj), zero_mul]
  calc _ ≤ ∑ k ∈ univ.image f, l2Norm (A *ᵥ w k) ^ 2 := by
        simp only [l2Norm_sq, e]
        rw [sum_comm]
        exact sum_le_sum fun i _ => single_le_sum (f := fun k => ‖(A *ᵥ w k) i‖ ^ 2) (fun _ _ => sq_nonneg _)
          (mem_image_of_mem f (mem_univ i))
    _ ≤ ∑ k ∈ univ.image f, c ^ 2 * l2Norm (w k) ^ 2 := sum_le_sum fun k _ =>
        (pow_le_pow_left₀ (l2Norm_nonneg _) (h k (w k) fun j hj => ite_eq_right hj) 2).trans_eq (mul_pow _ _ _)
    _ ≤ _ := by
      simp only [← Finset.mul_sum, l2Norm_sq]
      rw [sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (sq_nonneg c)
      have (k : ι) : ‖w k j‖ ^ 2 = if g j = k then ‖v j‖ ^ 2 else 0 := by simp only [w]; split_ifs <;> simp
      simp only [this, sum_ite_eq]
      split_ifs
      exacts [le_rfl, sq_nonneg _]

theorem opNorm_blockDiagonal_le [DecidableEq l] {A : l → Matrix m n 𝕜} (hc : 0 ≤ c) (h : ∀ k, (A k).opNorm ≤ c) :
    (blockDiagonal A).opNorm ≤ c := by
  refine (opNorm_le_iff_sq hc).2 fun v => ?_
  rw [l2Norm_sq_prod_right, l2Norm_sq_prod_right, Finset.mul_sum]
  refine sum_le_sum fun k _ => le_of_eq_of_le ?_ ((opNorm_le_iff_sq hc).1 (h k) _)
  congr 2
  funext i
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem opNorm_fromBlocks_zero (A : Matrix m n 𝕜) (B : Matrix m' n' 𝕜) :
    (fromBlocks A 0 0 B).opNorm = max A.opNorm B.opNorm := by
  have h₁ := opNorm_submatrix_le (fromBlocks A 0 0 B) Sum.inl_injective Sum.inl_injective
  have h₂ := opNorm_submatrix_le (fromBlocks A 0 0 B) Sum.inr_injective Sum.inr_injective
  rw [show (fromBlocks A 0 0 B).submatrix Sum.inl Sum.inl = A from rfl] at h₁
  rw [show (fromBlocks A 0 0 B).submatrix Sum.inr Sum.inr = B from rfl] at h₂
  refine le_antisymm ?_ (max_le h₁ h₂)
  have hc : 0 ≤ max A.opNorm B.opNorm := le_max_of_le_left (opNorm_nonneg A)
  refine (opNorm_le_iff_sq hc).2 fun v => ?_
  have e := l2Norm_sq_sumElim (v ∘ Sum.inl) (v ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at e
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, l2Norm_sq_sumElim, e, mul_add]
  exact add_le_add ((opNorm_le_iff_sq hc).1 (le_max_left _ _) _) ((opNorm_le_iff_sq hc).1 (le_max_right _ _) _)

/-! ## Kronecker products -/

theorem opNorm_kronecker_one_le [DecidableEq l] (A : Matrix m n 𝕜) : (A ⊗ₖ (1 : Matrix l l 𝕜)).opNorm ≤ A.opNorm := by
  refine le_of_eq_of_le (congrArg _ ?_) (opNorm_blockDiagonal_le (A := fun _ : l => A) (opNorm_nonneg A) fun _ => le_rfl)
  ext i j
  simp only [kroneckerMap_apply, blockDiagonal_apply, one_apply, mul_ite, mul_one, mul_zero]

theorem opNorm_kronecker_comm (A : Matrix m n 𝕜) (B : Matrix m' n' 𝕜) : (A ⊗ₖ B).opNorm = (B ⊗ₖ A).opNorm := by
  rw [← opNorm_submatrix_equiv (B ⊗ₖ A) (Equiv.prodComm m m') (Equiv.prodComm n n')]
  exact congrArg _ (Matrix.ext fun i j => mul_comm (A i.1 j.1) (B i.2 j.2))

theorem opNorm_one_kronecker_le [DecidableEq l] (A : Matrix m n 𝕜) : ((1 : Matrix l l 𝕜) ⊗ₖ A).opNorm ≤ A.opNorm :=
  (opNorm_kronecker_comm _ _).trans_le (opNorm_kronecker_one_le A)

/-- The norm is multiplicative on Kronecker products. -/
theorem opNorm_kronecker (A : Matrix m n 𝕜) (B : Matrix m' n' 𝕜) : (A ⊗ₖ B).opNorm = A.opNorm * B.opNorm := by
  classical
  refine le_antisymm ?_ (mul_opNorm_le_bound (opNorm_nonneg A) (opNorm_nonneg _) fun v => ?_)
  · have h := opNorm_mul_le_of_le (opNorm_kronecker_one_le (l := m') A) (opNorm_one_kronecker_le (l := n) B)
    rwa [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] at h
  rw [mul_comm]
  refine mul_opNorm_le_bound (l2Norm_nonneg _) (by positivity) fun u => ?_
  have e : (A ⊗ₖ B) *ᵥ (fun p => u p.1 * v p.2) = fun p => (A *ᵥ u) p.1 * (B *ᵥ v) p.2 := by
    funext p
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  have h := l2Norm_mulVec_le (A ⊗ₖ B) fun p => u p.1 * v p.2
  rw [e, l2Norm_tensor, l2Norm_tensor] at h
  linarith

end Matrix
