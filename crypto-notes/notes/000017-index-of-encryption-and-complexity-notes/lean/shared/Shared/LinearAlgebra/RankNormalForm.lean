import Shared.LinearAlgebra.Rank

/-! # Changes of basis

Invertible maps act transitively on independent families of one size and on subspaces of one dimension. Hence a matrix
is determined by its kernel up to row operations, by its column space up to column operations, and by its rank up to
both. -/

open Module Submodule

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem Submodule.exists_linearEquiv_map_eq [FiniteDimensional K V] {S T : Submodule K V}
    (h : finrank K S = finrank K T) : ∃ E : V ≃ₗ[K] V, S.map (E : V →ₗ[K] V) = T := by
  obtain ⟨e⟩ : Nonempty (S ≃ₗ[K] T) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h
  obtain ⟨E, hE⟩ := exists_linearEquiv_restrict_eq e
  refine ⟨E, eq_of_le_of_finrank_eq ?_ ((E.finrank_map_eq S).trans h)⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (congrArg (· ∈ T) (hE ⟨s, hs⟩)).mp (e ⟨s, hs⟩).2

/-- Two linear maps with the same kernel differ by an automorphism of the target. -/
theorem LinearMap.exists_linearEquiv_of_ker_eq [FiniteDimensional K W] {f g : V →ₗ[K] W} (h : ker f = ker g) :
    ∃ E : W ≃ₗ[K] W, ∀ v, E (f v) = g v := by
  obtain ⟨E, hE⟩ :=
    exists_linearEquiv_restrict_eq (f.quotKerEquivRange.symm ≪≫ₗ quotEquivOfEq _ _ h ≪≫ₗ g.quotKerEquivRange)
  refine ⟨E, fun v => (hE (f.quotKerEquivRange (Submodule.Quotient.mk v))).symm.trans ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

theorem LinearIndependent.exists_linearEquiv_apply_eq [FiniteDimensional K V] {ι : Type*} {u v : ι → V}
    (hu : LinearIndependent K u) (hv : LinearIndependent K v) : ∃ E : V ≃ₗ[K] V, ∀ i, E (u i) = v i :=
  (LinearMap.exists_linearEquiv_of_ker_eq
    ((linearIndependent_iff_ker.1 hu).trans (linearIndependent_iff_ker.1 hv).symm)).imp
    fun _ h i => by simpa using h (Finsupp.single i 1)

/-- A linear map can take any values on independent vectors. -/
theorem LinearIndependent.exists_linearMap_apply_eq {ι : Type*} {u : ι → V} (hu : LinearIndependent K u) (w : ι → W) :
    ∃ f : V →ₗ[K] W, ∀ i, f (u i) = w i := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.1 hu)
  refine ⟨Finsupp.linearCombination K w ∘ₗ g, fun i => ?_⟩
  have : g (u i) = Finsupp.single i 1 := by simpa using LinearMap.congr_fun hg (Finsupp.single i 1)
  simp [this]

namespace Matrix

variable {ι m m' n n' : Type*} [Fintype m] [Fintype n]

theorem exists_unit_mulVec_eq [DecidableEq n] (E : (n → K) ≃ₗ[K] n → K) :
    ∃ P : (Matrix n n K)ˣ, ∀ v, (P : Matrix n n K) *ᵥ v = E v := by
  have h : ∀ v, LinearMap.toMatrix' E.toLinearMap *ᵥ v = E v := LinearMap.toMatrix'_mulVec _
  obtain ⟨P, hP⟩ := rank_eq_card_iff_isUnit.1 (rank_eq_card_width_iff.2 fun v hv => E.map_eq_zero_iff.1 ((h v).symm.trans hv))
  exact ⟨P, hP ▸ h⟩

/-- Two matrices have the same kernel exactly when they differ by row operations. -/
theorem ker_mulVecLin_eq_iff [DecidableEq m] {A B : Matrix m n K} :
    LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin ↔ ∃ P : (Matrix m m K)ˣ, B = (P : Matrix m m K) * A := by
  refine ⟨fun h => ?_, fun ⟨P, h⟩ => (ker_mulVecLin_le_iff.2 ⟨_, h⟩).antisymm (ker_mulVecLin_le_iff.2 ⟨P⁻¹.val, ?_⟩)⟩
  · obtain ⟨E, hE⟩ := LinearMap.exists_linearEquiv_of_ker_eq h
    obtain ⟨P, hP⟩ := exists_unit_mulVec_eq E
    exact ⟨P, ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, hP]; exact (hE v).symm⟩
  · rw [h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Two matrices have the same row space exactly when they differ by row operations. -/
theorem span_rows_eq_iff [DecidableEq m] {A B : Matrix m n K} :
    span K (Set.range A.row) = span K (Set.range B.row) ↔ ∃ P : (Matrix m m K)ˣ, B = (P : Matrix m m K) * A := by
  rw [← perp_inj, perp_span_rows, perp_span_rows, ker_mulVecLin_eq_iff]

/-- Two matrices have the same column space exactly when they differ by column operations. -/
theorem range_mulVecLin_eq_iff [DecidableEq n] {A B : Matrix m n K} :
    LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin ↔ ∃ Q : (Matrix n n K)ˣ, B = A * (Q : Matrix n n K) := by
  refine ⟨fun h => ?_, fun ⟨Q, h⟩ => (range_mulVecLin_le_iff.2 ⟨Q⁻¹.val, ?_⟩).antisymm (range_mulVecLin_le_iff.2 ⟨_, h⟩)⟩
  · rw [← perp_inj, perp_range_mulVecLin, perp_range_mulVecLin, ker_mulVecLin_eq_iff] at h
    obtain ⟨P, hP⟩ := h
    obtain ⟨Q, hQ⟩ := rank_eq_card_iff_isUnit.1 ((rank_transpose P.val).trans (rank_unit P))
    exact ⟨Q, by rw [hQ, ← B.transpose_transpose, hP, transpose_mul, transpose_transpose]⟩
  · rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Two matrices of full row rank differ by column operations. -/
theorem exists_eq_mul_unit_of_rank_eq_height [DecidableEq n] {A B : Matrix m n K} (hA : A.rank = Fintype.card m)
    (hB : B.rank = Fintype.card m) : ∃ Q : (Matrix n n K)ˣ, B = A * (Q : Matrix n n K) :=
  range_mulVecLin_eq_iff.1 (Submodule.ext fun v =>
    iff_of_true (rank_eq_card_height_iff_surjective.1 hA v) (rank_eq_card_height_iff_surjective.1 hB v))

/-- Two matrices of full column rank differ by row operations. -/
theorem exists_eq_unit_mul_of_rank_eq_width [DecidableEq m] {A B : Matrix m n K} (hA : A.rank = Fintype.card n)
    (hB : B.rank = Fintype.card n) : ∃ P : (Matrix m m K)ˣ, B = (P : Matrix m m K) * A :=
  ker_mulVecLin_eq_iff.1 ((ker_mulVecLin_eq_bot_iff.2 (rank_eq_card_width_iff.1 hA)).trans
    (ker_mulVecLin_eq_bot_iff.2 (rank_eq_card_width_iff.1 hB)).symm)

/-- Two matrices of one shape are equivalent exactly when they have the same rank. -/
theorem rank_eq_rank_iff [DecidableEq m] [DecidableEq n] {A B : Matrix m n K} :
    A.rank = B.rank ↔ ∃ (P : (Matrix m m K)ˣ) (Q : (Matrix n n K)ˣ), B = (P : Matrix m m K) * A * (Q : Matrix n n K) := by
  refine ⟨fun h => ?_, fun ⟨P, Q, h⟩ => by rw [h, rank_mul_unit, rank_unit_mul]⟩
  generalize hr : B.rank = r at h
  obtain ⟨A₁, A₂, rfl, hA₁, hA₂⟩ := exists_rank_factorization h
  obtain ⟨B₁, B₂, rfl, hB₁, hB₂⟩ := exists_rank_factorization hr
  have e := (Fintype.card_fin r).symm
  obtain ⟨P, rfl⟩ := exists_eq_unit_mul_of_rank_eq_width (hA₁.trans e) (hB₁.trans e)
  obtain ⟨Q, rfl⟩ := exists_eq_mul_unit_of_rank_eq_height (hA₂.trans e) (hB₂.trans e)
  exact ⟨P, Q, by simp only [Matrix.mul_assoc]⟩

/-- A matrix has rank at least `r` exactly when it restricts to the identity matrix of size `r`. -/
theorem card_le_rank_iff_exists_mul_mul_eq_one [Fintype ι] [DecidableEq ι] {A : Matrix m n K} :
    Fintype.card ι ≤ A.rank ↔ ∃ (P : Matrix ι m K) (Q : Matrix n ι K), P * A * Q = 1 := by
  classical
  refine ⟨fun h => ?_, fun ⟨P, Q, h⟩ => by simpa only [h, rank_one] using rank_mul_mul_le P A Q⟩
  obtain ⟨c, hc⟩ := exists_cols_rank_eq h
  obtain ⟨P, hP⟩ := rank_eq_card_width_iff_exists_left_inverse.1 ((rank_submatrix _ (.refl m) (Fintype.equivFin ι)).trans hc)
  refine ⟨P, (1 : Matrix n n K).submatrix (Equiv.refl n) (c ∘ Fintype.equivFin ι), ?_⟩
  rw [Matrix.mul_assoc, mul_submatrix_one]
  exact hP

theorem rank_le_rank_iff [Fintype n'] {A : Matrix m n K} {B : Matrix m' n' K} :
    B.rank ≤ A.rank ↔ ∃ (P : Matrix m' m K) (Q : Matrix n n' K), B = P * A * Q := by
  refine ⟨fun h => ?_, fun ⟨P, Q, h⟩ => h ▸ rank_mul_mul_le P A Q⟩
  obtain ⟨B₁, B₂, rfl⟩ := rank_le_iff_exists_mul.1 h
  obtain ⟨P, Q, e⟩ := card_le_rank_iff_exists_mul_mul_eq_one.1 (Fintype.card_fin A.rank).le
  refine ⟨B₁ * P, Q * B₂, ?_⟩
  calc B₁ * B₂ = B₁ * (P * A * Q) * B₂ := by rw [e, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The rank normal form**: row and column operations turn a matrix of rank `r` into `r` ones on the diagonal. -/
theorem exists_rank_normal_form_fin {a b r : ℕ} {A : Matrix (Fin a) (Fin b) K} (h : A.rank = r) :
    ∃ (P : (Matrix (Fin a) (Fin a) K)ˣ) (Q : (Matrix (Fin b) (Fin b) K)ˣ),
      P.val * A * Q.val = of fun (i : Fin a) (j : Fin b) => if i.val = j.val ∧ i.val < r then 1 else 0 := by
  have ha := h.ge.trans A.rank_le_height
  have hb := h.ge.trans A.rank_le_width
  refine (rank_eq_rank_iff.1 (h.trans (le_antisymm ?_ ?_))).imp fun _ => .imp fun _ => Eq.symm
  · refine (Fintype.card_fin r).ge.trans
      (card_le_rank_of_triangular (Fin.castLE ha) (Fin.castLE hb) (fun _ => 0) (fun i => by simp) fun i j hij => ?_)
    simp [Fin.val_inj, hij]
  · refine (rank_le_card_of_row_eq_zero (Finset.univ.image (Fin.castLE ha)) fun i hi => funext fun j => ?_).trans
      (Finset.card_image_le.trans_eq (Fintype.card_fin r))
    exact ite_eq_right fun e => hi (Finset.mem_image.2 ⟨⟨i, e.2⟩, Finset.mem_univ _, rfl⟩)

/-- Every matrix has a generalized inverse. -/
theorem exists_mul_mul_eq_self (A : Matrix m n K) : ∃ G : Matrix n m K, A * G * A = A := by
  generalize h : A.rank = r
  obtain ⟨B, C, rfl, hB, hC⟩ := exists_rank_factorization h
  obtain ⟨B', hB⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (hB.trans (Fintype.card_fin r).symm)
  obtain ⟨C', hC⟩ := rank_eq_card_height_iff_exists_right_inverse.1 (hC.trans (Fintype.card_fin r).symm)
  refine ⟨C' * B', ?_⟩
  calc _ = B * (C * C') * (B' * B) * C := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hB, hC, Matrix.mul_one, Matrix.mul_one]

/-- The trace of an idempotent matrix is its rank. -/
theorem trace_eq_rank_of_mul_self {A : Matrix n n K} (hA : A * A = A) : A.trace = A.rank := by
  generalize h : A.rank = r
  obtain ⟨B, C, rfl, hB, hC⟩ := exists_rank_factorization h
  obtain ⟨B', hB⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (hB.trans (Fintype.card_fin r).symm)
  obtain ⟨C', hC⟩ := rank_eq_card_height_iff_exists_right_inverse.1 (hC.trans (Fintype.card_fin r).symm)
  have : B' * B * (C * B) * (C * C') = B' * B * (C * C') := by
    simpa only [Matrix.mul_assoc] using congrArg (B' * · * C') hA
  rw [hB, hC, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one] at this
  rw [trace_mul_comm, this, trace_one, Fintype.card_fin]

/-- A matrix of rank at most `r + s` is the sum of one of rank at most `r` and one of rank at most `s`. -/
theorem exists_eq_add_of_rank_le_add {A : Matrix m' n K} {r s : ℕ} (h : A.rank ≤ r + s) :
    ∃ B C : Matrix m' n K, A = B + C ∧ B.rank ≤ r ∧ C.rank ≤ s := by
  obtain ⟨u, v, rfl⟩ := rank_le_iff_exists_sum_vecMulVec.1 h
  exact ⟨_, _, Fin.sum_univ_add _, rank_le_iff_exists_sum_vecMulVec.2 ⟨_, _, rfl⟩, rank_le_iff_exists_sum_vecMulVec.2 ⟨_, _, rfl⟩⟩

end Matrix
