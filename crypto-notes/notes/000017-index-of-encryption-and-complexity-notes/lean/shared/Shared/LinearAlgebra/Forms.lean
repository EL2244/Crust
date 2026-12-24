import Shared.LinearAlgebra.RankNormalForm

/-! # Alternating and symmetric bilinear forms

A matrix `A` stands for the form `u ⬝ᵥ A *ᵥ v`. Over any field, an alternating form of rank `2k` is a sum of `k` wedge
products, and a symmetric form of rank `r` that is not alternating is a combination of `r` squares. Both follow by
removing one rank at a time. -/

open Module Submodule

namespace Matrix

variable {K m n : Type*}

/-- An alternating matrix is skew-symmetric with zero diagonal. -/
structure IsAlt [AddGroup K] (A : Matrix n n K) : Prop where
  skew : ∀ i j, A j i = -A i j
  diag : ∀ i, A i i = 0

variable [Field K]

theorem IsAlt.transpose_eq {A : Matrix n n K} (h : A.IsAlt) : Aᵀ = -A := Matrix.ext h.skew

theorem isAlt_zero : (0 : Matrix n n K).IsAlt := ⟨fun _ _ => neg_zero.symm, fun _ => rfl⟩

theorem isAlt_sub_transpose (A : Matrix n n K) : (A - Aᵀ).IsAlt := ⟨fun _ _ => (neg_sub _ _).symm, fun _ => sub_self _⟩

theorem IsAlt.add {A B : Matrix n n K} (hA : A.IsAlt) (hB : B.IsAlt) : (A + B).IsAlt :=
  ⟨fun i j => by rw [add_apply, add_apply, hA.skew i j, hB.skew i j, neg_add], fun i => by simp [hA.diag, hB.diag]⟩

theorem IsAlt.smul {A : Matrix n n K} (h : A.IsAlt) (c : K) : (c • A).IsAlt :=
  ⟨fun i j => by simp [h.skew i j], fun i => by simp [h.diag]⟩

theorem IsAlt.submatrix {A : Matrix n n K} (h : A.IsAlt) (f : m → n) : (A.submatrix f f).IsAlt :=
  ⟨fun _ _ => h.skew _ _, fun _ => h.diag _⟩

variable [Fintype n]

private theorem form_single_add [DecidableEq n] (A : Matrix n n K) (i j : n) :
    (Pi.single i 1 + Pi.single j 1) ⬝ᵥ A *ᵥ (Pi.single i 1 + Pi.single j 1) = A i i + A j i + (A i j + A j j) := by
  simp only [mulVec_add, dotProduct_add, add_dotProduct, mulVec_single_one, single_one_dotProduct, col_apply]

theorem isAlt_iff {A : Matrix n n K} : A.IsAlt ↔ ∀ v, v ⬝ᵥ A *ᵥ v = 0 := by
  classical
  refine ⟨fun h v => ?_, fun h => ?_⟩
  · -- `A = U - Uᵀ`, where `U` is the part of `A` above the diagonal.
    let e := Fintype.equivFin n
    obtain ⟨U, rfl⟩ : ∃ U : Matrix n n K, A = U - Uᵀ := ⟨of fun i j => if e i < e j then A i j else 0, ext fun i j => by
      rcases lt_trichotomy (e i) (e j) with c | c | c
      · simp [c, c.not_gt]
      · simp [e.injective c, h.diag]
      · simp [c, c.not_gt, h.skew i j]⟩
    rw [sub_mulVec, dotProduct_sub, mulVec_transpose, dotProduct_mulVec, dotProduct_comm, sub_self]
  · have diag (i) : A i i = 0 := by simpa only [mulVec_single_one, single_one_dotProduct, col_apply] using h (Pi.single i 1)
    exact ⟨fun i j => by linear_combination (form_single_add A i j).symm.trans (h _) - diag i - diag j, diag⟩

/-- A matrix is alternating exactly when its bilinear form is. -/
theorem isAlt_iff_toBilin' [DecidableEq n] {A : Matrix n n K} : A.IsAlt ↔ A.toBilin'.IsAlt :=
  isAlt_iff.trans (forall_congr' fun v => by rw [toBilin'_apply'])

/-- **Wedderburn's rank reduction.** -/
theorem rank_sub_smul_vecMulVec_add_one [Fintype m] {A : Matrix m n K} {x : n → K} {y : m → K} (h : y ⬝ᵥ A *ᵥ x ≠ 0) :
    (A - (y ⬝ᵥ A *ᵥ x)⁻¹ • vecMulVec (A *ᵥ x) (y ᵥ* A)).rank + 1 = A.rank := by
  generalize hB : (y ⬝ᵥ A *ᵥ x)⁻¹ • vecMulVec (A *ᵥ x) (y ᵥ* A) = B
  have apply (v) : (A - B) *ᵥ v = A *ᵥ v - (y ⬝ᵥ A *ᵥ x)⁻¹ • (y ⬝ᵥ A *ᵥ v) • A *ᵥ x := by
    rw [← hB, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, ← dotProduct_mulVec]
  have lt : LinearMap.ker A.mulVecLin < LinearMap.ker (A - B).mulVecLin := by
    refine lt_of_le_not_ge (fun v (hv : A *ᵥ v = 0) => (apply v).trans (by simp [hv])) fun le => h ?_
    rw [show A *ᵥ x = 0 from le ((apply x).trans (by rw [inv_smul_smul₀ h, sub_self])), dotProduct_zero]
  have := finrank_lt_finrank_of_lt lt
  have := A.rank_add_finrank_ker
  have := (A - B).rank_add_finrank_ker
  have : A.rank ≤ (A - B).rank + B.rank := by simpa only [sub_add_cancel] using rank_add_le (A - B) B
  have : B.rank ≤ 1 := hB ▸ (rank_smul_le _ _).trans (rank_vecMulVec_le _ _)
  omega

/-- A step of Gaussian elimination lowers the rank by exactly one. -/
theorem rank_pivot_add_one [Fintype m] {A B : Matrix m n K} {i : m} {j : n} (h : A i j ≠ 0)
    (hB : ∀ p q, B p q = A p q - A p j * A i q / A i j) : B.rank + 1 = A.rank := by
  classical
  have := @rank_sub_smul_vecMulVec_add_one K m n _ _ _ A (Pi.single j 1) (Pi.single i 1)
  simp only [mulVec_single_one, single_one_dotProduct, single_one_vecMul, col_apply] at this
  refine Eq.trans (congrArg (rank · + 1) (ext fun p q => ?_)) (this h)
  rw [hB, div_eq_inv_mul]
  rfl

/-- Subspaces on which a form of rank `r` vanishes have codimensions that add up to at least `r`. -/
theorem finrank_add_finrank_add_rank_le [Fintype m] {A : Matrix m n K} {S : Submodule K (m → K)} {T : Submodule K (n → K)}
    (h : ∀ u ∈ S, ∀ v ∈ T, u ⬝ᵥ A *ᵥ v = 0) : finrank K S + finrank K T + A.rank ≤ Fintype.card m + Fintype.card n := by
  have := finrank_add_finrank_le_of_le_perp (S := S) (T := T.map A.mulVecLin)
    (map_le_iff_le_comap.2 fun v hv u hu => h u hu v hv)
  have := finrank_map_add_finrank_inf_ker A.mulVecLin T
  have := finrank_mono (inf_le_right : T ⊓ LinearMap.ker A.mulVecLin ≤ _)
  have := A.rank_add_finrank_ker
  omega

/-! ## Alternating forms -/

variable {A B : Matrix n n K}

/-- An alternating matrix has even rank `2k`, and is a sum of `k` wedge products. -/
theorem IsAlt.exists_sum_wedge (h : A.IsAlt) :
    ∃ (k : ℕ) (u v : Fin k → n → K), A.rank = 2 * k ∧ ∀ p q, A p q = ∑ s, (u s p * v s q - v s p * u s q) := by
  induction hr : A.rank using Nat.strong_induction_on generalizing A with | _ r ih => ?_
  subst hr
  by_cases h0 : ∀ i j, A i j = 0
  · exact ⟨0, 0, 0, rank_eq_zero_iff.2 (Matrix.ext h0), h0⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by simpa using h0
  -- Pivot on the entry `(i, j)` and then on `(j, i)`.
  obtain ⟨B, hB⟩ : ∃ B : Matrix n n K, ∀ p q, B p q = A p q - A p j * A i q / A i j := ⟨of fun _ _ => _, fun _ _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Matrix n n K, ∀ p q, C p q = A p q - (A i p * A j q - A j p * A i q) / A i j :=
    ⟨of fun _ _ => _, fun _ _ => rfl⟩
  have hji : B j i = -A i j := by rw [hB, h.diag, zero_mul, zero_div, sub_zero, h.skew]
  have r₁ := rank_pivot_add_one hij hB
  have r₂ := rank_pivot_add_one (B := C) (hji.trans_ne (neg_ne_zero.2 hij)) fun p q => by
    rw [hji, hC, hB, hB, hB, h.diag, h.diag, h.skew j p, h.skew i p, div_neg]
    ring
  obtain ⟨k, u, v, hk, e⟩ := ih C.rank (by omega) (A := C)
    ⟨fun p q => by rw [hC, hC, h.skew p q]; ring, fun p => by rw [hC, h.diag]; ring⟩ rfl
  refine ⟨k + 1, Fin.cons (fun p => A i p / A i j) u, Fin.cons (fun p => A j p) v, by omega, fun p q => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← e, hC]
  ring

theorem IsAlt.even_rank (h : A.IsAlt) : Even A.rank :=
  let ⟨k, _, _, hk, _⟩ := h.exists_sum_wedge
  ⟨k, by omega⟩

/-- An alternating form of rank `2k` is the standard symplectic form in `2k` independent coordinates. -/
theorem IsAlt.exists_symplectic (h : A.IsAlt) {k : ℕ} (hk : A.rank = 2 * k) :
    ∃ M : Matrix (Fin k ⊕ Fin k) n K, M.rank = 2 * k ∧
      A = Mᵀ * (fromBlocks 0 1 (-1) 0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) * M := by
  obtain ⟨k', u, v, hk', e⟩ := h.exists_sum_wedge
  obtain rfl : k = k' := by omega
  suffices ∃ M : Matrix (Fin k ⊕ Fin k) n K, A = Mᵀ * (fromBlocks 0 1 (-1) 0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) * M from
    this.imp fun M hM => ⟨le_antisymm (M.rank_le_card_height.trans_eq (by simp [two_mul]))
      (hk.ge.trans ((congrArg rank hM).trans_le (rank_mul_le_right _ M))), hM⟩
  refine ⟨of (Sum.elim u v), Matrix.ext fun p q => ?_⟩
  simp [e, mul_apply, Fintype.sum_sum_type, one_apply, neg_add_eq_sub]

/-- Alternating matrices of the same rank are congruent. -/
theorem IsAlt.exists_congruent [DecidableEq n] (hA : A.IsAlt) (hB : B.IsAlt) (h : A.rank = B.rank) :
    ∃ Q : (Matrix n n K)ˣ, B = Q.valᵀ * A * Q.val := by
  obtain ⟨k, -, -, hk, -⟩ := hA.exists_sum_wedge
  obtain ⟨M, hM, rfl⟩ := hA.exists_symplectic hk
  obtain ⟨N, hN, rfl⟩ := hB.exists_symplectic (h.symm.trans hk)
  have e : 2 * k = Fintype.card (Fin k ⊕ Fin k) := by simp [two_mul]
  obtain ⟨Q, rfl⟩ := exists_eq_mul_unit_of_rank_eq_height (hM.trans e) (hN.trans e)
  exact ⟨Q, by simp only [transpose_mul, Matrix.mul_assoc]⟩

/-- An alternating form of rank `2k` vanishes on a subspace of codimension `k`. -/
theorem IsAlt.exists_isotropic (h : A.IsAlt) :
    ∃ S : Submodule K (n → K), 2 * finrank K S + A.rank = 2 * Fintype.card n ∧ ∀ x ∈ S, ∀ y ∈ S, x ⬝ᵥ A *ᵥ y = 0 := by
  obtain ⟨k, u, v, hk, e⟩ := h.exists_sum_wedge
  have hA : A = (of u)ᵀ * of v - (of v)ᵀ * of u := Matrix.ext fun p q => (e p q).trans (Finset.sum_sub_distrib ..)
  have iso : ∀ x ∈ LinearMap.ker (of u).mulVecLin, ∀ y ∈ LinearMap.ker (of u).mulVecLin, x ⬝ᵥ A *ᵥ y = 0 := by
    intro x (hx : of u *ᵥ x = 0) y (hy : of u *ᵥ y = 0)
    rw [hA, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hy, mulVec_zero, sub_zero, dotProduct_mulVec, vecMul_transpose,
      hx, zero_dotProduct]
  have := finrank_add_finrank_add_rank_le iso
  have := (of u).rank_add_finrank_ker
  have := (of u).rank_le_card_height.trans_eq (Fintype.card_fin k)
  exact ⟨_, by omega, iso⟩

/-! ## Symmetric forms -/

/-- In characteristic two, a square and a wedge product together make three squares. -/
private theorem square_add_wedges (two : (2 : K) = 0) {d : K} (hd : d ≠ 0) (k : ℕ) (u v : Fin k → m → K) (w : m → K) :
    ∃ z : Fin (2 * k + 1) → m → K, ∀ p q,
      d * (w p * w q) + ∑ s, (u s p * v s q - v s p * u s q) = ∑ s, d * (z s p * z s q) := by
  induction k generalizing w with
  | zero => exact ⟨fun _ => w, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ : ∃ t : m → K, ∀ p, v 0 p = d * t p := ⟨fun p => d⁻¹ * v 0 p, fun p => (mul_inv_cancel_left₀ hd _).symm⟩
    obtain ⟨z, hz⟩ := ih (fun s => u s.succ) (fun s => v s.succ) fun p => w p + u 0 p + t p
    refine ⟨(Fin.cons (fun p => w p + u 0 p) (Fin.cons (fun p => w p + t p) z) : Fin (2 * k + 1 + 1 + 1) → m → K), fun p q => ?_⟩
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := 2 * k + 1 + 1) _).symm
    rw [Fin.sum_univ_succ (n := k), Fin.sum_univ_succ (n := 2 * k + 1), ht, ht]
    change _ = d * ((w p + u 0 p) * (w q + u 0 q)) + (d * ((w p + t p) * (w q + t q)) + ∑ s, d * (z s p * z s q))
    linear_combination hz p q - d * (w p * w q + u 0 p * u 0 q + t p * t q + w p * u 0 q + u 0 p * w q + w p * t q
      + t p * w q + t p * u 0 q) * two

omit [Fintype n] in
theorem IsSymm.eq_zero_of_isAlt (h : A.IsSymm) (two : (2 : K) ≠ 0) (alt : A.IsAlt) : A = 0 :=
  Matrix.ext fun i j => (mul_eq_zero.1 (by linear_combination alt.skew i j - h.apply i j : 2 * A i j = 0)).resolve_left two

/-- **The theorems of Lagrange and Albert**: a symmetric form of rank `r` is a combination of `r` squares, unless it is
alternating and nonzero, which happens only in characteristic two. -/
theorem IsSymm.exists_sum_sq (h : A.IsSymm) (alt : A.IsAlt → A = 0) {r : ℕ} (hr : A.rank = r) :
    ∃ (d : Fin r → K) (u : Fin r → n → K), ∀ p q, A p q = ∑ s, d s * (u s p * u s q) := by
  induction r generalizing A with
  | zero => exact ⟨0, 0, Matrix.ext_iff.2 (rank_eq_zero_iff.1 hr)⟩
  | succ r ih =>
    obtain ⟨x, hx⟩ : ∃ x, x ⬝ᵥ A *ᵥ x ≠ 0 := not_forall.1 fun e => by simp [alt (isAlt_iff.2 e)] at hr
    have step := rank_sub_smul_vecMulVec_add_one hx
    rw [← mulVec_transpose, h.eq, hr, Nat.add_right_cancel_iff] at step
    replace hx := inv_ne_zero hx
    generalize (x ⬝ᵥ A *ᵥ x)⁻¹ = d at step hx
    generalize A *ᵥ x = w at step
    obtain ⟨B, hB, e⟩ : ∃ B : Matrix n n K, B.rank = r ∧ ∀ p q, A p q = d * (w p * w q) + B p q :=
      ⟨_, step, fun p q => (add_sub_cancel _ _).symm⟩
    have symm : B.IsSymm := .ext fun p q => by linear_combination h.apply p q + e p q - e q p
    by_cases good : B.IsAlt → B = 0
    · obtain ⟨c, u, hu⟩ := ih symm good hB
      exact ⟨Fin.cons d c, Fin.cons w u, fun p q => by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, e, hu]⟩
    · obtain ⟨k, u, v, hk, hu⟩ := (Classical.not_imp.1 good).1.exists_sum_wedge
      obtain rfl : r = 2 * k := hB.symm.trans hk
      obtain ⟨z, hz⟩ := square_add_wedges (by_contra fun two => good (symm.eq_zero_of_isAlt two)) hx k u v w
      exact ⟨fun _ => d, z, fun p q => by rw [e, hu, hz]⟩

/-- A symmetric matrix is congruent to a diagonal one, with the same exception. -/
theorem IsSymm.exists_congruent_diagonal [DecidableEq n] (h : A.IsSymm) (alt : A.IsAlt → A = 0) :
    ∃ (Q : (Matrix n n K)ˣ) (d : n → K), A = Q.valᵀ * diagonal d * Q.val := by
  obtain ⟨d, u, e⟩ := h.exists_sum_sq alt rfl
  have card := Fintype.card_fin A.rank
  have hu : (of u).rank = Fintype.card (Fin A.rank) := (rank_le_card_height _).antisymm <| card.trans_le <|
    le_of_eq_of_le (congrArg rank (Matrix.ext fun p q => by simp [e, mul_apply, mul_assoc]))
      (rank_mul_le_right (of fun p s => d s * u s p) (of u))
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (card.trans_le A.rank_le_card_width)
  -- Complete the vectors `u s` to the rows `f s` of an invertible matrix.
  obtain ⟨Q, hQ⟩ := exists_eq_mul_unit_of_rank_eq_height (A := (1 : Matrix n n K).submatrix f id)
    ((rank_le_card_height _).antisymm (card_le_rank_of_det_submatrix_ne_zero id f (by simp))) hu
  have rows (s p) : u s p = Q.val (f s) p := by simpa [mul_apply, one_apply] using congrFun (congrFun hQ s) p
  refine ⟨Q, fun i => ∑ s, if f s = i then d s else 0, Matrix.ext fun p q => ?_⟩
  rw [e, mul_apply]
  simp only [mul_diagonal, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => by simp [rows]; ring

end Matrix
