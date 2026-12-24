import Shared.LinearAlgebra.Definitions.Spectral

/-! # Orthonormal families

Over `ℝ` or `ℂ`, an orthonormal family is recorded as the columns of a matrix `U` with `Uᴴ * U = 1`. Such families are
built one vector at a time: a partial family extends to a unitary matrix, and every subspace has an orthonormal basis. -/

noncomputable section

open scoped ComplexOrder

namespace Matrix

variable {𝕜 n ι : Type*} [RCLike 𝕜] [Fintype n]

/-- A nonzero vector has a multiple of length one. -/
theorem exists_smul_star_dotProduct_self_eq_one {v : n → 𝕜} (hv : v ≠ 0) :
    ∃ c : 𝕜, star (c • v) ⬝ᵥ (c • v) = 1 := by
  obtain ⟨r, hr, e⟩ := RCLike.pos_iff_exists_ofReal.1 (dotProduct_star_self_pos_iff.2 hv)
  refine ⟨(((√r)⁻¹ : ℝ) : 𝕜), ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, ← e, RCLike.star_def, RCLike.conj_ofReal, smul_eq_mul, smul_eq_mul,
    ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hr.le, inv_mul_cancel₀ hr.ne',
    RCLike.ofReal_one]

/-- A subspace of dimension more than `k` has a unit vector orthogonal to any `k` given vectors. -/
theorem exists_unit_mem_orthogonal (V : Submodule 𝕜 (n → 𝕜)) (s : Finset ι) (w : ι → n → 𝕜)
    (h : s.card < Module.finrank 𝕜 V) : ∃ u ∈ V, star u ⬝ᵥ u = 1 ∧ ∀ i ∈ s, star (w i) ⬝ᵥ u = 0 := by
  let M : Matrix s n 𝕜 := of fun i => star (w i)
  have hk : LinearMap.ker (M.mulVecLin.comp V.subtype) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
  obtain ⟨u, hu, h0⟩ := (Submodule.ne_bot_iff _).1 hk
  obtain ⟨c, hc⟩ := exists_smul_star_dotProduct_self_eq_one (v := (u : n → 𝕜)) fun e => h0 (Subtype.ext e)
  refine ⟨c • u, V.smul_mem c u.2, hc, fun i hi => ?_⟩
  have : star (w i) ⬝ᵥ (u : n → 𝕜) = 0 := congrFun (LinearMap.mem_ker.1 hu) ⟨i, hi⟩
  rw [dotProduct_smul, this, smul_zero]

variable [DecidableEq ι]

/-- `Uᴴ * U = 1` says that the columns of `U` are orthonormal. -/
theorem conjTranspose_mul_self_eq_one_iff_cols {U : Matrix n ι 𝕜} :
    Uᴴ * U = 1 ↔ ∀ i j, star (Uᵀ i) ⬝ᵥ Uᵀ j = if i = j then 1 else 0 :=
  Matrix.ext_iff.symm

theorem conjTranspose_mul_self_eq_one_iff_orthonormal {U : Matrix n ι 𝕜} :
    Uᴴ * U = 1 ↔ Orthonormal 𝕜 fun i => WithLp.toLp 2 (Uᵀ i) := by
  simp only [conjTranspose_mul_self_eq_one_iff_cols, orthonormal_iff_ite, EuclideanSpace.inner_toLp_toLp,
    dotProduct_comm (star _)]

variable [Fintype ι]

/-- An orthonormal family whose `i`-th vector has the property `P i` exists if any partial one can be continued by one
vector. The construction starts from the vectors `v i` for `i ∈ s`. -/
theorem exists_orthonormal_of_step (P : ι → (n → 𝕜) → Prop) (s : Finset ι) (v : ι → n → 𝕜)
    (hv : ∀ i ∈ s, ∀ j ∈ s, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) (hP : ∀ i ∈ s, P i (v i))
    (step : ∀ (t : Finset ι) (w : ι → n → 𝕜), s ⊆ t → (∀ i ∈ t, P i (w i)) → ∀ j ∉ t,
      ∃ u, P j u ∧ star u ⬝ᵥ u = 1 ∧ ∀ i ∈ t, star (w i) ⬝ᵥ u = 0) :
    ∃ U : Matrix n ι 𝕜, Uᴴ * U = 1 ∧ ∀ i, P i (Uᵀ i) := by
  have key (t : Finset ι) : ∃ w : ι → n → 𝕜,
      (∀ i ∈ t ∪ s, ∀ j ∈ t ∪ s, star (w i) ⬝ᵥ w j = if i = j then 1 else 0) ∧ ∀ i ∈ t ∪ s, P i (w i) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.empty_union]; exact ⟨v, hv, hP⟩
    | insert k t _ ih =>
      obtain ⟨w, hw, hPw⟩ := ih
      rw [Finset.insert_union]
      by_cases hk : k ∈ t ∪ s
      · rw [Finset.insert_eq_of_mem hk]; exact ⟨w, hw, hPw⟩
      obtain ⟨u, hPu, hu, ho⟩ := step (t ∪ s) w Finset.subset_union_right hPw k hk
      have mem {i} (hi : i ∈ insert k (t ∪ s)) (h : i ≠ k) : i ∈ t ∪ s := (Finset.mem_insert.1 hi).resolve_left h
      refine ⟨fun i => if i = k then u else w i, fun i hi j hj => ?_, fun i hi => ?_⟩ <;> dsimp only
      · by_cases h₁ : i = k <;> by_cases h₂ : j = k
        · rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (h₁.trans h₂.symm), hu]
        · rw [ite_eq_left h₁, ite_eq_right h₂, ite_eq_right (h₁ ▸ Ne.symm h₂), star_dotProduct, ho j (mem hj h₂), star_zero]
        · rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_right (h₂ ▸ h₁), ho i (mem hi h₁)]
        · rw [ite_eq_right h₁, ite_eq_right h₂, hw i (mem hi h₁) j (mem hj h₂)]
      · by_cases h : i = k
        · rwa [ite_eq_left h, h]
        · rw [ite_eq_right h]; exact hPw i (mem hi h)
  obtain ⟨w, hw, hPw⟩ := key Finset.univ
  have all (i : ι) : i ∈ Finset.univ ∪ s := Finset.mem_union_left _ (Finset.mem_univ i)
  exact ⟨(of w)ᵀ, conjTranspose_mul_self_eq_one_iff_cols.2 fun i j => hw i (all i) j (all j), fun i => hPw i (all i)⟩

/-- An orthonormal family extends to a longer one, as long as the dimension allows. -/
theorem exists_isometry_extension (hι : Fintype.card ι ≤ Fintype.card n) (s : Finset ι) (v : ι → n → 𝕜)
    (hv : ∀ i ∈ s, ∀ j ∈ s, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) :
    ∃ U : Matrix n ι 𝕜, Uᴴ * U = 1 ∧ ∀ i ∈ s, Uᵀ i = v i := by
  refine exists_orthonormal_of_step (fun i u => i ∈ s → u = v i) s v hv (fun _ _ _ => rfl) fun t w hst _ j hj => ?_
  obtain ⟨u, -, hu⟩ := exists_unit_mem_orthogonal ⊤ t w (by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card]
    exact (Finset.card_lt_univ_of_notMem hj).trans_le hι)
  exact ⟨u, fun h => (hj (hst h)).elim, hu⟩

/-- Orthonormal vectors `v i`, for `i ∈ s`, are columns of a unitary matrix. -/
theorem exists_unitary_extension [DecidableEq n] (s : Finset n) (v : n → n → 𝕜)
    (hv : ∀ i ∈ s, ∀ j ∈ s, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) :
    ∃ U ∈ unitaryGroup n 𝕜, ∀ i ∈ s, Uᵀ i = v i :=
  (exists_isometry_extension le_rfl s v hv).imp fun _ h => ⟨mem_unitaryGroup_iff'.2 h.1, h.2⟩

/-- A unit vector is a column of a unitary matrix. -/
theorem exists_unitary_col_eq [DecidableEq n] {v : n → 𝕜} (hv : star v ⬝ᵥ v = 1) (i : n) :
    ∃ U ∈ unitaryGroup n 𝕜, Uᵀ i = v := by
  obtain ⟨U, hU, h⟩ := exists_unitary_extension {i} (fun _ => v) fun a ha b hb => by
    rw [ite_eq_left ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm), hv]
  exact ⟨U, hU, h i (Finset.mem_singleton_self i)⟩

/-- The columns of an isometry are columns of a unitary matrix, in any prescribed positions. -/
theorem exists_unitary_submatrix_eq [DecidableEq n] {V : Matrix n ι 𝕜} (hV : Vᴴ * V = 1) {e : ι → n}
    (he : e.Injective) : ∃ U ∈ unitaryGroup n 𝕜, U.submatrix id e = V := by
  obtain ⟨U, hU, h⟩ := exists_unitary_extension (Finset.univ.image e) (Function.extend e (fun i => Vᵀ i) 0) (by
    intro a ha b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    simp only [he.extend_apply, he.eq_iff]
    exact conjTranspose_mul_self_eq_one_iff_cols.1 hV i j)
  refine ⟨U, hU, Matrix.ext fun a i => ?_⟩
  have := h (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i))
  rw [he.extend_apply] at this
  exact congrFun this a

/-- Every subspace has an orthonormal basis: it is the column space of an isometry. -/
theorem exists_isometry_range_eq (V : Submodule 𝕜 (n → 𝕜)) (hι : Fintype.card ι = Module.finrank 𝕜 V) :
    ∃ U : Matrix n ι 𝕜, Uᴴ * U = 1 ∧ LinearMap.range U.mulVecLin = V := by
  obtain ⟨U, hU, hm⟩ := exists_orthonormal_of_step (fun (_ : ι) u => u ∈ V) ∅ 0 (by simp) (by simp)
    fun t w _ _ j hj => exists_unit_mem_orthogonal V t w ((Finset.card_lt_univ_of_notMem hj).trans_le hι.le)
  have inj : Function.Injective U.mulVecLin := fun x y (h : U *ᵥ x = U *ᵥ y) => by
    simpa only [mulVec_mulVec, hU, one_mulVec] using congrArg (Uᴴ *ᵥ ·) h
  refine ⟨U, hU, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    have : U.mulVecLin x = ∑ i, x i • Uᵀ i := by
      ext a
      simp only [mulVecLin_apply, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul,
        mul_comm]
    exact this ▸ V.sum_mem fun i _ => V.smul_mem _ (hm i)
  · rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fintype_fun_eq_card, hι]

end Matrix
