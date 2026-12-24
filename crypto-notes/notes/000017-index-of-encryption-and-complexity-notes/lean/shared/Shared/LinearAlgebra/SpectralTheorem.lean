import Shared.LinearAlgebra.Orthonormal

/-! # The spectral theorem

Mathlib proves that a Hermitian matrix over `ℝ` or `ℂ` is `U D Uᴴ`, with `U` unitary and `D` real and diagonal. It
follows that every invariant subspace contains an eigenvector, and so that commuting Hermitian matrices share `U`. -/

noncomputable section

open scoped ComplexOrder
open RCLike (re im)

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] {A B U : Matrix n n 𝕜}

theorem IsHermitian.real_smul (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := hA.smul (star_trivial c)

variable [Fintype n]

/-! ## The form of a Hermitian matrix -/

theorem IsHermitian.star_mulVec_dotProduct (hA : A.IsHermitian) (u v : n → 𝕜) :
    star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ A *ᵥ v := by
  rw [star_mulVec, hA.eq, dotProduct_mulVec]

theorem IsHermitian.star_dotProduct_mulVec (hA : A.IsHermitian) (u v : n → 𝕜) :
    star (star u ⬝ᵥ A *ᵥ v) = star v ⬝ᵥ A *ᵥ u := by
  rw [← star_dotProduct, hA.star_mulVec_dotProduct]

theorem IsHermitian.ofReal_re_dotProduct_mulVec (hA : A.IsHermitian) (v : n → 𝕜) :
    (re (star v ⬝ᵥ A *ᵥ v) : 𝕜) = star v ⬝ᵥ A *ᵥ v :=
  RCLike.conj_eq_iff_re.1 (hA.star_dotProduct_mulVec v v)

theorem PosSemidef.of_re_dotProduct_nonneg (hA : A.IsHermitian) (h : ∀ v, 0 ≤ re (star v ⬝ᵥ A *ᵥ v)) :
    A.PosSemidef :=
  .of_dotProduct_mulVec_nonneg hA fun v => RCLike.nonneg_iff.2 ⟨h v, hA.im_star_dotProduct_mulVec_self v⟩

theorem PosDef.of_re_dotProduct_pos (hA : A.IsHermitian) (h : ∀ v, v ≠ 0 → 0 < re (star v ⬝ᵥ A *ᵥ v)) : A.PosDef :=
  .of_dotProduct_mulVec_pos hA fun v hv => RCLike.pos_iff.2 ⟨h v hv, hA.im_star_dotProduct_mulVec_self v⟩

theorem star_dotProduct_self_eq_ofReal_sum (v : n → 𝕜) : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_sum, RCLike.ofReal_pow]

variable [DecidableEq n]

theorem re_dotProduct_smul_one_mulVec (c : ℝ) (v : n → 𝕜) :
    re (star v ⬝ᵥ (c • (1 : Matrix n n 𝕜)) *ᵥ v) = c * ∑ i, ‖v i‖ ^ 2 := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, RCLike.smul_re, star_dotProduct_self_eq_ofReal_sum, RCLike.ofReal_re]

theorem IsHermitian.posSemidef_smul_one_sub_iff (hA : A.IsHermitian) {c : ℝ} :
    (c • 1 - A).PosSemidef ↔ ∀ v, re (star v ⬝ᵥ A *ᵥ v) ≤ c * ∑ i, ‖v i‖ ^ 2 := by
  have e (v : n → 𝕜) : 0 ≤ re (star v ⬝ᵥ (c • 1 - A) *ᵥ v) ↔ re (star v ⬝ᵥ A *ᵥ v) ≤ c * ∑ i, ‖v i‖ ^ 2 := by
    rw [sub_mulVec, dotProduct_sub, map_sub, re_dotProduct_smul_one_mulVec, sub_nonneg]
  exact ⟨fun h v => (e v).1 (h.re_dotProduct_nonneg v),
    fun h => .of_re_dotProduct_nonneg ((isHermitian_one.real_smul c).sub hA) fun v => (e v).2 (h v)⟩

/-! ## Eigenvectors -/

/-- **The spectral theorem**: `hA.eigenvectors` and `hA.eigenvalues` diagonalize the Hermitian matrix `A`. -/
theorem IsHermitian.isDiagonalization (hA : A.IsHermitian) : A.IsDiagonalization hA.eigenvectors hA.eigenvalues :=
  ⟨hA.eigenvectorUnitary.2, hA.spectral_theorem⟩

theorem IsHermitian.eigenvectors_mem_unitaryGroup (hA : A.IsHermitian) : hA.eigenvectors ∈ unitaryGroup n 𝕜 :=
  hA.isDiagonalization.1

theorem IsHermitian.mulVec_eigenvectors (hA : A.IsHermitian) (i : n) :
    A *ᵥ hA.eigenvectorsᵀ i = hA.eigenvalues i • hA.eigenvectorsᵀ i := hA.mulVec_eigenvectorBasis i

private theorem exists_eigenvector [Nonempty n] (hA : A.IsHermitian) :
    ∃ (c : ℝ) (v : n → 𝕜), v ≠ 0 ∧ A *ᵥ v = c • v :=
  have ⟨i⟩ := ‹Nonempty n›
  ⟨_, _, by simpa using hA.eigenvectorBasis.orthonormal.ne_zero i, hA.mulVec_eigenvectorBasis i⟩

/-- A nonzero subspace that a Hermitian matrix maps into itself contains an eigenvector. -/
theorem IsHermitian.exists_eigenvector_mem (hA : A.IsHermitian) {V : Submodule 𝕜 (n → 𝕜)} (hV : V ≠ ⊥)
    (hinv : ∀ v ∈ V, A *ᵥ v ∈ V) : ∃ (c : ℝ), ∃ v ∈ V, v ≠ 0 ∧ A *ᵥ v = c • v := by
  obtain ⟨W, hW, hr⟩ := exists_isometry_range_eq V (Fintype.card_fin _)
  have : Nonempty (Fin (Module.finrank 𝕜 V)) := ⟨0, Nat.pos_of_ne_zero fun h => hV (Submodule.finrank_eq_zero.1 h)⟩
  obtain ⟨c, x, hx, e⟩ := exists_eigenvector (isHermitian_conjTranspose_mul_mul W hA)
  have back (y) : Wᴴ *ᵥ W *ᵥ y = y := by rw [mulVec_mulVec, hW, one_mulVec]
  have hm : W *ᵥ x ∈ V := hr.le ⟨x, rfl⟩
  obtain ⟨y, (hy : W *ᵥ y = _)⟩ := hr.ge (hinv _ hm)
  refine ⟨c, W *ᵥ x, hm, fun h => hx (by rw [← back x, h, mulVec_zero]), ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← hy, back] at e
  rw [← hy, e, mulVec_smul]

/-- A nonzero subspace that commuting Hermitian matrices map into itself contains a common eigenvector. -/
theorem exists_common_eigenvector_mem {κ : Type*} {A : κ → Matrix n n 𝕜} (hA : ∀ k, (A k).IsHermitian)
    (hc : ∀ k l, A k * A l = A l * A k) {V : Submodule 𝕜 (n → 𝕜)} (hV : V ≠ ⊥) (hinv : ∀ k, ∀ v ∈ V, A k *ᵥ v ∈ V) :
    ∃ v ∈ V, v ≠ 0 ∧ ∀ k, ∃ c : ℝ, A k *ᵥ v = c • v := by
  induction hd : Module.finrank 𝕜 V using Nat.strong_induction_on generalizing V with
  | _ d ih =>
  by_cases hall : ∀ k, ∃ c : ℝ, ∀ v ∈ V, A k *ᵥ v = c • v
  · obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff _).1 hV
    exact ⟨v, hv, h0, fun k => (hall k).imp fun _ h => h v hv⟩
  obtain ⟨k, hk⟩ := not_forall.1 hall
  obtain ⟨c, u, hu, h0, e⟩ := (hA k).exists_eigenvector_mem hV (hinv k)
  let E := V ⊓ LinearMap.ker (A k - c • 1).mulVecLin
  have mem (v) : v ∈ E ↔ v ∈ V ∧ A k *ᵥ v = c • v := by
    rw [Submodule.mem_inf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  have hlt : E < V := lt_of_le_of_ne inf_le_left fun h => hk ⟨c, fun v hv => ((mem v).1 (h.ge hv)).2⟩
  obtain ⟨v, hv, h⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt hlt) (V := E)
    ((Submodule.ne_bot_iff _).2 ⟨u, (mem u).2 ⟨hu, e⟩, h0⟩)
    (fun l v hv => (mem _).2 ⟨hinv l v ((mem v).1 hv).1, by
      rw [mulVec_mulVec, hc, ← mulVec_mulVec, ((mem v).1 hv).2, mulVec_smul]⟩) rfl
  exact ⟨v, hlt.le hv, h⟩

/-- A unitary matrix whose columns are eigenvectors gives a diagonalization. -/
theorem IsDiagonalization.of_cols {d : n → ℝ} (hU : Uᴴ * U = 1) (h : ∀ i, A *ᵥ Uᵀ i = d i • Uᵀ i) :
    A.IsDiagonalization U d := by
  have e : A * U = U * diagonal fun i => (d i : 𝕜) := Matrix.ext fun a i => by
    rw [mul_diagonal, mul_comm (U a i), ← RCLike.real_smul_eq_coe_mul]
    exact congrFun (h i) a
  exact ⟨mem_unitaryGroup_iff'.2 hU, by rw [← e, Matrix.mul_assoc, mul_eq_one_comm.1 hU, Matrix.mul_one]⟩

/-- Commuting Hermitian matrices are diagonalized by one unitary matrix. -/
theorem exists_simultaneous_diagonalization {κ : Type*} {A : κ → Matrix n n 𝕜} (hA : ∀ k, (A k).IsHermitian)
    (hc : ∀ k l, A k * A l = A l * A k) :
    ∃ U ∈ unitaryGroup n 𝕜, ∃ d : κ → n → ℝ, ∀ k, (A k).IsDiagonalization U (d k) := by
  obtain ⟨U, hU, h⟩ := exists_orthonormal_of_step (fun (_ : n) u => ∀ k, ∃ c : ℝ, A k *ᵥ u = c • u) ∅ 0 (by simp)
    (by simp) fun t w _ hw j hj => by
      let V := LinearMap.ker (of fun i : t => star (w i)).mulVecLin
      have mem (v) : v ∈ V ↔ ∀ i ∈ t, star (w i) ⬝ᵥ v = 0 :=
        ⟨fun h i hi => congrFun (LinearMap.mem_ker.1 h) ⟨i, hi⟩, fun h => LinearMap.mem_ker.2 (funext fun i => h i i.2)⟩
      obtain ⟨u, -, hu, ho⟩ := exists_unit_mem_orthogonal ⊤ t w (by
        rw [finrank_top, Module.finrank_fintype_fun_eq_card]; exact Finset.card_lt_univ_of_notMem hj)
      obtain ⟨v, hv, h0, he⟩ := exists_common_eigenvector_mem hA hc (V := V)
        ((Submodule.ne_bot_iff _).2 ⟨u, (mem u).2 ho, by rintro rfl; simp at hu⟩)
        fun k v hv => (mem _).2 fun i hi => by
          obtain ⟨c, e⟩ := hw i hi k
          rw [← (hA k).star_mulVec_dotProduct, e, star_smul, smul_dotProduct, (mem v).1 hv i hi, smul_zero]
      obtain ⟨a, ha⟩ := exists_smul_star_dotProduct_self_eq_one h0
      exact ⟨a • v, fun k => (he k).imp fun c e => by rw [mulVec_smul, e, smul_comm], ha, (mem _).1 (V.smul_mem a hv)⟩
  choose d hd using h
  exact ⟨U, mem_unitaryGroup_iff'.2 hU, fun k i => d i k, fun k => .of_cols hU fun i => hd i k⟩

end Matrix
