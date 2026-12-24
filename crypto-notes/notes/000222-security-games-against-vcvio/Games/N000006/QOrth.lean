import Games.N000006.QForm
/-! Every real contraction is close to a corner of a rational orthogonal matrix of twice the size. -/
open Faest Finset Matrix
open scoped InnerProductSpace MatrixOrder
namespace Games.N000006
variable {n d : ℕ}

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Rational (v : Space n) : Prop := ∀ i, v i ∈ (Rat.castHom ℝ).fieldRange

/-- Isometries that keep rational vectors rational come arbitrarily close to `φ`. -/
def Reached (φ : Space n ≃ₗᵢ[ℝ] Space n) : Prop :=
  ∀ δ > 0, ∃ ψ : Space n ≃ₗᵢ[ℝ] Space n, (∀ v, Rational v → Rational (ψ v)) ∧ ∀ v, ‖ψ v - φ v‖ ≤ δ * ‖v‖

theorem Reached.mul {φ φ' : Space n ≃ₗᵢ[ℝ] Space n} (h : Reached φ) (h' : Reached φ') : Reached (φ * φ') := fun δ hδ => by
  obtain ⟨ψ, r, c⟩ := h _ (half_pos hδ)
  obtain ⟨ψ', r', c'⟩ := h' _ (half_pos hδ)
  refine ⟨ψ * ψ', fun v hv => r _ (r' v hv), fun v => (norm_sub_le_norm_sub_add_norm_sub _ (ψ (φ' v)) _).trans ?_⟩
  have a := c (φ' v)
  have b := c' v
  rw [φ'.norm_map] at a
  rw [← ψ.norm_map, map_sub] at b
  exact (add_le_add b a).trans_eq (by ring)

theorem reflect_eq (u v : Space n) : (ℝ ∙ u)ᗮ.reflection v = v - (2 * (‖u‖ ^ 2)⁻¹) • InnerProductSpace.rankOne ℝ u u v := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, InnerProductSpace.rankOne_apply, neg_sub, smul_smul, two_smul, ← add_smul]
  congr 2; simp [div_eq_inv_mul]; ring

theorem reached_reflection (u : Space n) : Reached (ℝ ∙ u)ᗮ.reflection := fun δ hδ => by
  have keeps (u : Space n) (hu : Rational u) (v) (hv : Rational v) : Rational ((ℝ ∙ u)ᗮ.reflection v) := fun i => by
    rw [reflect_eq, InnerProductSpace.rankOne_apply, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
    exact sub_mem (hv i) (mul_mem (mul_mem (ofNat_mem _ 2) (inv_mem (sum_mem fun j _ => pow_mem (hu j) 2)))
      (mul_mem (sum_mem fun j _ => mul_mem (hv j) (hu j)) (hu i)))
  by_cases h : u = 0
  · exact ⟨_, keeps u fun i => h ▸ zero_mem _, fun v => by rw [sub_self, norm_zero]; positivity⟩
  let F (u : Space n) := (2 * (‖u‖ ^ 2)⁻¹) • InnerProductSpace.rankOne ℝ u u
  have cont : ContinuousAt F u := ContinuousAt.smul (continuousAt_const.mul ((continuous_norm.pow 2).continuousAt.inv₀ (by simpa using h)))
    ((InnerProductSpace.rankOne ℝ).continuous.clm_apply continuous_id).continuousAt
  have dense : DenseRange fun q : Fin n → ℚ => (WithLp.toLp 2 fun i => (q i : ℝ) : Space n) :=
    (WithLp.toLp_surjective 2).denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast) (PiLp.continuous_toLp 2 _)
  obtain ⟨q, hq⟩ := dense.mem_nhds (cont (Metric.ball_mem_nhds _ hδ))
  refine ⟨_, keeps (WithLp.toLp 2 fun i => q i) fun i => ⟨q i, rfl⟩, fun v => ?_⟩
  rw [reflect_eq, reflect_eq, sub_sub_sub_cancel_left, norm_sub_rev]
  exact ((F _ - F u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (mem_ball_iff_norm.1 hq).le (norm_nonneg v))

/-- Rational orthogonal maps are dense in the orthogonal ones, since reflections generate these. -/
theorem reached (φ : Space n ≃ₗᵢ[ℝ] Space n) : Reached φ := by
  obtain ⟨l, -, rfl⟩ := φ.reflections_generate_dim
  induction l with
  | nil => exact fun δ hδ => ⟨1, fun _ h => h, fun v => by rw [List.map_nil, List.prod_nil, sub_self, norm_zero]; positivity⟩
  | cons u l ih => exact (reached_reflection u).mul ih

theorem nrm_eq (v : Vec n) : nrm v = ‖(WithLp.toLp 2 v : Space n)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [nrm, sq]

/-- A vector in the first half of a register of twice the size. -/
def up (v : Vec d) : Vec (d + d) := Fin.addCases v fun _ => 0

theorem nrm_up (v : Vec d) : nrm (up v) = nrm v := by simp [nrm, up, Fin.sum_univ_add, -Fin.natAdd_eq_addNat]

theorem exists_dilation (U : Fin d → Fin d → ℝ) (hU : ∀ v, nrm (app U v) ≤ nrm v) :
    ∃ φ : Space (d + d) ≃ₗᵢ[ℝ] Space (d + d), ∀ v i, φ (WithLp.toLp 2 (up v)) (Fin.castAdd d i) = app U v i := by
  have psd : (1 - (of U)ᴴ * of U).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg (isHermitian_one.sub (isHermitian_conjTranspose_mul_self _)) fun v => ?_
    rw [sub_mulVec, dotProduct_sub, one_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_trivial, conjTranspose_eq_transpose_of_trivial, vecMul_transpose]
    exact sub_nonneg.2 (hU v)
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 psd.nonneg
  let col (j : Fin (d + d)) : Space (d + d) :=
    WithLp.toLp 2 (Fin.addCases (motive := fun _ => Vec (d + d)) (fun j => Fin.addCases (U · j) (B · j)) (fun _ => 0) j)
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := Space (d + d)) (ι := Fin (d + d)) (by simp)
    (v := col) (s := Set.range (Fin.castAdd d)) (orthonormal_iff_ite.2 (by
      rintro ⟨_, j, rfl⟩ ⟨_, j', rfl⟩
      have := congrFun (congrFun hB j) j'
      simp [mul_apply, one_apply, sub_eq_iff_eq_add] at this
      simp [col, PiLp.inner_apply, Fin.sum_univ_add, Subtype.ext_iff, this, mul_comm, add_comm, -Fin.natAdd_eq_addNat]))
  refine ⟨b.repr.symm, fun v i => ?_⟩
  rw [← b.sum_repr_symm]
  simp [Fin.sum_univ_add, up, hb _ ⟨_, rfl⟩, col, app, mul_comm, -Fin.natAdd_eq_addNat]

theorem exists_orthogonal (U : Fin d → Fin d → ℝ) (hU : ∀ v, nrm (app U v) ≤ nrm v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Fin (d + d) → Fin (d + d) → ℚ, (∀ ψ, qnorm (applyGate G ψ) = qnorm ψ) ∧
      ∀ v, nrm (fun i => app (fun i w => G i w) (up v) (Fin.castAdd d i) - app U v i) ≤ δ ^ 2 * nrm v := by
  obtain ⟨φ, hφ⟩ := exists_dilation U hU
  obtain ⟨ψ, r, c⟩ := reached φ δ hδ
  choose G hG using fun j => r (EuclideanSpace.single j 1) fun i => by
    rw [PiLp.single_apply]; split
    exacts [one_mem _, zero_mem _]
  have act (v : Vec (d + d)) : WithLp.toLp 2 (app (fun i w => G w i) v) = ψ (WithLp.toLp 2 v) := by
    have : (WithLp.toLp 2 v : Space (d + d)) = ∑ j, v j • EuclideanSpace.single j 1 := by ext i; simp [Pi.single_apply]
    ext i; simp [this, app, ← hG, mul_comm]
  refine ⟨fun i w => G w i, fun x => ?_, fun v => ?_⟩
  · have : nrm (app (fun i w => G w i) (cast x)) = nrm (cast x) := by rw [nrm_eq, act, ψ.norm_map, ← nrm_eq]
    rw [app_cast (fun i w => G w i), nrm_cast, nrm_cast] at this; exact_mod_cast this
  · have h := pow_le_pow_left₀ (norm_nonneg _) (c (WithLp.toLp 2 (up v))) 2
    rw [mul_pow, ← nrm_eq (up v), nrm_up, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add, ← act] at h
    refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans h)
    simp [nrm, hφ, sq]

end Games.N000006
