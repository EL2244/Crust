import PlantedClique.TensorPca.Turns.Definitions
import PlantedClique.Gaussians.SingularValues

/-!
# One turn, as the speaker sees it

The announced subspace contains the speaker's vector. If that vector has a uniform direction, then the law of the basis
is invariant under rotations. So it is a uniform frame, whatever the vector's coordinates in it are, and we may as well
draw the basis first, and then the vector inside its span.
-/

noncomputable section

namespace PlantedClique.Pca

open Filter Matrix MeasureTheory

variable {I J β : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [MeasurableSpace β]
  {v x : I → ℝ} {o : J → ℝ} {R : Matrix I I ℝ}

/-! ## The matrix that spans the subspace -/

omit [Fintype I] in
theorem across_transpose (v : I → ℝ) : (across v)ᵀ = across v := by simp [across]

theorem across_mulVec (v w : I → ℝ) : across v *ᵥ w = w - (v ⬝ᵥ w) • v := by
  rw [across, sub_mulVec, one_mulVec, rankOne_mulVec]

theorem across_mulVec_self (hv : l2Norm v = 1) : across v *ᵥ v = 0 := by
  rw [across_mulVec, dotProduct_self_of_unit hv, one_smul, sub_self]

theorem isProjection_across (hv : l2Norm v = 1) : IsStarProjection (across v) :=
  (isProjection_vecMulVec (v := v) (dotProduct_self_of_unit hv)).one_sub

theorem across_mul_orthonormal {W : Matrix I J ℝ} (hW : Wᵀ * W = 1) (o : J → ℝ) :
    across (W *ᵥ o) * W = W * across o := by
  simp only [across, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, vecMulVec_mul, mul_vecMulVec,
    ← mulVec_transpose, transpose_orthonormal_mulVec hW]

/-- The announced basis gives `v` the coordinates `o`, because the two are a pair of singular vectors. -/
theorem polar_spanning (hv : l2Norm v = 1) (ho : l2Norm o = 1) (G : Matrix I J ℝ) :
    polar (spanning v o G) *ᵥ o = v ∧ (polar (spanning v o G))ᵀ *ᵥ v = o := by
  have := nonempty_of_unit hv
  have pos : 0 < √(Fintype.card I) := by positivity
  have forth : spanning v o G *ᵥ o = √(Fintype.card I) • v := by
    rw [spanning, add_mulVec, ← mulVec_mulVec, across_mulVec_self ho, smul_mulVec, rankOne_mulVec,
      dotProduct_self_of_unit ho, one_smul, mulVec_zero, add_zero]
  have back : (spanning v o G)ᵀ *ᵥ v = √(Fintype.card I) • o := by
    simp only [spanning, transpose_add, transpose_mul, transpose_smul, transpose_vecMulVec, across_transpose,
      add_mulVec, ← mulVec_mulVec, across_mulVec_self hv, smul_mulVec, rankOne_mulVec, dotProduct_self_of_unit hv,
      one_smul, mulVec_zero, add_zero]
  exact ⟨polar_mulVec pos forth back, polar_transpose (spanning v o G) ▸ polar_mulVec pos back forth⟩

theorem spanning_rotation (hR : Rᵀ * R = 1) (v : I → ℝ) (o : J → ℝ) (G : Matrix I J ℝ) :
    spanning (R *ᵥ v) o (R * G) = R * spanning v o G := by
  simp only [spanning, Matrix.mul_add, Matrix.mul_smul, mul_vecMulVec, ← Matrix.mul_assoc, across_mul_orthonormal hR]

/-- The columns are independent with probability 1, since some choice of the noise makes them orthogonal. -/
theorem ae_spanning_orthonormal (tall : Fintype.card J ≤ Fintype.card I) (hv : l2Norm v = 1) (ho : l2Norm o = 1) :
    ∀ᵐ G ∂(gaussianMatrix I J).toMeasure, (polar (spanning v o G))ᵀ * polar (spanning v o G) = 1 := by
  have := nonempty_of_unit hv
  obtain ⟨W, hW, rfl⟩ := exists_orthonormal_mulVec tall (hv.trans ho.symm)
  have fixed : spanning (W *ᵥ o) o (√(Fintype.card I) • W) = √(Fintype.card I) • W := by
    rw [spanning, Matrix.mul_smul, Matrix.smul_mul, across_mul_orthonormal hW, Matrix.mul_assoc,
      (isProjection_across ho).mul_self, ← smul_add, across, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec,
      add_sub_cancel]
  refine ae_polar_orthonormal _ _ _ (√(Fintype.card I) • W) ?_
  rw [← spanning, fixed]
  simp [hW]

/-! ## The announcement -/

theorem gaussianMatrix_map_spanning_rotation (hR : Rᵀ * R = 1) (v : I → ℝ) (o : J → ℝ) :
    ((gaussianMatrix I J).map fun G => polar (spanning (R *ᵥ v) o G))
      = ((gaussianMatrix I J).map fun G => polar (spanning v o G)).map (R * ·) := by
  conv_lhs => rw [← gaussianMatrix_map_rotation hR]
  rw [Random.map_map, Random.map_map]
  simp only [spanning_rotation hR, polar_isometry_mul hR]

/-- Rotating the speaker's vector rotates the announcement. -/
theorem announce_rotation (hR : Rᵀ * R = 1) (x : I → ℝ) : announce J (R *ᵥ x) = (announce J x).map (R * ·) := by
  rw [announce, announce, Random.bind_map]
  simp only [unit_orthonormal_mulVec hR, gaussianMatrix_map_spanning_rotation hR]

/-- With probability 1, the announcement is an orthonormal basis of a subspace that contains the speaker's vector. -/
theorem ae_announce [Nonempty J] (tall : Fintype.card J ≤ Fintype.card I) (nonzero : x ≠ 0) :
    ∀ᵐ U ∂(announce J x).toMeasure, Uᵀ * U = 1 ∧ U *ᵥ Uᵀ *ᵥ x = x := by
  refine Random.ae_bind (ae_sphere.mono fun o ho => ?_)
  rw [Random.ae_map]
  filter_upwards [ae_spanning_orthonormal tall (l2Norm_unit nonzero) ho] with G orthonormal
  obtain ⟨forth, back⟩ := polar_spanning (l2Norm_unit nonzero) ho G
  generalize polar (spanning (unit x) o G) = U at *
  exact ⟨orthonormal, by rw [← l2Norm_smul_unit x, mulVec_smul, mulVec_smul, back, forth]⟩

/-- For a uniform direction `v`, the announcement says nothing about the coordinates `o`. -/
theorem sphere_bind_spanning (tall : Fintype.card J ≤ Fintype.card I) (ho : l2Norm o = 1) :
    ((sphere I).bind fun v => (gaussianMatrix I J).map fun G => polar (spanning v o G)) = frame I J := by
  have : Nonempty I := Fintype.card_pos_iff.1 ((Fintype.card_pos_iff.2 (nonempty_of_unit ho)).trans_le tall)
  refine eq_frame_of_invariant tall (Random.ae_bind (ae_sphere.mono fun v hv => ?_)) fun R hR => ?_
  · rw [Random.ae_map]
    exact ae_spanning_orthonormal tall hv ho
  · conv_rhs => rw [← sphere_map_rotation hR]
    rw [Random.bind_map, Random.map_bind]
    simp only [gaussianMatrix_map_spanning_rotation hR]

/-- A vector of uniform direction and its announcement have the same joint law as a uniform frame and a uniform vector
in its span. This is the paper's "uniform incident pair". -/
theorem shell_bind_announce [Nonempty J] (tall : Fintype.card J ≤ Fintype.card I) {r : ℝ} (pos : 0 < r)
    (f : (I → ℝ) → Matrix I J ℝ → Random β) (hf : Measurable fun p : (I → ℝ) × Matrix I J ℝ => f p.1 p.2) :
    ((shell I r).bind fun x => (announce J x).bind fun U => f x U)
      = (frame I J).bind fun U => (shell J r).bind fun x' => f (U *ᵥ x') U := by
  have : Nonempty I := Fintype.card_pos_iff.1 (Fintype.card_pos.trans_le tall)
  calc _ = (sphere I).bind fun v => (sphere J).bind fun o => (gaussianMatrix I J).bind fun G =>
        f (polar (spanning v o G) *ᵥ r • o) (polar (spanning v o G)) := by
        simp only [shell, announce]
        flatten
        refine Random.bind_congr_ae (ae_sphere.mono fun v hv => Random.bind_congr_ae (ae_sphere.mono fun o ho => ?_))
        simp only [unit_smul_of_unit pos hv, mulVec_smul, (polar_spanning hv ho _).1]
    _ = (sphere J).bind fun o => (frame I J).bind fun U => f (U *ᵥ r • o) U := by
        rw [Random.bind_comm _ _]
        refine Random.bind_congr_ae (ae_sphere.mono fun o ho => ?_)
        rw [← sphere_bind_spanning tall ho]
        flatten
    _ = _ := by
        rw [Random.bind_comm _ _, shell]
        flatten

/-! ## The spanning matrix is well conditioned

This is needed only for the runs in finite precision (Lemma 14.16). -/

/-- The direction `o` is mapped exactly, so the Gram matrix differs from 1 only in the other directions. -/
private theorem gram_spanning (hv : l2Norm v = 1) (ho : l2Norm o = 1) (N : Matrix I J ℝ) :
    (vecMulVec v o + across v * N * across o)ᵀ * (vecMulVec v o + across v * N * across o) - 1
      = across o * (Nᵀ * across v * N - 1) * across o := by
  have apart : (across v * N * across o)ᵀ * vecMulVec v o = 0 := by
    simp only [transpose_mul, across_transpose, mul_vecMulVec, ← mulVec_mulVec, across_mulVec_self hv, mulVec_zero,
      zero_vecMulVec]
  have apart' : (vecMulVec v o)ᵀ * (across v * N * across o) = 0 := by
    rw [← transpose_eq_zero, transpose_mul, transpose_transpose, apart]
  have along : (vecMulVec v o)ᵀ * vecMulVec v o = 1 - across o := by
    rw [transpose_vecMulVec, mul_vecMulVec, rankOne_mulVec, dotProduct_self_of_unit hv, one_smul, across,
      sub_sub_cancel]
  rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, apart, apart', along]
  conv_rhs => rw [← (isProjection_across hv).mul_self]
  simp only [transpose_mul, across_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc,
    (isProjection_across ho).mul_self]
  abel

/-- Projecting the noise changes its Gram matrix only by a term of rank one. -/
theorem nearlyOrthonormal_spanning (hv : l2Norm v = 1) (ho : l2Norm o = 1) {N : Matrix I J ℝ} {ε : ℝ}
    (near : NearlyOrthonormal ε N) :
    NearlyOrthonormal (ε + l2Norm (Nᵀ *ᵥ v) ^ 2) (vecMulVec v o + across v * N * across o) := by
  have short := (isProjection_across ho).opNorm_le_one
  rw [NearlyOrthonormal, gram_spanning hv ho]
  calc _ ≤ (Nᵀ * across v * N - 1).opNorm := (opNorm_mul_le_left _ short).trans (opNorm_mul_le_right short _)
    _ = (Nᵀ * N - 1 - vecMulVec (Nᵀ *ᵥ v) (Nᵀ *ᵥ v)).opNorm := by
        rw [across, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose,
          sub_right_comm]
    _ ≤ (Nᵀ * N - 1).opNorm + (vecMulVec (Nᵀ *ᵥ v) (Nᵀ *ᵥ v)).opNorm := opNorm_sub_le _ _
    _ ≤ ε + l2Norm (Nᵀ *ᵥ v) ^ 2 := add_le_add near (by rw [opNorm_vecMulVec, sq])

/-- So the spanning matrix has nearly orthonormal columns, once it is scaled, except with negligible probability. -/
theorem eventually_spanning_nearlyOrthonormal {ε : ℝ} (pos : 0 < ε) (C : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ (t : ℕ) (v : Vec n (t + 1)) (o : Vec n t), l2Norm v = 1 → l2Norm o = 1 →
      ((gaussianMatrix _ _).pr fun G => ¬NearlyOrthonormal ε ((√((n : ℝ) ^ (t + 1)))⁻¹ • spanning v o G))
        ≤ 1 / (n : ℝ) ^ C := by
  have estimates : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 1 / (n : ℝ) ^ (C + 1) + 1 / (n : ℝ) ^ (C + 1) ≤ 1 / (n : ℝ) ^ C := by growth
  filter_upwards [estimates, eventually_nearlyOrthonormal (half_pos pos) (C + 1),
    eventually_image_short (Real.sqrt_pos.2 (half_pos pos)) (C + 1)] with n ⟨hn, small⟩ columns short t v o hv ho
  have := nonempty_of_unit ho
  have root : 0 < √((n : ℝ) ^ (t + 1)) := by positivity
  have tall : n * Fintype.card (Fin (n ^ t)) ≤ Fintype.card (Fin (n ^ (t + 1))) := by simp [pow_succ']
  let N (G : Basis n t) : Basis n t := (√(Fintype.card (Fin (n ^ (t + 1)))))⁻¹ • G
  have scaled (G : Basis n t) :
      (√((n : ℝ) ^ (t + 1)))⁻¹ • spanning v o G = vecMulVec v o + across v * N G * across o := by
    simp only [N, spanning, Fintype.card_fin, Nat.cast_pow, smul_add, inv_smul_smul₀ root.ne', Matrix.mul_smul,
      Matrix.smul_mul]
  -- It fails only if the scaled noise is badly conditioned, or is not nearly orthogonal to `v`.
  calc _ ≤ (gaussianMatrix _ _).pr fun G => ¬NearlyOrthonormal (ε / 2) (N G) ∨ √(ε / 2) < l2Norm ((N G)ᵀ *ᵥ v) := by
        refine Random.pr_mono _ fun G bad => ?_
        contrapose! bad
        rw [Real.le_sqrt (l2Norm_nonneg _) (half_pos pos).le] at bad
        rw [scaled]
        exact (nearlyOrthonormal_spanning hv ho bad.1).mono (by linarith [bad.2])
    _ ≤ _ := by grw [Random.pr_or_le, columns _ _ (tall.trans (by omega)), short _ _ tall v hv.le, small]

end PlantedClique.Pca
