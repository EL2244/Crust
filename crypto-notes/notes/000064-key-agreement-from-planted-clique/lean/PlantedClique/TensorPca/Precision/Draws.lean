import PlantedClique.TensorPca.Precision.Errors

/-!
# The coins of the two runs

The run in finite precision draws roundings of the Gaussians and unit vectors that the exact run draws. This goes wrong
only if a Gaussian is huge, or if a vector is tiny before it is normalized.
-/

noncomputable section

namespace PlantedClique.Pca

open Matrix MeasureTheory Real

variable {I J : Type} [Fintype I] [Fintype J] {Λ η : ℝ} {L S : ℕ}

/-! ## What can go wrong -/

/-- Gaussians are rarely huge. -/
theorem pr_gaussian_huge (large : 24 ≤ Λ) (few : Fintype.card I ≤ Λ * Λ) :
    ((gaussian I).pr fun g => ∃ i, Λ ≤ |g i|) ≤ Λ⁻¹ := by
  have linear : Λ ≤ exp Λ := by linarith [add_one_le_exp Λ]
  calc _ ≤ Λ * Λ * exp (-((3 : ℕ) * Λ)) :=
        (stdGaussian_exists_abs_ge_le (by linarith)).trans (by gcongr; push_cast; nlinarith only [large])
    _ ≤ Λ * Λ * (Λ ^ 3)⁻¹ := by rw [Real.exp_neg, exp_nat_mul]; gcongr
    _ = _ := by field_simp

/-- They are rarely tiny either. -/
theorem pr_gaussian_tiny {a : I → ℝ} (ha : l2Norm a = 1) (nonneg : 0 ≤ η) :
    ((gaussian I).pr fun g => |a ⬝ᵥ g| ≤ η) ≤ η := by
  have marginal := gaussian_marginal a
  simp only [ha, one_mul, Measure.map_id'] at marginal
  calc _ = ((gaussian I).map (a ⬝ᵥ ·)).pr (|·| ≤ η) := (Random.pr_map _).symm
    _ = stdNormal.real (Set.Icc (-η) η) := by simp only [Random.pr, marginal, abs_le, Set.Icc]
    _ ≤ |η - -η| / √(2 * π) :=
        (stdNormal_real_Icc (by linarith)).trans_le (le_of_abs_le (abs_normalCDF_sub_le _ _))
    _ ≤ |η - -η| / 2 := by grw [← two_le_sqrt_two_pi]
    _ = η := by rw [abs_of_nonneg (by linarith)]; ring

/-- A uniform unit vector is rarely almost orthogonal to a given one. -/
theorem pr_sphere_tiny (large : 24 ≤ Λ) (few : Fintype.card I ≤ Λ) {a : I → ℝ} (ha : l2Norm a = 1) :
    ((sphere I).pr fun x => |a ⬝ᵥ x| < (Λ ^ 3)⁻¹) ≤ Λ⁻¹ + Λ⁻¹ := by
  rw [sphere_eq, Random.pr_map _]
  -- It is the direction of a Gaussian vector `g`, which would have a huge entry or a tiny component along `a`.
  refine le_trans (Random.pr_mono _ fun g tiny => ?_) <| (Random.pr_or_le _ _ _).trans <|
    add_le_add (pr_gaussian_huge large (by nlinarith only [large, few])) (pr_gaussian_tiny ha (by positivity))
  refine or_iff_not_imp_left.2 fun bounded => ?_
  have entry (i : I) : ‖g i‖ ≤ Λ := le_of_not_ge (not_exists.1 bounded i)
  have short : l2Norm g ≤ Λ * Λ := by
    grw [l2Norm_le_sum_norm, entry, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, few]
  calc |a ⬝ᵥ g| = l2Norm g * |a ⬝ᵥ unit g| := by
        conv_lhs => rw [← l2Norm_smul_unit g, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg (l2Norm_nonneg g)]
    _ ≤ Λ * Λ * (Λ ^ 3)⁻¹ := by gcongr
    _ = _ := by field_simp

/-! ## The couplings -/

/-- Gaussians are near their roundings, unless one of them is out of range. -/
theorem coupled_gaussian (large : 24 ≤ Λ) (few : Fintype.card I ≤ Λ * Λ) (fine : L ≤ S) :
    Coupled Λ⁻¹ (fun g d => ∀ i, Near Λ L 2 (g i) (entries d i)) (gaussian I) (roundedGaussian S I) := by
  refine ((Coupled.mixture (gaussian I) (K := rounded S)).and (good := fun g => ¬∃ i, Λ ≤ |g i|)
    (by simpa only [not_not] using pr_gaussian_huge large few)).mono (zero_add _).le ?_
  exact fun g d ⟨mem, bounded⟩ i => (Near.refl (not_le.1 (not_exists.1 bounded i)).le).rounded mem fine

/-- The same for a matrix. -/
theorem coupled_gaussianMatrix (large : 24 ≤ Λ) (rows : Fintype.card I ≤ Λ) (columns : Fintype.card J ≤ Λ)
    (fine : L ≤ S) :
    Coupled Λ⁻¹ (fun G d => NearMatrix Λ L 2 G (mat (entries d))) (gaussianMatrix I J) (roundedGaussian S (I × J)) :=
  (coupled_gaussian large (by rw [Fintype.card_prod, Nat.cast_mul]; gcongr) fine).map (g := fun d => d)
    fun _ _ near => ⟨rows, columns, fun i j => near (i, j)⟩

/-- Both runs find a unit vector by normalizing a Gaussian vector, which is rarely short. -/
theorem coupled_sphere [Nonempty I] (large : 24 ≤ Λ) (few : Fintype.card I ≤ Λ) (fine : L ≤ S) :
    Coupled (Λ⁻¹ + Λ⁻¹) (fun x d => l2Norm x = 1 ∧ NearVector Λ L 10 x (entries d))
      (sphere I) (Rounded.sphere S I) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  have long : ((gaussian I).pr fun g => ¬Λ⁻¹ ≤ l2Norm g) ≤ Λ⁻¹ :=
    le_trans (Random.pr_mono _ fun g short => by simpa using (abs_apply_le_l2Norm g i).trans (not_le.1 short).le)
      (pr_gaussian_tiny (a := Pi.single i 1) (by simp) (by positivity))
  rw [sphere_eq]
  exact ((coupled_gaussian large (by nlinarith only [large, few]) fine).and long).map_bind fun g d ⟨near, long⟩ x mem =>
    ⟨l2Norm_unit (l2Norm_pos.1 (lt_of_lt_of_le (by positivity) long)),
      (NearVector.unit ⟨few, near⟩ long fine).rounded mem fine⟩

end PlantedClique.Pca
