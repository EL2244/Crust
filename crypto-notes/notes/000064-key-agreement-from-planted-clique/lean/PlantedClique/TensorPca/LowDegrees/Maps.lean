import PlantedClique.Gaussians.Mixture
import PlantedClique.TensorPca.LowDegrees.Ratios
import PlantedClique.TensorPca.Tame

/-!
# Making a tame vector from a spike of unknown strength

A tame vector is the image of a spike under a random linear map. If the strength of the spike is not known, the
reduction guesses it on a grid, which costs a polynomial factor in probability. We also round the map, so that it takes
only finitely many values.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Finset Matrix MeasureTheory

variable {I J : Type} [Fintype I] [Fintype J] {n j : ℕ} {ε Λ L : ℝ}

open Metric in
/-- The points of a compact set can be rounded measurably to finitely many of them: take the nearest point of a net. -/
private theorem exists_rounding {X : Type} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {K : Set X} (compact : IsCompact K) (nonempty : K.Nonempty) (pos : 0 < ε) :
    ∃ round : SimpleFunc X X, (∀ x, round x ∈ K) ∧ ∀ x ∈ K, dist x (round x) ≤ ε := by
  have := nonempty.to_subtype
  have := compact.isSeparable.separableSpace
  obtain ⟨net, dense⟩ := TopologicalSpace.exists_dense_seq K
  obtain ⟨s, covers⟩ := compact.elim_finite_subcover (fun k => ball (net k).val ε) (fun _ => isOpen_ball)
    fun x mem => Set.mem_iUnion.2 (dense.exists_dist_lt ⟨x, mem⟩ pos)
  refine ⟨.nearestPt (net ·) (s.sup id), fun _ => (net _).prop, fun x mem => ?_⟩
  obtain ⟨k, used, near⟩ := Set.mem_iUnion₂.1 (covers mem)
  rw [dist_comm, ← edist_le_ofReal pos.le]
  exact (SimpleFunc.edist_nearestPt_le _ x (le_sup used)).trans ((edist_le_ofReal pos.le).2 (mem_ball'.1 near).le)

open scoped Matrix.Norms.L2Operator in
/-- A random matrix `A` can be rounded, by at most `ε`, to one that takes finitely many values. We say so by comparing
means: if `φ` at a matrix is at most `ψ` at every nearby one, then the mean of `φ` is at most that of `ψ` after
rounding. -/
theorem exists_finite_law {A : Random (Matrix I J ℝ)} (small : ∀ᵐ a ∂A.toMeasure, a.opNorm ≤ 1) (pos : 0 < ε) :
    ∃ M : Law (Matrix I J ℝ), (∀ a ∈ M.support, a.opNorm ≤ 1) ∧ ∀ φ ψ : Matrix I J ℝ → ℝ, (∀ a, 0 ≤ φ a) →
      (∀ a a', (a - a').opNorm ≤ ε → φ a ≤ ψ a') → A.ex φ ≤ M.ex ψ := by
  classical
  obtain ⟨round, bounded, near⟩ := exists_rounding (isCompact_closedBall (0 : Matrix I J ℝ) 1) (by simp) pos
  simp only [mem_closedBall_zero_iff, dist_eq_norm, ← opNorm_eq_norm] at bounded near
  let rounded (a : Matrix I J ℝ) : round.range := ⟨round a, round.mem_range_self a⟩
  refine ⟨(A.mixture fun a => .pure (rounded a)).map Subtype.val, fun _ mem => ?_, fun φ ψ nonneg le => ?_⟩
  · obtain ⟨a, -, rfl⟩ := Law.mem_support_map.1 mem
    exact round.forall_mem_range (p := (·.opNorm ≤ 1)).2 bounded a a.prop
  rw [Law.ex_map, A.ex_mixture (K := fun a => .pure (rounded a)) _ fun φ =>
    (measurable_of_finite φ).comp round.measurable.subtype_mk]
  exact integral_mono_of_nonneg (.of_forall nonneg) (round.map ψ).integrable_of_isFiniteMeasure
    (small.mono fun a ha => le a _ (near a ha))

variable {μ : Random (I → ℝ)} {φ : (I → ℝ) → ℝ}

/-- Take a spike of strength `Λ`, as a fraction of the threshold. Whatever its secret is, a rounded map of norm at most
1 makes it into a vector on which a Lipschitz function `φ` is nearly as large as on the tame one. -/
theorem Tame.exists_rounded_maps (h : Tame n j Λ μ) (hn : 0 < n) (hΛ : 0 < Λ) (hε : 0 < ε) (hL : 0 < L)
    (measurable : Measurable φ) (nonneg : ∀ S, 0 ≤ φ S) (lipschitz : ∀ S S', |φ S - φ S'| ≤ L * l2Norm (S - S')) :
    ∃ M : Law (OnLegs I n j), (∀ a ∈ M.support, a.opNorm ≤ 1) ∧
      ∀ x, l2Norm x = 1 → μ.ex φ ≤ (M.ex fun a => φ (a *ᵥ (Λ * √n ^ j) • tensorPower _ x)) + ε := by
  obtain ⟨A, small, same⟩ := h
  have ratio : 0 < Λ * √n ^ j := by positivity
  generalize Λ * √n ^ j = σ at *
  have normalized : ∀ᵐ a ∂(A.map (σ⁻¹ • ·)).toMeasure, a.opNorm ≤ 1 := by
    rw [Random.ae_map]
    refine small.mono fun a ha => ?_
    rw [opNorm_real_smul, abs_of_pos (by positivity)]
    exact inv_mul_le_one_of_le₀ ha ratio.le
  obtain ⟨M, bounded, near⟩ := exists_finite_law normalized (ε := ε / (L * σ)) (by positivity)
  refine ⟨M, bounded, fun x hx => ?_⟩
  let w := σ • tensorPower (2 * j) x
  have length : l2Norm w = σ := by rw [l2Norm_smul_of_nonneg ratio.le, l2Norm_tensorPower, hx, one_pow, mul_one]
  have rounding (a a' : OnLegs I n j) (close : (a - a').opNorm ≤ ε / (L * σ)) : φ (a *ᵥ w) - φ (a' *ᵥ w) ≤ ε :=
    calc _ ≤ L * l2Norm ((a - a') *ᵥ w) := by rw [sub_mulVec]; exact le_of_abs_le (lipschitz _ _)
      _ ≤ L * (ε / (L * σ) * l2Norm w) := by grw [l2Norm_mulVec_le, close]
      _ = ε := by rw [length]; field_simp
  calc μ.ex φ = (A.map (σ⁻¹ • ·)).ex fun a => φ (a *ᵥ w) := by
        rw [same x (dotProduct_self_of_unit hx), A.ex_map, A.ex_map]
        simp only [w, smul_mulVec, mulVec_smul, smul_inv_smul₀ ratio.ne']
    _ ≤ M.ex fun a => φ (a *ᵥ w) + ε :=
        near _ _ (fun _ => nonneg _) fun a a' close => sub_le_iff_le_add'.1 (rounding a a' close)
    _ = _ := by rw [M.ex_add, M.ex_const]

/-- If the strength is only known to be a point of the grid and at least `Λ`, then the reduction guesses it. This loses
the factor `2 N + 1`. -/
theorem Tame.exists_maps (h : Tame n j Λ μ) (N : ℕ) (hn : 0 < n) (hΛ : 0 < Λ) (hε : 0 < ε) (hL : 0 < L)
    (measurable : Measurable φ) (nonneg : ∀ S, 0 ≤ φ S) (lipschitz : ∀ S S', |φ S - φ S'| ≤ L * l2Norm (S - S')) :
    ∃ M : Law (OnLegs I n j), (∀ a ∈ M.support, a.opNorm ≤ 1) ∧
      ∀ x (g : Fin (2 * N + 1)), l2Norm x = 1 → Λ ≤ |meshPoint g| →
        μ.ex φ ≤ (2 * N + 1) * (M.ex fun a => φ (a *ᵥ (√n ^ j * meshPoint g) • tensorPower _ x)) + ε := by
  obtain ⟨M, bounded, known⟩ := h.exists_rounded_maps hn hΛ hε hL measurable nonneg lipschitz
  -- Each guess scales the map down, by the factor that would bring that strength to `Λ`.
  refine ⟨(unif (Fin (2 * N + 1))).bind fun g => M.map (clip (Λ / meshPoint g) • ·), ?_, fun x g hx strong => ?_⟩
  · simp only [Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨g, -, a, mem, rfl⟩
    exact (opNorm_real_smul _ _).trans_le (mul_le_one₀ (abs_clip_le _) a.opNorm_nonneg (bounded a mem))
  let withGuess (g' : Fin (2 * N + 1)) :=
    M.ex fun a => φ ((clip (Λ / meshPoint g') • a) *ᵥ (√n ^ j * meshPoint g) • tensorPower _ x)
  have scaled : √n ^ j * meshPoint g * clip (Λ / meshPoint g) = Λ * √n ^ j := by
    have := abs_pos.1 (hΛ.trans_le strong)
    rw [clip_of_abs_le ((abs_div _ _).trans_le (div_le_one_of_le₀ (by rwa [abs_of_pos hΛ]) (abs_nonneg _)))]
    field_simp
  have lucky : withGuess g ≤ (2 * N + 1) * (unif _).ex withGuess := (inv_mul_le_iff₀ (by positivity)).1 <|
    le_of_eq_of_le (by simp [mass_unif, withGuess]) (Law.mass_mul_le_ex _ (fun _ => M.ex_nonneg _ fun _ => nonneg _) g)
  calc μ.ex φ ≤ (M.ex fun a => φ (a *ᵥ (Λ * √n ^ j) • tensorPower _ x)) + ε := known x hx
    _ = withGuess g + ε := by simp only [withGuess, smul_mulVec, mulVec_smul, smul_smul, scaled]
    _ ≤ (2 * N + 1) * (unif _).ex withGuess + ε := by gcongr

end PlantedClique.Pca
