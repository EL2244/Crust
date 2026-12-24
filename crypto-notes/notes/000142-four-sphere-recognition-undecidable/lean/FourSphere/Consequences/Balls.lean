import FourSphere.Homotopy.Hypersurface
import FourSphere.Triangulation.FundamentalGroup

/-!
# Knots that bound a ball

Bounding a locally flat ball lies between bounding a cube in one chart and having a commutative group.
-/
namespace FourSphere.PlacedPair

open Set Metric

variable {K : PlacedPair}

/-- **If a knot bounds a locally flat ball, then its group is commutative.** -/
theorem BoundsBall.commutative (h : K.BoundsBall) (x : K.complement) : IsMulCommutative (FundamentalGroup K.complement x) := by
  obtain ⟨f, B, hf, knot, charts⟩ := h
  have finite := (SimplicialComplex.simplexBoundary 5).isFiniteDimensional
  have sub : B ⊆ standardSphere 4 := fun z hz =>
    let ⟨_, _, chart, centre, _⟩ := charts z hz
    centre ▸ (chart.isOpenEmb finite).mapsTo (mem_ball_self one_pos)
  have emb := hf.isOpenEmb (.euclidean _) (finite.mono sub)
  have edge : K.knot ⊆ B := knot ▸ (emb.mapsTo.mono_left sphere_subset_closedBall).image_subset
  have closed : IsClosed B := hf.bijOn.image_eq ▸ ((isCompact_closedBall 0 1).image_of_continuousOn emb.continuousOn).isClosed
  have flat (z) (hz : z ∈ standardSphere 4) (N) (hN : N ∈ nhds z) :
      ∃ W ⊆ N, IsFlatNear (standardSphere 4) B K.knot z W := by
    by_cases hB : z ∈ B
    · obtain ⟨χ, c, chart, rfl, half⟩ := charts z hB
      exact (chart.isOpenEmb finite).exists_isFlatNear half hN
    · obtain ⟨χ, chart, rfl⟩ :=
        (isPLManifold_standardSphere 4).of_isOpenIn finite (.diff closed) z ⟨hz, hB⟩
      have off := (chart.isOpenEmb (finite.mono sdiff_subset)).mapsTo
      refine ((chart.enlarge (.diff closed)).isOpenEmb finite).exists_isFlatNear (c := 1) (fun y hy => ?_) hN
      have := (abs_lt.1 ((norm_le_pi_norm y 2).trans_lt (mem_ball_zero_iff.1 hy))).2
      exact ⟨iff_of_false (off hy).2 fun h => h.1.not_gt this, iff_of_false (fun h => (off hy).2 (edge h)) fun h => this.ne h.1⟩
  have simple := isSimplyConnected_standardSphere (n := 4) (by norm_num)
  obtain ⟨m⟩ := (isPathConnected_of_flat simple.isPathConnected edge fun z hz =>
    (flat z hz univ Filter.univ_mem).imp fun _ => And.right).nonempty_marking x
  have interior : B \ K.knot = f '' ball 0 1 := by
    rw [← knot, ← hf.bijOn.image_eq, ← emb.injOn.image_sdiff_subset sphere_subset_closedBall, closedBall_sdiff_sphere]
  have convex := (convex_ball (0 : R 3) 1).isSimplyConnected ⟨0, mem_ball_self one_pos⟩
  obtain ⟨g, A, cyclic⟩ := exists_zpowers_of_flat simple sub edge
    (knot ▸ (isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one).image'
      (emb.continuousOn.mono sphere_subset_closedBall))
    (interior ▸ (emb.isPiOneIso ball_subset_closedBall convex.isPathConnected).isSimplyConnected_iff.1 convex) flat
    m.toHolonomy
  refine ⟨⟨fun a b => ?_⟩⟩
  obtain ⟨p, rfl⟩ := m.surjective x x a
  obtain ⟨q, rfl⟩ := m.surjective x x b
  obtain ⟨⟨i, hi⟩, j, hj⟩ := And.intro (cyclic p) (cyclic q)
  exact (Commute.conj_iff (A x)).1 (hi.symm.trans rfl ▸ hj.symm.trans rfl ▸ Commute.zpow_zpow_self g i j)

/-- Coordinates that straighten the corner `(1/2, 1/2, 1/2)` of the cube. The third one is `1/2 - max y₀ y₁ y₂`. -/
private theorem exists_straightening : ∃ Ψ : R 4 → R 4, IsPLHomeomorphism Ψ univ univ ∧
    ∀ a, Ψ a 3 = a 3 ∧ max (max (Ψ a 0) (Ψ a 1)) (Ψ a 2) = 1 / 2 - a 2 := by
  let Ψ (a : R 4) : R 4 := ![a 0 + (1 / 2 - a 2 - max (max (a 0) (a 1)) 0), a 1 + (1 / 2 - a 2 - max (max (a 0) (a 1)) 0),
    1 / 2 - a 2 - max (max (a 0) (a 1)) 0, a 3]
  let Φ (y : R 4) : R 4 := ![y 0 - y 2, y 1 - y 2, 1 / 2 - max (max (y 0) (y 1)) (y 2), y 3]
  have pl {f : R 4 → R 4} (h : IsSemilinearMap f) (cont : Continuous f) : IsPLOn f univ :=
    h.isPLOn (by semilinear) cont.continuousOn
  refine ⟨Ψ, ⟨Φ, pl (by semilinear) ?_, pl (by semilinear) ?_, mapsTo_univ _ _, mapsTo_univ _ _, fun a _ => ?_,
    fun y _ => ?_⟩, fun a => ⟨rfl, ?_⟩⟩
  · exact continuous_pi fun | 0 | 1 | 2 | 3 => by simp [Ψ]; fun_prop
  · exact continuous_pi fun | 0 | 1 | 2 | 3 => by simp [Φ]; fun_prop
  · exact funext fun | 0 | 1 | 2 | 3 => by simp [Ψ, Φ] <;> grind
  · exact funext fun | 0 | 1 | 2 | 3 => by simp [Ψ, Φ] <;> grind
  · simp [Ψ]; grind

/-- **An unknotted knot bounds a locally flat ball.** -/
theorem IsUnknotted.boundsBall (h : K.IsUnknotted) : K.BoundsBall := by
  obtain ⟨χ, ⟨U, hU, hχ⟩, eq⟩ := h
  let j : R 3 →ₗ[ℝ] R 4 := (1 / 2 : ℝ) • LinearMap.pi ![.proj 0, .proj 1, .proj 2, 0]
  let π : R 4 →ₗ[ℝ] R 3 := (2 : ℝ) • LinearMap.pi ![.proj 0, .proj 1, .proj 2]
  have left (x) : π (j x) = x := by ext i; fin_cases i <;> simp [π, j]
  have right (y : R 4) (h : y 3 = 0) : j (π y) = y := by ext i; fin_cases i <;> simp [π, j, h]
  have norm (x) : ‖j x‖ = ‖x‖ / 2 := by
    have snoc : j x = (1 / 2 : ℝ) • Fin.snoc (α := fun _ => ℝ) x 0 := by ext i; fin_cases i <;> simp [j] <;> rfl
    rw [snoc, norm_smul, show ‖(Fin.snoc (α := fun _ => ℝ) x 0 : R 4)‖ = ‖x‖ from le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
        (Fin.lastCases (by rw [Fin.snoc_last]; simp) fun i => by simpa using norm_le_pi_norm x i))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
        simpa using norm_le_pi_norm (Fin.snoc (α := fun _ => ℝ) x 0 : R 4) i.castSucc)]
    norm_num [div_eq_inv_mul]
  have inside : j '' closedBall 0 1 ⊆ ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff, norm]
    linarith [mem_closedBall_zero_iff.1 hx]
  have hj : IsPLHomeomorphism j (closedBall 0 1) (j '' closedBall 0 1) :=
    ⟨π, j.isPLOn, π.isPLOn, mapsTo_image _ _, by rintro _ ⟨x, hx, rfl⟩; rwa [left],
      fun x _ => left x, by rintro _ ⟨x, -, rfl⟩; rw [left]⟩
  have finite := (SimplicialComplex.simplexBoundary 5).isFiniteDimensional.mono hU.subset
  have cube : j '' closedBall 0 1 = {y | y 3 = 0 ∧ ‖y‖ ≤ 1 / 2} := by
    refine Set.ext fun y => ⟨?_, fun ⟨zero, half⟩ => ⟨π y, ?_, right y zero⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simp [j], by linarith [norm x, mem_closedBall_zero_iff.1 hx]⟩
    · have := norm (π y)
      rw [right y zero] at this
      exact mem_closedBall_zero_iff.2 (by linarith)
  refine ⟨χ ∘ j, _, (hχ.subset inside).comp hj, ?_, ?_⟩
  · rw [eq, image_comp]
    congr 1
    refine Set.ext fun y => ⟨?_, fun ⟨zero, half⟩ => ⟨π y, ?_, right y zero⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simp [j], by rw [norm, mem_sphere_zero_iff_norm.1 hx]⟩
    · have := norm (π y)
      rw [right y zero, half] at this
      exact mem_sphere_zero_iff_norm.2 (by linarith)
  rintro _ ⟨a, ha, rfl⟩
  -- Reflect the point into the positive orthant, and straighten the corner there.
  let σ (i : Fin 4) : ℝ := if 0 ≤ a i then 1 else -1
  have sq (i) : σ i * σ i = 1 := by unfold σ; split_ifs <;> norm_num
  have abs (i) (t : ℝ) : |σ i * t| = |t| := by unfold σ; split_ifs <;> simp
  let ρ : R 4 →ₗ[ℝ] R 4 := LinearMap.pi fun i => σ i • LinearMap.proj i
  have invol (y) : ρ (ρ y) = y := funext fun i => by simp [ρ, ← mul_assoc, sq]
  obtain ⟨Ψ, hΨ, form⟩ := exists_straightening
  have total : IsPLHomeomorphism (ρ ∘ Ψ) univ univ := .comp
    ⟨ρ, ρ.isPLOn, ρ.isPLOn, mapsTo_univ _ _, mapsTo_univ _ _, fun y _ => invol y, fun y _ => invol y⟩ hΨ
  have emb := total.isOpenEmb (.euclidean _) (.euclidean _)
  obtain ⟨b, -, hb⟩ := hΨ.bijOn.surjOn (mem_univ (ρ a))
  let V : Set (R 4) := (ρ ∘ Ψ) ⁻¹' ball 0 1 ∩ ⋂ i, {z | -(1 / 2) < Ψ z i}
  have cont := continuousOn_univ.1 (hΨ.isPLOn.continuousOn (.euclidean _))
  have hV : IsOpen V := (isOpen_ball.preimage (continuousOn_univ.1 emb.continuousOn)).inter <|
    isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp cont)
  obtain ⟨ε, pos, small⟩ := Metric.isOpen_iff.1 hV b ⟨by simpa [hb, invol] using inside ha, mem_iInter.2 fun i => by
    simp only [mem_ofPred_eq, hb, ρ, σ, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    split_ifs <;> linarith⟩
  have chart := ((total.subset (subset_univ V)).isChart (.euclidean _) (.euclidean _) (isChart_similarity b pos small)).enlarge
    (.of_isOpen ((emb.isOpenIn V (.of_isOpen hV (subset_univ _))).isOpen isOpen_univ) (image_subset_iff.2 inter_subset_left))
  refine ⟨_, -b 2 / ε, (hχ.isChart (.euclidean _) finite chart).enlarge hU, by simp [hb, invol], fun y hy => ?_⟩
  have hz := small (by simpa only [mul_one] using similarity_mapsTo b pos hy)
  have level : b 3 = 0 := by rw [← (form b).1, hb]; simp [ρ, (cube.subset ha).1]
  have iff {A} (sub : A ⊆ ball (0 : R 4) 1) := hχ.bijOn.injOn.mem_image_iff sub hz.1
  simp only [Function.comp_apply, eq] at iff ⊢
  rw [iff inside, iff fun y hy => mem_ball_zero_iff.2 (hy.2.trans_lt (by norm_num)), cube]
  have height : -b 2 / ε ≤ y 2 ↔ 0 ≤ (b + ε • y) 2 := by simp [div_le_iff₀ pos, mul_comm]; grind
  have height' : y 2 = -b 2 / ε ↔ (b + ε • y) 2 = 0 := by simp [eq_div_iff pos.ne', mul_comm]; grind
  have depth : y 3 = 0 ↔ (b + ε • y) 3 = 0 := by simp [level, pos.ne']
  rw [height, height', depth]
  generalize b + ε • y = z at hz
  have low := mem_iInter.1 hz.2
  obtain ⟨last, top⟩ := form z
  have zero : ρ (Ψ z) 3 = 0 ↔ z 3 = 0 := by rw [← abs_eq_zero, show ρ (Ψ z) 3 = σ 3 * Ψ z 3 from rfl, abs, last, abs_eq_zero]
  have le : ‖ρ (Ψ z)‖ ≤ 1 / 2 ↔ ∀ i, |Ψ z i| ≤ 1 / 2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).trans (forall_congr' fun i => by rw [← abs i]; rfl)
  have lt : ‖ρ (Ψ z)‖ < 1 / 2 ↔ ∀ i, |Ψ z i| < 1 / 2 :=
    (pi_norm_lt_iff (by norm_num)).trans (forall_congr' fun i => by rw [← abs i]; rfl)
  have ge := not_lt.symm.trans lt.not
  simp only [mem_ofPred_eq, zero, le_antisymm_iff (a := ‖_‖), le, ge]
  simp only [Fin.forall_fin_succ, mem_ofPred_eq, abs_le, abs_lt] at low ⊢
  simp at low last top ⊢
  clear * - low last top
  grind (splits := 40)

end FourSphere.PlacedPair
