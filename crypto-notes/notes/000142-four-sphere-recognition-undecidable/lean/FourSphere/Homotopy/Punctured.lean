import FourSphere.Homotopy.Spheres

/-!
# Punctured neighbourhoods

From dimension 3 on, a small ball or half-ball stays simply connected when its centre is removed.
-/
namespace FourSphere

open Set Topology

/-- Every point has arbitrarily small neighbourhoods that are simply connected once the point is removed. -/
def PuncturedSimplyConnected (H : Type) [TopologicalSpace H] : Prop :=
  ∀ (o : H), ∀ U ∈ 𝓝 o, ∃ V ∈ 𝓝 o, V ⊆ U ∧ IsSimplyConnected (V \ {o})

/-- In a subspace of `ℝⁿ`, it is enough to look at small balls. -/
theorem PuncturedSimplyConnected.of_balls {H : Type} [TopologicalSpace H] {n : ℕ} {j : H → R n} (hj : IsEmbedding j)
    (balls : ∀ o, ∃ ε > 0, ∀ r, 0 < r → r ≤ ε → IsSimplyConnected ((range j ∩ Metric.ball (j o) r) \ {j o})) :
    PuncturedSimplyConnected H := fun o U hU => by
  obtain ⟨ε, pos, simple⟩ := balls o
  obtain ⟨W, hW, sub⟩ := Filter.mem_comap.1 (hj.nhds_eq_comap o ▸ hU)
  obtain ⟨δ, pos', inside⟩ := Metric.mem_nhds_iff.1 hW
  have small := lt_min pos pos'
  refine ⟨j ⁻¹' Metric.ball (j o) (min ε δ), hj.continuous.continuousAt (Metric.ball_mem_nhds _ small),
    (preimage_mono ((Metric.ball_subset_ball (min_le_right ..)).trans inside)).trans sub,
    hj.isSimplyConnected_image.1 ?_⟩
  rw [image_sdiff hj.injective, image_preimage_eq_range_inter, image_singleton]
  exact simple _ small (min_le_left ..)

theorem isSimplyConnected_puncturedBall {n : ℕ} (three : 3 ≤ n) (c : R n) {r : ℝ} (pos : 0 < r) :
    IsSimplyConnected (Metric.ball c r \ {c}) := by
  convert (Homeomorph.addRight c).isSimplyConnected_preimage.1
    (_ : IsSimplyConnected (Homeomorph.addRight c ⁻¹' (Metric.ball c r \ {c})))
  convert (isShell_between le_rfl (half_pos pos) (half_lt_self pos)).isSimplyConnected three using 1
  ext; simp [and_comm]

theorem puncturedSimplyConnected_euclideanSpace {n : ℕ} (three : 3 ≤ n) :
    PuncturedSimplyConnected (EuclideanSpace ℝ (Fin n)) :=
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  .of_balls e.isEmbedding fun _ => ⟨1, one_pos, fun _ pos _ => by
    simpa only [e.surjective.range_eq, univ_inter] using isSimplyConnected_puncturedBall three _ pos⟩

/-- At a point of the boundary, a punctured half-ball is star-shaped about the points of its interior. -/
theorem puncturedSimplyConnected_euclideanHalfSpace {n : ℕ} [NeZero n] (three : 3 ≤ n) :
    PuncturedSimplyConnected (EuclideanHalfSpace n) := by
  let j (x : EuclideanHalfSpace n) : R n := x.1
  have hj : IsEmbedding j := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isEmbedding.comp .subtypeVal
  have half : range j = {y | 0 ≤ y 0} :=
    Set.ext fun y => ⟨by rintro ⟨x, rfl⟩; exact x.2, fun h => ⟨⟨.toLp 2 y, h⟩, rfl⟩⟩
  refine .of_balls hj fun o => ?_
  rw [half]
  obtain zero | pos := (show 0 ≤ j o 0 from o.2).eq_or_lt
  · refine ⟨1, one_pos, fun r pos _ => ?_⟩
    have near : j o + Pi.single 0 (r / 2) ∈ Metric.ball (j o) r := by
      simpa [Pi.norm_single, abs_of_pos pos] using pos
    have height : (j o + Pi.single 0 (r / 2) : R n) 0 = r / 2 := by simp [← zero]
    have centre : j o + Pi.single 0 (r / 2) ∈ ({y : R n | 0 ≤ y 0} ∩ Metric.ball (j o) r) \ {j o} :=
      ⟨⟨height.ge.trans' (half_pos pos).le, near⟩, fun h => by
        have := congrFun h 0
        linarith⟩
    refine StarConvex.isSimplyConnected (c := j o + Pi.single 0 (r / 2)) (fun y hy s t hs ht one => ?_) ⟨_, centre⟩
    obtain rfl | hs := hs.eq_or_lt
    · simpa [show t = 1 by linarith] using hy
    have up : 0 < (s • (j o + Pi.single 0 (r / 2)) + t • y : R n) 0 := by
      show 0 < s * (j o + Pi.single 0 (r / 2) : R n) 0 + t * y 0
      rw [height]
      exact add_pos_of_pos_of_nonneg (mul_pos hs (half_pos pos)) (mul_nonneg ht hy.1.1)
    exact ⟨⟨up.le, convex_ball _ _ near hy.1.2 hs.le ht one⟩, fun h => by rw [h] at up; linarith⟩
  · refine ⟨j o 0, pos, fun r pos le => ?_⟩
    rw [inter_eq_right.2 fun y hy => ?_]
    · exact isSimplyConnected_puncturedBall three _ pos
    · have := abs_lt.1 ((dist_le_pi_dist y (j o) 0).trans_lt hy)
      show 0 ≤ y 0
      linarith

end FourSphere
