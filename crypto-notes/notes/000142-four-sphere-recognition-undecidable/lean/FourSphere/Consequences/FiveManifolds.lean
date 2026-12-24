import FourSphere.Consequences.Suspension
import FourSphere.Consequences.Separation
import FourSphere.Triangulation.Sphere

/-!
# No algorithm recognizes 5-manifolds (Corollary 7.4)

The suspension of the standard 4-sphere is the standard 5-sphere. The suspension of a 4-manifold that is not simply
connected is not even a topological manifold, with or without boundary.
-/
namespace FourSphere

open Finset Complexity

namespace SimplicialComplex

variable {n : ℕ} {x : ℕ → ℝ}

/-- The point `x` vanishes beyond the vertex `n`, and at some vertex up to `n`. -/
private def OnBoundary (n : ℕ) (x : ℕ → ℝ) : Prop := (∀ v, n < v → x v = 0) ∧ ∃ v ≤ n, x v = 0

private theorem onBoundary_iff : OnBoundary n x ↔ ∃ σ ∈ (simplexBoundary n).faces, ∀ v ∉ σ, x v = 0 := by
  simp only [simplexBoundary, mem_filter, mem_powerset]
  constructor
  · rintro ⟨beyond, j, le, zero⟩
    exact ⟨(range (n + 1)).erase j, ⟨erase_subset .., by simp [card_erase_of_mem, le]⟩, by grind⟩
  · rintro ⟨σ, ⟨sub, card⟩, zero⟩
    obtain ⟨j, mem, missing⟩ := not_subset.1 fun h : range (n + 1) ⊆ σ => by simpa using (card_le_card h).trans card
    exact ⟨fun v lt => zero v fun h => by have := mem_range.1 (sub h); omega, j, by grind, zero j missing⟩

private theorem mem_sphere : x ∈ (simplexBoundary n).space ↔
    (∀ v, 0 ≤ x v) ∧ ∑ v ∈ range (n + 1), x v = 1 ∧ OnBoundary n x := by
  rw [onBoundary_iff]
  exact verticesBelow_simplexBoundary.mem_space

private theorem mem_suspended_sphere : x ∈ (simplexBoundary n).suspension.space ↔ (∀ v, 0 ≤ x v) ∧
    ∑ v ∈ range (n + 1), x (v + 2) + x 1 + x 0 = 1 ∧ (x 0 = 0 ∨ x 1 = 0) ∧ OnBoundary n fun v => x (v + 2) := by
  have below : (simplexBoundary n).suspension.VerticesBelow (n + 3) := fun σ mem => by
    have sub := mem_powerset.1 (mem_filter.1 (mem_suspensionFaces.1 mem).1).1
    rintro (_ | _ | v) h
    exacts [by simp, by simp, by simpa using sub (mem_oldVertices.2 h)]
  rw [below.mem_space, onBoundary_iff, sum_range_succ', sum_range_succ']
  refine and_congr_right' (and_congr_right' ⟨fun ⟨σ, mem, zero⟩ => ?_, fun ⟨poles, τ, mem, zero⟩ => ?_⟩)
  · obtain ⟨mem, poles⟩ := mem_suspensionFaces.1 mem
    exact ⟨poles.imp (zero 0) (zero 1), _, mem, fun v h => zero _ (by simpa using h)⟩
  · obtain ⟨σ, face, rfl, north, south⟩ := exists_cone mem (pole := if x 0 = 0 then 1 else 0) (by grind)
    exact ⟨σ, face, fun | 0, h | 1, h => by grind | v + 2, h => zero v (by simpa)⟩

/-- The suspension of a standard sphere is the next standard sphere. The north pole becomes the new vertex, and the
south pole becomes the barycentre of the opposite face. -/
theorem suspension_simplexBoundary (n : ℕ) :
    PLHomeomorphic (simplexBoundary n).suspension.space (simplexBoundary (n + 1)).space := by
  have pos : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨c, inside, outside⟩ : ∃ c : ℕ → ℝ, (∀ v ≤ n, c v = (n + 1 : ℝ)⁻¹) ∧ ∀ v, n < v → c v = 0 :=
    ⟨fun v => if v ≤ n then _ else 0, fun _ h => ite_eq_left h, fun _ h => ite_eq_right (by omega)⟩
  have c_nonneg (v) : 0 ≤ c v := (le_or_gt v n).elim (fun h => inside v h ▸ by positivity) fun h => (outside v h).ge
  have c_sum : ∑ v ∈ range (n + 1), c v = 1 := by
    simp [sum_congr rfl fun v h => inside v (Nat.le_of_lt_succ (mem_range.1 h)), pos.ne']
  let f (x : ℕ → ℝ) : ℕ → ℝ := fun | 0 => x 0 | v + 1 => x (v + 2) + x 1 * c v
  -- The inverse is linear where a given vertex `j` of that face has the least weight.
  let g (j : ℕ) (z : ℕ → ℝ) := withPoles (z 0) ((n + 1) * z (j + 1)) fun v => z (v + 1) - (n + 1) * z (j + 1) * c v
  have (z : ℕ → ℝ) : ∃ j ≤ n, ∀ v ≤ n, z (j + 1) ≤ z (v + 1) := by
    simpa [Nat.lt_succ_iff] using (range (n + 1)).exists_min_image (fun v => z (v + 1)) (by simp)
  choose least le min using this
  have g_inside (j z) {v} (h : v ≤ n) : g j z (v + 2) = z (v + 1) - z (j + 1) := by
    simp only [g, withPoles, inside v h]
    field_simp
  refine ⟨f, fun z => g (least z) z, ?_, ?_, fun x hx => ?_, fun z hz => ?_, fun x hx => ?_, fun z _ => ?_⟩
  · refine LinearMap.isPLOn ⟨⟨f, fun _ _ => ?_⟩, fun _ _ => ?_⟩ <;> ext (_ | v) <;> simp [f] <;> ring
  · classical
    let weight (v : ℕ) : (ℕ → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj v).toAffineMap
    refine ⟨(Iic n).image fun j => {z | ∀ v ≤ n, z (j + 1) ≤ z (v + 1)},
      fun z _ => ⟨_, mem_image_of_mem _ (mem_Iic.2 (le z)), min z⟩,
      forall_mem_image.2 fun j hj => ⟨?_, LinearMap.toAffineMap ⟨⟨g j, fun _ _ => ?_⟩, fun _ _ => ?_⟩, fun z hz => ?_⟩⟩
    · simpa [weight] using isConvexPolyhedron_of_finset (Iic n) fun v => weight (j + 1) - weight (v + 1)
    · ext (_ | _ | v) <;> simp [g, withPoles] <;> ring
    · ext (_ | _ | v) <;> simp [g, withPoles] <;> ring
    · simp [g, le_antisymm (min z j (mem_Iic.1 hj)) (hz.2 _ (le z))]
  · obtain ⟨nonneg, one, poles, beyond, j, hj, zero⟩ := mem_suspended_sphere.1 hx
    refine mem_sphere.2 ⟨fun | 0 => nonneg 0 | v + 1 => add_nonneg (nonneg _) (mul_nonneg (nonneg 1) (c_nonneg v)), ?_,
      fun | v + 1, h => by simp [f, beyond v (by omega), outside v (by omega)],
      poles.elim (fun h => ⟨0, by omega, h⟩) fun h => ⟨j + 1, by omega, by simp [f, h, zero]⟩⟩
    rw [sum_range_succ']
    simpa only [f, sum_add_distrib, ← mul_sum, c_sum, mul_one] using one
  · obtain ⟨nonneg, one, beyond, j, hj, zero⟩ := mem_sphere.1 hz
    have far (v) (h : n < v) : g (least z) z (v + 2) = 0 := by
      simp [g, withPoles, outside v h, beyond (v + 1) (by omega)]
    refine mem_suspended_sphere.2 ⟨?_, ?_, ?_, far, least z, le z, (g_inside _ z (le z)).trans (sub_self _)⟩
    · rintro (_ | _ | v)
      exacts [nonneg 0, mul_nonneg pos.le (nonneg _),
        (le_or_gt v n).elim (fun h => (sub_nonneg.2 (min z v h)).trans (g_inside _ z h).ge) fun h => (far v h).ge]
    · rw [sum_range_succ'] at one
      simpa only [g, withPoles, sum_sub_distrib, ← mul_sum, c_sum, mul_one, sub_add_cancel] using one
    · obtain _ | j := j
      exacts [.inl zero, .inr (mul_eq_zero_of_right _ (le_antisymm (zero ▸ min z j (by omega)) (nonneg _)))]
  · obtain ⟨nonneg, -, -, -, j, hj, zero⟩ := mem_suspended_sphere.1 hx
    have : x (least (f x) + 2) = 0 :=
      le_antisymm (by simpa [f, inside _ hj, inside _ (le _), zero] using min (f x) j hj) (nonneg _)
    have : (n + 1) * f x (least (f x) + 1) = x 1 := by
      show _ * (x (_ + 2) + _) = _
      rw [this, inside _ (le _), zero_add]
      field_simp
    simp only [g, this]
    ext (_ | _ | v) <;> simp [f, withPoles]
  · ext (_ | v) <;> simp [f, g, withPoles]

end SimplicialComplex

theorem IsOpenEmb.isOpenEmbedding {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {f : E → F} {A : Set E}
    {N : Set F} (h : IsOpenEmb f A N) : Topology.IsOpenEmbedding h.mapsTo.restrict := by
  refine .of_continuous_injective_isOpenMap (h.continuousOn.mapsToRestrict _) (h.mapsTo.restrict_inj.2 h.injOn) ?_
  rintro _ ⟨V, hV, rfl⟩
  obtain ⟨W, hW, eq⟩ := h.isOpenIn _ ⟨V, hV, rfl⟩
  refine ⟨W, hW, Set.ext fun y => ⟨fun hy => ?_, ?_⟩⟩
  · obtain ⟨x, hx, e⟩ := eq.superset ⟨hy, y.2⟩
    exact ⟨⟨x, hx.2⟩, hx.1, Subtype.ext e⟩
  · rintro ⟨x, hx, rfl⟩
    exact (eq.subset ⟨x, ⟨hx, x.2⟩, rfl⟩).1

namespace SimplicialComplex

variable {K : SimplicialComplex}

/-- A PL manifold has charts in every space that contains an open cube. -/
theorem nonempty_chartedSpace_of {n : ℕ} (h : IsPLManifold n K.space) {H : Type} [TopologicalSpace H]
    {j : Metric.ball (0 : R n) 1 → H} (cube : Topology.IsOpenEmbedding j) : Nonempty (ChartedSpace H K.space) := by
  let origin : Metric.ball (0 : R n) 1 := ⟨0, Metric.mem_ball_self one_pos⟩
  have := Nonempty.intro origin
  have := Nonempty.intro (j origin)
  have (x : K.space) : ∃ e : OpenPartialHomeomorph K.space H, x ∈ e.source := by
    obtain ⟨χ, chart, centre⟩ := h x x.2
    exact ⟨(cube.toOpenPartialHomeomorph _).lift_openEmbedding (chart.isOpenEmb K.isFiniteDimensional).isOpenEmbedding,
      origin, trivial, Subtype.ext centre⟩
  choose chart mem using this
  exact ⟨⟨Set.range chart, chart, mem, Set.mem_range_self⟩⟩

/-- A PL manifold is a topological manifold. -/
theorem nonempty_chartedSpace {n : ℕ} (h : IsPLManifold n K.space) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) K.space) :=
  nonempty_chartedSpace_of h <| (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.isOpenEmbedding.comp
    (Metric.isOpen_ball (x := (0 : R n)) (ε := 1)).isOpenEmbedding_subtypeVal

/-- It also has charts in the half-space, as a manifold whose boundary is empty. -/
theorem nonempty_chartedSpace_halfSpace {n : ℕ} [NeZero n] (h : IsPLManifold n K.space) :
    Nonempty (ChartedSpace (EuclideanHalfSpace n) K.space) := by
  have cube := (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.isOpenEmbedding.comp <|
    (Homeomorph.addRight (1 : R n)).isOpenEmbedding.comp
      (Metric.isOpen_ball (x := (0 : R n)) (ε := 1)).isOpenEmbedding_subtypeVal
  have up (y : Metric.ball (0 : R n) 1) : 0 ≤ y.1 0 + 1 := by
    linarith [(abs_lt.1 ((norm_le_pi_norm y.1 0).trans_lt (mem_ball_zero_iff.1 y.2))).1]
  exact nonempty_chartedSpace_of h (j := fun y => ⟨_, up y⟩) <| .of_continuous_injective_isOpenMap
    (cube.continuous.subtype_mk up) (fun _ _ eq => cube.injective (congrArg Subtype.val eq)) (cube.isOpenMap.subtype_mk up)

end SimplicialComplex

open SimplicialComplex

/-- No decidable class of 5-dimensional complexes with charts in `H` contains all PL manifolds. -/
theorem SphereReduction.not_decidableFrom_five (reduction : SphereReduction) {H : Type} [TopologicalSpace H]
    (model : PuncturedSimplyConnected H) (S : Set {K : SimplicialComplex // K.HasDimension 5})
    (pl : ∀ K, IsPLManifold 5 K.1.space → K ∈ S) (topological : ∀ K ∈ S, Nonempty (ChartedSpace H K.1.space)) :
    ¬DecidableFrom (·.1.faces) S := by
  intro decidable
  let suspend (M : TriangulatedManifold 4) : {K : SimplicialComplex // K.HasDimension 5} :=
    ⟨M.1.suspension, M.hasDimension.suspension⟩
  have faces := turingComputable_faces
  have computable : TuringComputable suspend :=
    show TuringComputable fun M : TriangulatedManifold 4 => suspensionFaces M.1.faces by unfold suspensionFaces; computable
  refine reduction.not_isDecidable (S := suspend ⁻¹' S) (fun M sphere => pl _ ?_)
    (fun M mem => (topological _ mem).elim fun _ => isSimplyConnected_of_suspension M.2.2 model)
    ((decidableFrom_faces.1 decidable).of_reduces ⟨suspend, computable, fun _ => .rfl⟩)
  exact ((plHomeomorphic_suspension M.2.2.nonempty sphere).trans (suspension_simplexBoundary 5)).symm.isPLManifold
    (isFiniteDimensional _) (isFiniteDimensional _) (isPLManifold_standardSphere 5)

/-- **Corollary 7.4** follows from Theorem 1.1. -/
theorem SphereReduction.fiveManifoldsUnrecognizable (reduction : SphereReduction) : FiveManifoldsUnrecognizable :=
  have := reduction.not_decidableFrom_five (puncturedSimplyConnected_euclideanSpace (n := 5) (by decide))
  ⟨this _ (fun _ h => h) fun _ => nonempty_chartedSpace, this _ (fun _ => nonempty_chartedSpace) fun _ h => h⟩

theorem SphereReduction.fiveManifoldsUnrecognizableInAnySense (reduction : SphereReduction) :
    FiveManifoldsUnrecognizableInAnySense :=
  reduction.not_decidableFrom_five (puncturedSimplyConnected_euclideanHalfSpace (by decide))

end FourSphere
