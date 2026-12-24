import FourSphere.Consequences.FiveManifolds
import FourSphere.Triangulation.Barycentric

/-!
# Combinatorial manifolds

A complex is a PL manifold in the sense of the definitions exactly when the link of every vertex is a PL sphere.
-/
namespace FourSphere

open SimplicialComplex

/-- The link of a vertex: the faces that contain it, with the vertex removed. -/
def SimplicialComplex.link (K : SimplicialComplex) (v : ℕ) : SimplicialComplex where
  faces := (K.faces.filter (v ∈ ·)).image (·.erase v)
  down_closed σ hσ τ h := by
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hσ
    obtain ⟨face, mem⟩ := Finset.mem_filter.1 hρ
    exact Finset.mem_image.2 ⟨insert v τ, Finset.mem_filter.2 ⟨K.down_closed ρ face _
      (Finset.insert_subset mem (h.trans (Finset.erase_subset ..))), Finset.mem_insert_self ..⟩,
      Finset.erase_insert fun hv => Finset.notMem_erase v ρ (h hv)⟩

/-- **Combinatorial manifolds are PL manifolds.** If the link of every vertex is a PL `n`-sphere, then the complex is a PL
manifold of dimension `n + 1`. The open star of a vertex is a copy of the northern cone in the suspension of its link. -/
theorem isPLManifold_of_links {K : SimplicialComplex} {n : ℕ}
    (links : ∀ v, {v} ∈ K.faces → PLHomeomorphic (K.link v).space (standardSphere n)) : IsPLManifold (n + 1) K.space := by
  rintro x ⟨σ, hσ, nonneg, zero, one⟩
  obtain ⟨v, hv, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
  have sphere := links v (K.down_closed σ hσ _ (Finset.singleton_subset_iff.2 hv))
  have nonempty : (K.link v).space.Nonempty := by
    obtain ⟨_, _, -, -, -, maps, -⟩ := sphere
    exact ⟨_, maps (x := Pi.single 0 1) ⟨{0}, by simp [simplexBoundary], by simp [Pi.single_apply, ite_nonneg],
      by simp +contextual, by simp⟩⟩
  have cone : IsPLManifold (n + 1) ({y | 0 < y 0} ∩ (K.link v).suspension.space) :=
    (((plHomeomorphic_suspension nonempty sphere).trans (suspension_simplexBoundary (n + 1))).symm.isPLManifold
      (isFiniteDimensional _) (isFiniteDimensional _) (isPLManifold_standardSphere (n + 1))).of_isOpenIn
      (isFiniteDimensional _) ⟨_, isOpen_lt continuous_const (continuous_apply 0), rfl⟩
  let f (y : ℕ → ℝ) : ℕ → ℝ := Function.update (withoutPoles y) v (y 0)
  let g (z : ℕ → ℝ) : ℕ → ℝ := withPoles (z v) 0 (Function.update z v 0)
  have old {y} (hy : y ∈ {y | 0 < y 0} ∩ (K.link v).suspension.space) : y 1 = 0 ∧ y (v + 2) = 0 ∧ f y ∈ K.space := by
    obtain ⟨up, τ, hτ, nonneg, zero, one⟩ := hy
    obtain ⟨mem, poles⟩ := mem_suspensionFaces.1 hτ
    obtain ⟨ρ, hρ, eq⟩ := Finset.mem_image.1 mem
    obtain ⟨face, hv⟩ := Finset.mem_filter.1 hρ
    have north : 0 ∈ τ := by_contra fun h => (ne_of_gt up) (zero 0 h)
    have south : 1 ∉ τ := poles.resolve_left (not_not.2 north)
    have shifted (u) : u + 2 ∈ τ ↔ u ≠ v ∧ u ∈ ρ := by rw [← mem_oldVertices, ← eq, Finset.mem_erase]
    refine ⟨zero 1 south, zero _ (by simp [shifted]), ρ, face, fun u => ?_, fun u hu => ?_, ?_⟩
    · obtain rfl | ne := eq_or_ne u v <;> simp [f, withoutPoles, *]
    · have ne : u ≠ v := fun h => hu (h ▸ hv)
      simpa [f, withoutPoles, ne] using zero _ (by simp [shifted, hu])
    · rw [sum_eq_poles_add, ite_eq_left north, ite_eq_right south, add_zero, ← eq] at one
      rw [← Finset.add_sum_erase _ _ hv, ← one]
      congr 1
      · simp [f]
      · exact Finset.sum_congr rfl fun u hu => by simp [f, withoutPoles, (Finset.mem_erase.1 hu).1]
  have new {z} (hz : z ∈ {z | 0 < z v} ∩ K.space) : g z ∈ (K.link v).suspension.space := by
    obtain ⟨up, ρ, face, nonneg, zero, one⟩ := hz
    have hv : v ∈ ρ := by_contra fun h => (ne_of_gt up) (zero v h)
    obtain ⟨τ, hτ, eq, north, south⟩ := exists_cone (K := K.link v) (pole := 0)
      (Finset.mem_image.2 ⟨ρ, Finset.mem_filter.2 ⟨face, hv⟩, rfl⟩) two_pos
    have shifted (u) : u + 2 ∈ τ ↔ u ≠ v ∧ u ∈ ρ := by rw [← mem_oldVertices, eq, Finset.mem_erase]
    refine ⟨τ, hτ, ?_, ?_, ?_⟩
    · rintro (_ | _ | u)
      · exact nonneg v
      · exact le_rfl
      · obtain rfl | ne := eq_or_ne u v <;> simp [g, withPoles, *]
    · rintro (_ | _ | u) hu
      · exact absurd (north.2 rfl) hu
      · rfl
      · obtain rfl | ne := eq_or_ne u v
        · simp [g, withPoles]
        · simpa [g, withPoles, ne] using zero u (by simpa [shifted, ne] using hu)
    · rw [sum_eq_poles_add, ite_eq_left (north.2 rfl), ite_eq_right (by simp [south]), add_zero, eq, ← one,
        ← Finset.add_sum_erase _ _ hv]
      congr 1
      exact Finset.sum_congr rfl fun u hu => by simp [g, withPoles, (Finset.mem_erase.1 hu).1]
  have star : PLHomeomorphic ({y | 0 < y 0} ∩ (K.link v).suspension.space) ({z | 0 < z v} ∩ K.space) := by
    refine ⟨f, g, ?_, ?_, fun y hy => ⟨by simpa [f] using hy.1, (old hy).2.2⟩, fun z hz => ⟨hz.1, new hz⟩,
      fun y hy => ?_, fun z _ => ?_⟩
    · refine LinearMap.isPLOn ⟨⟨f, fun _ _ => ?_⟩, fun _ _ => ?_⟩ <;> ext u <;> obtain rfl | ne := eq_or_ne u v <;>
        simp [f, *]
    · refine LinearMap.isPLOn ⟨⟨g, fun _ _ => ?_⟩, fun _ _ => ?_⟩ <;> ext (_ | _ | u) <;> simp [g, withPoles] <;>
        obtain rfl | ne := eq_or_ne u v <;> simp [*]
    · obtain ⟨south, absent, -⟩ := old hy
      ext (_ | _ | u)
      · simp [f, g, withPoles]
      · exact south.symm
      · obtain rfl | ne := eq_or_ne u v <;> simp [f, g, withPoles, withoutPoles, *]
    · ext u
      obtain rfl | ne := eq_or_ne u v <;> simp [f, g, withPoles, withoutPoles, *]
  obtain ⟨χ, chart, centre⟩ := star.isPLManifold ((isFiniteDimensional _).mono Set.inter_subset_right)
    (K.isFiniteDimensional.mono Set.inter_subset_right) cone x ⟨(nonneg v).lt_of_ne' ne, σ, hσ, nonneg, zero, one⟩
  exact ⟨χ, chart.enlarge ⟨_, isOpen_lt continuous_const (continuous_apply v), rfl⟩, centre⟩

/-! ## The converse -/

open Set Metric

section Linear

variable {E : Type} [AddCommGroup E] [Module ℝ E] {m n : ℕ}

theorem IsConvexPolyhedron.convex {P : Set E} : IsConvexPolyhedron P → Convex ℝ P := by
  rintro ⟨s, rfl⟩
  simp only [ofPred_forall]
  exact convex_iInter₂ fun ℓ _ => (convex_Iic 0).affine_preimage ℓ

theorem isConvexPolyhedron_zero (s : Finset (Fin n)) : IsConvexPolyhedron {x : R n | ∀ i ∈ s, x i = 0} := by
  refine (congrArg _ (Set.ext fun x => ?_)).mp <|
    (isConvexPolyhedron_of_finset s fun i => (LinearMap.proj i : R n →ₗ[ℝ] ℝ).toAffineMap).inter
      (isConvexPolyhedron_of_finset s fun i => -(LinearMap.proj i : R n →ₗ[ℝ] ℝ).toAffineMap)
  simp [← forall_and, ← le_antisymm_iff]

/-- A linear map that is injective on a complex is a PL homeomorphism onto its image. -/
theorem SimplicialComplex.plHomeomorphic_of_bijOn {K : SimplicialComplex} (A : (ℕ → ℝ) →ₗ[ℝ] R m) {Y : Set (R m)}
    (h : BijOn A K.space Y) : PLHomeomorphic K.space Y := by
  classical
  obtain ⟨n, below⟩ := K.exists_verticesBelow
  let A' : R n →ₗ[ℝ] R m := A.comp pad
  have h' : BijOn A' (K.model n) Y := h.comp below.isPLHomeomorphism_pad.bijOn
  let g := Function.invFunOn A' (K.model n)
  refine .trans ⟨_, below.isPLHomeomorphism_truncate⟩
    ⟨A', g, A'.isPLOn, ?_, h'.mapsTo, h'.surjOn.mapsTo_invFunOn, h'.invOn_invFunOn⟩
  let simplex (σ : K.faces) : Set (R n) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i : Fin n, i.1 ∉ σ.1 → x i = 0}
  have sub (σ) : simplex σ ⊆ K.model n := fun x hx => ⟨hx.1, hx.2.1, σ, hx.2.2⟩
  have polyhedron (σ) : IsConvexPolyhedron (simplex σ) := by
    let total : R n →ᵃ[ℝ] ℝ := (∑ i, LinearMap.proj i : R n →ₗ[ℝ] ℝ).toAffineMap - AffineMap.const ℝ _ 1
    refine (congrArg _ (Set.ext fun x => ?_)).mp <|
      ((isConvexPolyhedron_of_finset Finset.univ fun i => -(LinearMap.proj i : R n →ₗ[ℝ] ℝ).toAffineMap).inter
        (isConvexPolyhedron_of_finset Finset.univ ![total, -total])).inter
        (isConvexPolyhedron_zero (Finset.univ.filter fun i : Fin n => i.1 ∉ σ.1))
    simp [simplex, total, Fin.forall_fin_two, ← le_antisymm_iff, and_assoc]
  have (σ : K.faces) := exists_affine_of_convex (f := g) (C := (A'.prod .id) '' simplex σ)
    ((polyhedron σ).convex.linear_image _) (by rintro _ ⟨x, hx, rfl⟩; exact h'.invOn_invFunOn.1 (sub σ hx))
  choose B b eq using this
  let back (σ) : R m →ᵃ[ℝ] R n := (B σ).toAffineMap + AffineMap.const ℝ _ (b σ)
  let piece (σ) : Set (R m) :=
    back σ ⁻¹' simplex σ ∩ (A'.toAffineMap.comp (back σ) - AffineMap.id ℝ (R m) : R m →ᵃ[ℝ] R m) ⁻¹'
      {x : R m | ∀ i ∈ Finset.univ, x i = 0}
  refine ⟨Finset.univ.image piece, fun y hy => ?_, Finset.forall_mem_image.2 fun σ _ =>
    ⟨((polyhedron σ).preimage _).inter ((isConvexPolyhedron_zero _).preimage _), back σ, fun y hy => ?_⟩⟩
  · obtain ⟨x, ⟨nonneg, one, σ, zero⟩, rfl⟩ := h'.surjOn hy
    have hx : x ∈ simplex σ := ⟨nonneg, one, zero⟩
    have : back σ (A' x) = x := (eq σ _ ⟨x, hx, rfl⟩).symm
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ σ), by rwa [mem_preimage, this], fun i _ => by simp [this]⟩
  · have : A' (back σ y) = y := funext fun i => by simpa [sub_eq_zero] using hy.2.2 i (Finset.mem_univ _)
    conv_lhs => rw [← this]
    exact h'.invOn_invFunOn.1 (sub σ hy.2.1)

end Linear

section Star

variable {K : SimplicialComplex} {v n : ℕ}

/-- Changing the weights of the vertices moves each simplex onto itself. -/
noncomputable def reweight (n : ℕ) (w c : ℕ → ℝ) : ℕ → ℝ := (∑ u ∈ Finset.range n, c u * w u)⁻¹ • (c * w)

theorem SimplicialComplex.VerticesBelow.bijOn_reweight (below : K.VerticesBelow n) {w : ℕ → ℝ} (pos : ∀ u, 0 < w u) :
    BijOn (reweight n w) K.space K.space := by
  have total {w : ℕ → ℝ} (pos : ∀ u, 0 < w u) {c} (hc : c ∈ K.space) : 0 < ∑ u ∈ Finset.range n, c u * w u := by
    obtain ⟨nonneg, one, -⟩ := below.mem_space.1 hc
    obtain ⟨u, hu, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
    exact Finset.sum_pos' (fun u _ => mul_nonneg (nonneg u) (pos u).le) ⟨u, hu, mul_pos ((nonneg u).lt_of_ne' ne) (pos u)⟩
  have maps {w : ℕ → ℝ} (pos : ∀ u, 0 < w u) : MapsTo (reweight n w) K.space K.space := fun c hc => by
    have := total pos hc
    obtain ⟨nonneg, -, σ, hσ, zero⟩ := below.mem_space.1 hc
    refine below.mem_space.2 ⟨fun u => mul_nonneg (inv_pos.2 this).le (mul_nonneg (nonneg u) (pos u).le), ?_, σ, hσ,
      fun u hu => by simp [reweight, zero u hu]⟩
    simp [reweight, ← Finset.mul_sum, this.ne']
  have left {w : ℕ → ℝ} (pos : ∀ u, 0 < w u) : LeftInvOn (reweight n w⁻¹) (reweight n w) K.space := fun c hc => by
    have := total pos hc
    funext u
    simp [reweight, mul_assoc, (pos _).ne', ← Finset.mul_sum, (below.mem_space.1 hc).2.1, this.ne']
  have inv (u) : 0 < w⁻¹ u := inv_pos.2 (pos u)
  exact InvOn.bijOn ⟨left pos, by simpa using left inv⟩ (maps pos) (maps inv)

/-- The projection from the vertex `v` to the opposite faces. -/
noncomputable def awayFrom (v : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := (1 - x v)⁻¹ • Function.update x v 0

theorem eq_single_of_one_le {x : ℕ → ℝ} (hx : x ∈ K.space) (le : 1 ≤ x v) : x = Pi.single v 1 := by
  obtain ⟨σ, -, nonneg, zero, one⟩ := hx
  have hv : v ∈ σ := by_contra fun h => by linarith [zero v h]
  rw [← Finset.add_sum_erase _ _ hv] at one
  have rest := Finset.sum_nonneg fun u (_ : u ∈ σ.erase v) => nonneg u
  funext u
  obtain rfl | ne := eq_or_ne u v
  · simp only [Pi.single_eq_same]; linarith
  · rw [Pi.single_eq_of_ne ne]
    exact by_contra fun h => h <| (Finset.sum_eq_zero_iff_of_nonneg fun u _ => nonneg u).1 (by linarith) u
      (Finset.mem_erase.2 ⟨ne, by_contra fun no => h (zero u no)⟩)

theorem awayFrom_mem {x : ℕ → ℝ} (hx : x ∈ K.space) (pos : 0 < x v) (lt : x v < 1) : awayFrom v x ∈ (K.link v).space := by
  obtain ⟨σ, hσ, nonneg, zero, one⟩ := hx
  have hv : v ∈ σ := by_contra fun h => pos.ne' (zero v h)
  have gap := sub_pos.2 lt
  refine ⟨σ.erase v, Finset.mem_image.2 ⟨σ, Finset.mem_filter.2 ⟨hσ, hv⟩, rfl⟩, fun u => ?_, fun u hu => ?_, ?_⟩
  · obtain rfl | ne := eq_or_ne u v
    · simp [awayFrom]
    · simpa [awayFrom, ne] using mul_nonneg (inv_pos.2 gap).le (nonneg u)
  · obtain rfl | ne := eq_or_ne u v
    · simp [awayFrom]
    · simp [awayFrom, ne, zero u (by simpa [ne] using hu)]
  · rw [← Finset.add_sum_erase _ _ hv] at one
    rw [Finset.sum_congr rfl (g := fun u => (1 - x v)⁻¹ * x u) fun u hu => by simp [awayFrom, (Finset.mem_erase.1 hu).1],
      ← Finset.mul_sum, eq_sub_of_add_eq' one, inv_mul_cancel₀ gap.ne']

theorem segment_mem {z : ℕ → ℝ} (hz : z ∈ (K.link v).space) :
    z v = 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, Pi.single v 1 + s • (z - Pi.single v 1) ∈ K.space := by
  obtain ⟨τ, hτ, nonneg, zero, one⟩ := hz
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hτ
  obtain ⟨face, hv⟩ := Finset.mem_filter.1 hσ
  have apex := zero v (Finset.notMem_erase v σ)
  refine ⟨apex, fun s hs => ⟨σ, face, fun u => ?_, fun u hu => ?_, ?_⟩⟩
  · obtain rfl | ne := eq_or_ne u v
    · simpa [apex] using hs.2
    · simpa [ne] using mul_nonneg hs.1 (nonneg u)
  · have ne : u ≠ v := fun h => hu (h ▸ hv)
    simp [ne, zero u (by simp [hu])]
  · rw [Finset.sum_erase _ apex] at one
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, one, Pi.single_apply, hv]

end Star

/-- **The link of a vertex of a PL manifold is PL homeomorphic to the surface of a cube.** Near the vertex a chart takes rays
to rays, so it matches a small cube with the link radially. This map is not piecewise linear, but it takes the simplices of
a fine triangulation to simplices. -/
theorem IsPLManifold.plHomeomorphic_link {K : SimplicialComplex} {n v : ℕ} (h : IsPLManifold n K.space)
    (hv : {v} ∈ K.faces) : PLHomeomorphic (K.link v).space {y : R n | ‖y‖ = 1} := by
  classical
  obtain ⟨χ, chart, centre⟩ := h (Pi.single v 1)
    ⟨{v}, hv, by simp [Pi.single_apply, ite_nonneg], by simp +contextual, by simp⟩
  have emb := chart.isOpenEmb K.isFiniteDimensional
  obtain ⟨pieces, cover, affine⟩ := chart.choose_spec.2.isPLOn
  choose! polyhedron A eq using affine
  choose! H describes using polyhedron
  -- Closed cells lie in the pieces.
  let L₀ := (pieces.biUnion H).toList
  have piece {L : List (R n →ᵃ[ℝ] ℝ)} (sub : L₀ ⊆ L) {x} (hx : x ∈ ball (0 : R n) 1) :
      ∃ A : R n →ᵃ[ℝ] ℕ → ℝ, EqOn χ A (ball 0 1 ∩ closedCell L x) := by
    obtain ⟨P, hP, mem⟩ := cover x hx
    refine ⟨A P, (eq P hP).mono (inter_subset_inter_right _ fun y hy => ?_)⟩
    rw [describes P hP] at mem ⊢
    exact fun a ha => not_lt.1 fun pos => (mem a ha).not_gt <|
      (hy a (sub (Finset.mem_toList.2 (Finset.mem_biUnion.2 ⟨P, hP, ha⟩)))).2 pos
  -- A small cube, in which the chart takes rays to rays.
  obtain ⟨ε, pos, small⟩ : ∃ ε > 0, ∀ y : R n, ‖y‖ ≤ ε → y ∈ ball 0 1 ∧ 0 ∈ closedCell L₀ y ∧ 0 < χ y v := by
    have near := ball_mem_nhds (0 : R n) one_pos
    have : ∀ᶠ y in nhds 0, 0 < χ y v :=
      ((continuous_apply v).continuousAt.comp (emb.continuousOn.continuousAt near)).eventually_const_lt (by simp [centre])
    obtain ⟨ε, pos, sub⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem near ((eventually_mem_closedCell L₀ 0).and this))
    exact ⟨ε, pos, fun y hy => sub (mem_closedBall_zero_iff.2 hy)⟩
  have ray {y : R n} (hy : ‖y‖ ≤ ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      χ (t • y) = Pi.single v 1 + t • (χ y - Pi.single v 1) := by
    obtain ⟨inside, zero, -⟩ := small y hy
    obtain ⟨A, eq⟩ := piece (List.Subset.refl _) inside
    have origin : (0 : R n) ∈ ball 0 1 ∩ closedCell L₀ y := ⟨mem_ball_self one_pos, zero⟩
    have far : y ∈ ball 0 1 ∩ closedCell L₀ y := ⟨inside, mem_closedCell_self⟩
    rw [eq (((convex_ball 0 1).inter convex_closedCell).smul_mem_of_zero_mem origin far ht), ← centre, eq origin, eq far,
      add_comm, ← AffineMap.lineMap_apply_module', ← A.apply_lineMap, AffineMap.lineMap_apply_module', sub_zero, add_zero]
  let S : Set (R n) := {y | ‖y‖ = ε}
  have inK {y} (hy : y ∈ S) := emb.mapsTo (small y hy.le).1
  have gap {y} (hy : y ∈ S) : 0 < 1 - χ y v := sub_pos.2 <| not_le.1 fun le => by
    have := emb.injOn (small y hy.le).1 (mem_ball_self one_pos) ((eq_single_of_one_le (inK hy) le).trans centre.symm)
    exact pos.ne' (hy.symm.trans (by simp [this]))
  have polar {y} (hy : y ∈ S) : χ y - Pi.single v 1 = (1 - χ y v) • (awayFrom v (χ y) - Pi.single v 1) := by
    funext u
    obtain rfl | ne := eq_or_ne u v <;> simp [awayFrom, (gap hy).ne', *]
  -- The radial map.
  have radial : BijOn (awayFrom v ∘ χ) S (K.link v).space := by
    refine ⟨fun y hy => awayFrom_mem (inK hy) (small y hy.le).2.2 (sub_pos.1 (gap hy)), fun y hy y' hy' same => ?_,
      fun z hz => ?_⟩
    · wlog le : 1 - χ y v ≤ 1 - χ y' v generalizing y y'
      · exact (this _ hy' _ hy same.symm (le_of_not_ge le)).symm
      have ht : (1 - χ y v) / (1 - χ y' v) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (gap hy).le (gap hy').le, (div_le_one (gap hy')).2 le⟩
      generalize scale : (1 - χ y v) / (1 - χ y' v) = t at ht
      have norm : ‖t • y'‖ = t * ε := by rw [norm_smul, Real.norm_of_nonneg ht.1, hy']
      have : t • y' = y := emb.injOn (small _ (norm.trans_le (mul_le_of_le_one_left pos.le ht.2))).1 (small y hy.le).1 <| by
        rw [ray hy'.le ht, polar hy', smul_smul, ← scale, div_mul_cancel₀ _ (gap hy').ne',
          ← show awayFrom v (χ y) = awayFrom v (χ y') from same, ← polar hy, add_sub_cancel]
      obtain rfl : t = 1 := mul_right_cancel₀ pos.ne' (by rw [← norm, this, hy, one_mul])
      rw [← this, one_smul]
    · obtain ⟨apex, segment⟩ := segment_mem hz
      have sub : ball (0 : R n) ε ⊆ ball 0 1 := fun y hy => (small y (mem_ball_zero_iff.1 hy).le).1
      obtain ⟨V, hV, image⟩ := emb.isOpenIn _ (.of_isOpen isOpen_ball sub)
      have start : Pi.single v 1 ∈ V := (image.subset ⟨0, mem_ball_self pos, centre⟩).1
      have : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), Pi.single v 1 + s • (z - Pi.single v 1) ∈ V :=
        nhdsWithin_le_nhds <| ContinuousAt.eventually_mem (by fun_prop) (by simpa using hV.mem_nhds start)
      obtain ⟨s, mem, hs⟩ := (this.and (Ioc_mem_nhdsGT one_pos)).exists
      obtain ⟨y, hy, eq⟩ := image.superset ⟨mem, segment s ⟨hs.1.le, hs.2⟩⟩
      have ne : 0 < ‖y‖ := norm_pos_iff.2 fun zero => by simpa [zero, centre, apex, hs.1.ne'] using congrFun eq v
      have out : (ε / ‖y‖) • y ∈ S := by
        show _ = _
        rw [norm_smul, Real.norm_of_nonneg (div_pos pos ne).le, div_mul_cancel₀ _ ne.ne']
      refine ⟨_, out, ?_⟩
      have := ray out.le (t := ‖y‖ / ε) ⟨(div_pos ne pos).le, (div_le_one pos).2 (mem_ball_zero_iff.1 hy).le⟩
      rw [smul_smul, div_mul_div_cancel₀ pos.ne', div_self ne.ne', one_smul, eq, add_right_inj, polar out, smul_smul] at this
      have scale := congrFun this v
      simp only [Pi.smul_apply, Pi.sub_apply, apex, awayFrom, Function.update_self, smul_eq_mul, mul_zero,
        Pi.single_eq_same, zero_sub, mul_neg, mul_one, neg_inj] at scale
      rw [← scale] at this
      exact (sub_left_injective (smul_right_injective _ hs.1.ne' this)).symm
  -- A triangulation of the surface, on whose simplices the chart is affine.
  let side (s : ℝ) (i : Fin n) : R n →ᵃ[ℝ] ℝ := s • (LinearMap.proj i : R n →ₗ[ℝ] ℝ).toAffineMap - AffineMap.const ℝ _ ε
  let L := L₀ ++ (List.ofFn (side 1) ++ List.ofFn (side (-1)))
  have cells : IsUnionOfCells L S := fun x hx y hy => by
    have up (i) := hy.1 (side 1 i) (by simp [L])
    have down (i) := hy.1 (side (-1) i) (by simp [L])
    simp only [form, side, id] at up down
    simp at up down
    refine le_antisymm ((pi_norm_le_iff_of_nonneg pos.le).2 fun i => ?_) (not_lt.1 fun lt => hx.not_lt ?_)
    · have := abs_le.1 ((norm_le_pi_norm x i).trans hx.le)
      exact abs_le.2 ⟨by have := (down i).2; grind, by have := (up i).2; grind⟩
    · refine (pi_norm_lt_iff pos).2 fun i => ?_
      have := abs_lt.1 ((norm_le_pi_norm y i).trans_lt lt)
      exact abs_lt.2 ⟨by have := (down i).1; grind, by have := (up i).1; grind⟩
  have compact : IsCompact S := by simpa [sphere] using isCompact_sphere (0 : R n) ε
  obtain ⟨m, p, represents⟩ : ∃ m p, Represents L S m p := by
    obtain ⟨P, mem, all, distinct⟩ := exists_representatives L S
    have get {u} (hu : u < P.toList.length) : P.toList[u] ∈ P := Finset.mem_toList.1 (List.getElem_mem hu)
    refine ⟨P.toList.length, (P.toList.getD · 0), ?_, fun x hx => ?_, ?_⟩ <;> simp only [List.mem_range]
    · exact fun u hu => List.getD_eq_getElem _ _ hu ▸ mem _ (get hu)
    · obtain ⟨q, hq, hx⟩ := all x hx
      obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 hq)
      exact ⟨u, hu, List.getD_eq_getElem _ _ hu ▸ hx⟩
    · intro u hu u' hu' h
      rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hu'] at h
      exact (List.Nodup.getElem_inj_iff P.nodup_toList).1 (distinct _ (get hu) _ (get hu') h)
  have bij := represents.bijOn Subset.rfl cells compact
  have inS {u} (hu : u ∈ Finset.range m) : p u ∈ S := represents.mem u (by simpa using hu)
  have average {c} (hc : c ∈ (barycentric L S m p).space) : χ (combination m p c) = ∑ u ∈ Finset.range m, c u • χ (p u) := by
    obtain ⟨c', hc', same, support⟩ := represents.exists_weights Subset.rfl cells compact (bij.mapsTo hc)
    obtain rfl := bij.injOn hc' hc same
    obtain ⟨A, eq⟩ := piece (L := L) (List.subset_append_left ..) (small _ (bij.mapsTo hc).le).1
    have one := (mem_space_barycentric.1 hc).2
    obtain ⟨B, b, decomp⟩ : ∃ (B : R n →ₗ[ℝ] ℕ → ℝ) (b : ℕ → ℝ), ∀ x, A x = B x + b := ⟨_, _, congrFun A.decomp⟩
    rw [eq ⟨(small _ (bij.mapsTo hc).le).1, mem_closedCell_self⟩, Finset.sum_congr rfl (g := fun u => c' u • A (p u))]
    · simp [decomp, combination, Finset.sum_add_distrib, ← Finset.sum_smul, one]
    · intro u hu
      by_cases zero : c' u = 0
      · simp [zero]
      · rw [eq ⟨(small _ (inS hu).le).1, support u zero⟩]
  -- The linear map with the same values at the vertices.
  let linear {F : Type} [AddCommGroup F] [Module ℝ F] (q : ℕ → F) : (ℕ → ℝ) →ₗ[ℝ] F :=
    ∑ u ∈ Finset.range m, (LinearMap.proj u : (ℕ → ℝ) →ₗ[ℝ] ℝ).smulRight (q u)
  let w (u : ℕ) : ℝ := if u ∈ Finset.range m then 1 - χ (p u) v else 1
  have straight : BijOn (linear fun u => awayFrom v (χ (p u))) (barycentric L S m p).space (K.link v).space := by
    have reweights := (verticesBelow_barycentric (L := L) (C := S) (n := m) (p := p)).bijOn_reweight (w := w) fun u => by
      unfold w; split_ifs with hu; exacts [gap (inS hu), one_pos]
    have : BijOn ((linear fun u => awayFrom v (χ (p u))) ∘ reweight m w) _ _ := (radial.comp bij).congr fun c hc => by
      have total : ∑ u ∈ Finset.range m, c u * w u = 1 - χ (combination m p c) v := by
        rw [Finset.sum_congr rfl (g := fun u => c u - c u * χ (p u) v) fun u hu => by simp only [w, ite_eq_left hu]; ring,
          Finset.sum_sub_distrib, (mem_space_barycentric.1 hc).2, average hc]
        simp
      simp only [Function.comp, reweight, map_smul, total, awayFrom]
      congr 1
      funext x
      simp only [linear, average hc, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
      obtain rfl | ne := eq_or_ne x v
      · simp
      · rw [Function.update_of_ne ne, Finset.sum_apply]
        exact Finset.sum_congr rfl fun u hu => by
          simp [w, Finset.mem_range.1 hu, ne, mul_assoc, (gap (inS hu)).ne']
    exact (this.comp (reweights.symm reweights.invOn_invFunOn.symm)).congr fun c hc =>
      congrArg _ (reweights.invOn_invFunOn.2 hc)
  obtain ⟨k, below⟩ := (K.link v).exists_verticesBelow
  have toLink := plHomeomorphic_of_bijOn ((truncate k).comp _) (below.isPLHomeomorphism_truncate.bijOn.comp straight)
  have toCube := plHomeomorphic_of_bijOn (linear p) (bij.congr fun c _ => by simp [linear, combination])
  have rescale : PLHomeomorphic {y : R n | ‖y‖ = 1} S := ⟨_, by
    convert (isPLHomeomorphism_similarity (0 : R n) pos.ne').subset (subset_univ {y | ‖y‖ = 1})
    refine Set.ext fun y => ⟨fun hy => ⟨ε⁻¹ • y, ?_, by simp [pos.ne']⟩, ?_⟩
    · simp [norm_smul, abs_of_pos pos, show ‖y‖ = ε from hy, pos.ne']
    · rintro ⟨y, hy, rfl⟩
      simp [S, norm_smul, abs_of_pos pos, show ‖y‖ = 1 from hy]⟩
  exact (PLHomeomorphic.trans ⟨_, below.isPLHomeomorphism_truncate⟩ toLink.symm).trans (toCube.trans rescale.symm)

/-- So the link is a PL sphere, as is seen by comparing with a vertex of the boundary of a simplex. -/
theorem IsPLManifold.link {K : SimplicialComplex} {n v : ℕ} (h : IsPLManifold (n + 1) K.space) (hv : {v} ∈ K.faces) :
    PLHomeomorphic (K.link v).space (standardSphere n) := by
  have simplex : (simplexBoundary (n + 2)).link (n + 2) = simplexBoundary (n + 1) := by
    ext σ
    simp only [SimplicialComplex.link, simplexBoundary, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨τ, ⟨⟨sub, card⟩, mem⟩, rfl⟩
      refine ⟨fun u hu => ?_, by rw [Finset.card_erase_of_mem mem]; omega⟩
      have := Finset.mem_range.1 (sub (Finset.mem_of_mem_erase hu))
      have := Finset.ne_of_mem_erase hu
      exact Finset.mem_range.2 (by omega)
    · rintro ⟨sub, card⟩
      have new : n + 2 ∉ σ := fun h => by simpa using sub h
      exact ⟨insert (n + 2) σ, ⟨⟨by rw [Finset.range_add_one]; exact Finset.insert_subset_insert _ sub,
        by rw [Finset.card_insert_of_notMem new]; omega⟩, Finset.mem_insert_self ..⟩, Finset.erase_insert new⟩
  have := (isPLManifold_standardSphere (n + 1)).plHomeomorphic_link (v := n + 2) (by simp [simplexBoundary])
  rw [simplex] at this
  exact (h.plHomeomorphic_link hv).trans this.symm

/-- **The PL manifolds are the combinatorial manifolds.** -/
theorem isPLManifold_iff_links {K : SimplicialComplex} {n : ℕ} : IsPLManifold (n + 1) K.space ↔
    ∀ v, {v} ∈ K.faces → PLHomeomorphic (K.link v).space (standardSphere n) :=
  ⟨fun h _ => h.link, isPLManifold_of_links⟩

end FourSphere
