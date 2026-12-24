import FourSphere.Topology.OpenEmbedding

/-!
# Piecewise linear maps and charts: the basic facts

PL maps can be composed and are continuous, and PL homeomorphisms carry charts to charts.
-/
namespace FourSphere

open Set Metric Filter Topology

variable {E F H : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup H] [Module ℝ H]
  {f f' : E → F} {g : F → H} {X X' : Set E} {Y : Set F} {Z : Set H} {n : ℕ}

/-! ## Composition -/

theorem isConvexPolyhedron_of_finset {ι : Type} (s : Finset ι) (h : ι → E →ᵃ[ℝ] ℝ) :
    IsConvexPolyhedron {x | ∀ i ∈ s, h i x ≤ 0} := by
  classical
  exact ⟨s.image h, by simp⟩

theorem IsConvexPolyhedron.inter : IsConvexPolyhedron X → IsConvexPolyhedron X' → IsConvexPolyhedron (X ∩ X') := by
  classical
  rintro ⟨s, rfl⟩ ⟨s', rfl⟩
  exact ⟨s ∪ s', Set.ext fun _ => Finset.forall_mem_union.symm⟩

theorem IsConvexPolyhedron.preimage (A : E →ᵃ[ℝ] F) : IsConvexPolyhedron Y → IsConvexPolyhedron (A ⁻¹' Y) := by
  rintro ⟨s, rfl⟩
  exact isConvexPolyhedron_of_finset s (·.comp A)

theorem _root_.AffineMap.isPLOn (A : E →ᵃ[ℝ] F) : IsPLOn A X :=
  ⟨{univ}, by simp, fun P hP => ⟨⟨∅, by simpa using hP⟩, A, fun _ _ => rfl⟩⟩

theorem _root_.LinearMap.isPLOn (A : E →ₗ[ℝ] F) : IsPLOn A X := A.toAffineMap.isPLOn

theorem IsPLOn.mono (h : IsPLOn f X) (sub : X' ⊆ X) : IsPLOn f X' :=
  h.imp fun _ h => ⟨fun x hx => h.1 x (sub hx), fun P hP =>
    let ⟨convex, A, eq⟩ := h.2 P hP
    ⟨convex, A, eq.mono (inter_subset_inter_left P sub)⟩⟩

theorem IsPLOn.comp (hg : IsPLOn g Y) (hf : IsPLOn f X) (maps : MapsTo f X Y) : IsPLOn (g ∘ f) X := by
  classical
  obtain ⟨s, cover, h⟩ := hf
  obtain ⟨s', cover', h'⟩ := hg
  choose! convex A eq using h
  refine ⟨.image₂ (fun P Q => P ∩ A P ⁻¹' Q) s s', fun x hx => ?_, Finset.forall_mem_image₂.2 fun P hP Q hQ => ?_⟩
  · obtain ⟨P, hP, mem⟩ := cover x hx
    obtain ⟨Q, hQ, mem'⟩ := cover' _ (maps hx)
    exact ⟨_, Finset.mem_image₂_of_mem hP hQ, mem, by rwa [eq P hP ⟨hx, mem⟩] at mem'⟩
  · obtain ⟨convex', B, eq'⟩ := h' Q hQ
    refine ⟨(convex P hP).inter (convex'.preimage _), B.comp (A P), fun x ⟨hx, mem, mem'⟩ => ?_⟩
    have e := eq P hP ⟨hx, mem⟩
    exact (eq' ⟨maps hx, by rwa [e]⟩).trans (congrArg B e)

namespace IsPLHomeomorphism

theorem isPLOn (h : IsPLHomeomorphism f X Y) : IsPLOn f X := let ⟨_, h, _⟩ := h; h

theorem bijOn (h : IsPLHomeomorphism f X Y) : BijOn f X Y := let ⟨_, _, _, maps, maps', inv⟩ := h; inv.bijOn maps maps'

theorem comp (hg : IsPLHomeomorphism g Y Z) (hf : IsPLHomeomorphism f X Y) : IsPLHomeomorphism (g ∘ f) X Z := by
  obtain ⟨f', hf, hf', mf, mf', invf⟩ := hf
  obtain ⟨g', hg, hg', mg, mg', invg⟩ := hg
  exact ⟨f' ∘ g', hg.comp hf mf, hf'.comp hg' mg', mg.comp mf, mf'.comp mg', invf.comp invg mf mg'⟩

theorem subset (h : IsPLHomeomorphism f X Y) (sub : X' ⊆ X) : IsPLHomeomorphism f X' (f '' X') := by
  obtain ⟨g, hf, hg, maps, -, inv⟩ := h
  refine ⟨g, hf.mono sub, hg.mono ?_, mapsTo_image _ _, ?_, fun x hx => inv.1 (sub hx), ?_⟩ <;> rintro _ ⟨x, hx, rfl⟩
  · exact maps (sub hx)
  · rwa [inv.1 (sub hx)]
  · rw [inv.1 (sub hx)]

end IsPLHomeomorphism

theorem isPLHomeomorphism_similarity (c : E) {ε : ℝ} (ne : ε ≠ 0) : IsPLHomeomorphism (fun x => c + ε • x) univ univ :=
  ⟨fun x => ε⁻¹ • (x - c), (AffineMap.const ℝ E c + ε • AffineMap.id ℝ E).isPLOn,
    (ε⁻¹ • (AffineMap.id ℝ E - AffineMap.const ℝ E c)).isPLOn,
    mapsTo_univ _ _, mapsTo_univ _ _, fun _ _ => by simp [ne], fun _ _ => by simp [ne]⟩

theorem PLHomeomorphic.refl (X : Set E) : PLHomeomorphic X X :=
  have : IsPLOn id X := (AffineMap.id ℝ E).isPLOn
  ⟨id, id, this, this, mapsTo_id X, mapsTo_id X, fun _ _ => rfl, fun _ _ => rfl⟩

theorem PLHomeomorphic.symm : PLHomeomorphic X Y → PLHomeomorphic Y X
  | ⟨f, g, hf, hg, maps, maps', inv⟩ => ⟨g, f, hg, hf, maps', maps, inv.symm⟩

theorem PLHomeomorphic.trans : PLHomeomorphic X Y → PLHomeomorphic Y Z → PLHomeomorphic X Z
  | ⟨_, hf⟩, ⟨_, hg⟩ => ⟨_, hg.comp hf⟩

/-! ## Continuity -/

variable [TopologicalSpace E]

/-- The set lies in a subspace of finite dimension that has its usual topology. -/
def IsFiniteDimensional (X : Set E) : Prop :=
  ∃ (n : ℕ) (ρ : E → R n) (ι : R n →ₗ[ℝ] E), Continuous ρ ∧ ∀ x ∈ X, ι (ρ x) = x

theorem IsFiniteDimensional.mono (h : IsFiniteDimensional X) (sub : X' ⊆ X) : IsFiniteDimensional X' :=
  let ⟨n, ρ, ι, cont, eq⟩ := h
  ⟨n, ρ, ι, cont, fun x hx => eq x (sub hx)⟩

theorem IsFiniteDimensional.euclidean (X : Set (R n)) : IsFiniteDimensional X :=
  ⟨n, id, .id, continuous_id, fun _ _ => rfl⟩

variable [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

theorem IsFiniteDimensional.continuous_affine (finite : IsFiniteDimensional X) (A : E →ᵃ[ℝ] F) :
    Continuous fun x : X => A x := by
  obtain ⟨n, ρ, ι, cont, back⟩ := finite
  have := AffineMap.continuous_linear_iff.1 (A.comp ι.toAffineMap).linear.continuous_on_pi
  exact (this.comp (cont.comp continuous_subtype_val)).congr fun x => congrArg A (back x x.2)

/-- A PL map is continuous, since it is pasted together from affine maps on finitely many closed sets. -/
theorem IsPLOn.continuousOn (h : IsPLOn f X) (finite : IsFiniteDimensional X) : ContinuousOn f X := by
  obtain ⟨pieces, cover, h⟩ := h
  refine continuousOn_iff_continuous_domRestrict.2 <|
    (locallyFinite_of_finite fun P : pieces => {x : X | ↑x ∈ P.1}).continuous ?_ (fun P => ?_) fun P => ?_
  · exact iUnion_eq_univ_iff.2 fun x => let ⟨P, hP, mem⟩ := cover x x.2; ⟨⟨P, hP⟩, mem⟩
  · obtain ⟨s, eq⟩ := (h P P.2).1
    rw [show {x : X | ↑x ∈ P.1} = ⋂ ℓ ∈ s, {x : X | ℓ x ≤ 0} by ext; simp [eq]]
    exact isClosed_biInter fun ℓ _ => isClosed_le (finite.continuous_affine ℓ) continuous_const
  · obtain ⟨A, eq⟩ := (h P P.2).2
    exact (finite.continuous_affine A).continuousOn.congr fun x hx => eq ⟨x.2, hx⟩

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- A PL homeomorphism is a homeomorphism. -/
theorem IsPLHomeomorphism.isOpenEmb (h : IsPLHomeomorphism f X Y) (hX : IsFiniteDimensional X)
    (hY : IsFiniteDimensional Y) : IsOpenEmb f X Y :=
  let ⟨_, hf, hg, maps, maps', inv⟩ := h
  .of_inverse (hf.continuousOn hX) (hg.continuousOn hY) maps maps' inv.1 inv.2 (.refl Y)

theorem PLHomeomorphic.nonempty_homeomorph (h : PLHomeomorphic X Y) (hX : IsFiniteDimensional X)
    (hY : IsFiniteDimensional Y) : Nonempty (X ≃ₜ Y) :=
  let ⟨f, g, hf, hg, maps, maps', inv⟩ := h
  ⟨⟨fun x => ⟨f x, maps x.2⟩, fun y => ⟨g y, maps' y.2⟩,
      fun x => Subtype.ext (inv.1 x.2), fun y => Subtype.ext (inv.2 y.2)⟩,
    ((hf.continuousOn hX).comp_continuous continuous_subtype_val Subtype.property).subtype_mk _,
    ((hg.continuousOn hY).comp_continuous continuous_subtype_val Subtype.property).subtype_mk _⟩

/-! ## Charts -/

variable {χ : R n → E}

theorem IsChart.isOpenEmb (h : IsChart χ X) (hX : IsFiniteDimensional X) : IsOpenEmb χ (ball 0 1) X :=
  let ⟨_, hU, h⟩ := h
  (h.isOpenEmb (.euclidean _) (hX.mono hU.subset)).enlarge hU

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
theorem IsChart.enlarge (h : IsChart χ X') (isOpen : IsOpenIn X' X) : IsChart χ X :=
  h.imp fun _ h => ⟨h.1.trans isOpen, h.2⟩

theorem IsPLHomeomorphism.isChart (h : IsPLHomeomorphism f X Y) (hX : IsFiniteDimensional X)
    (hY : IsFiniteDimensional Y) (chart : IsChart χ X) : IsChart (f ∘ χ) Y :=
  let ⟨U, hU, chart⟩ := chart
  ⟨f '' U, (h.isOpenEmb hX hY).isOpenIn U hU, (h.subset hU.subset).comp chart⟩

theorem PLHomeomorphic.isPLManifold (h : PLHomeomorphic X Y) (hX : IsFiniteDimensional X) (hY : IsFiniteDimensional Y)
    (manifold : IsPLManifold n X) : IsPLManifold n Y := fun y hy => by
  obtain ⟨f, h⟩ := h
  obtain ⟨x, hx, rfl⟩ := h.bijOn.surjOn hy
  obtain ⟨χ, chart, rfl⟩ := manifold x hx
  exact ⟨_, h.isChart hX hY chart, rfl⟩

theorem similarity_mapsTo (c : R n) {ε r : ℝ} (pos : 0 < ε) :
    MapsTo (fun y => c + ε • y) (ball 0 r) (ball c (ε * r)) := fun y hy => by
  rw [mem_ball_zero_iff] at hy
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg pos.le]
  nlinarith

theorem isOpenEmb_similarity (c : R n) {ε r : ℝ} (pos : 0 < ε) {U : Set (R n)} (sub : ball c (ε * r) ⊆ U) :
    IsOpenEmb (fun y => c + ε • y) (ball 0 r) U :=
  (((isPLHomeomorphism_similarity c pos.ne').isOpenEmb (.euclidean _) (.euclidean _)).restrict
    (.of_isOpen isOpen_ball (subset_univ _))).codRestrict (subset_univ _) fun _ hy => sub (similarity_mapsTo c pos hy)

/-- A cube is a chart of every set that contains it. -/
theorem isChart_similarity (c : R n) {ε : ℝ} (pos : 0 < ε) {U : Set (R n)} (sub : ball c ε ⊆ U) :
    IsChart (fun y => c + ε • y) U :=
  ⟨_, (isOpenEmb_similarity c pos (r := 1) (by rwa [mul_one])).isOpenIn_image,
    (isPLHomeomorphism_similarity c pos.ne').subset (subset_univ _)⟩

theorem isPLManifold_of_isOpen {U : Set (R n)} (h : IsOpen U) : IsPLManifold n U := fun c hc =>
  let ⟨_, pos, sub⟩ := Metric.isOpen_iff.1 h c hc
  ⟨_, isChart_similarity c pos sub, by simp⟩

/-- An open subset of a manifold is a manifold. -/
theorem IsPLManifold.of_isOpenIn (h : IsPLManifold n X) (hX : IsFiniteDimensional X) (isOpen : IsOpenIn X' X) :
    IsPLManifold n X' := fun x hx => by
  obtain ⟨χ, chart, rfl⟩ := h x (isOpen.subset hx)
  have emb := chart.isOpenEmb hX
  have hV := isOpenIn_preimage emb.continuousOn emb.mapsTo isOpen
  have image := ((emb.restrict hV).codRestrict isOpen.subset fun _ h => h.1).isOpenIn_image
  obtain ⟨ψ, small, centre⟩ := isPLManifold_of_isOpen (hV.isOpen isOpen_ball) 0 ⟨hx, mem_ball_self one_pos⟩
  obtain ⟨_, -, chart⟩ := chart
  exact ⟨χ ∘ ψ,
    ((chart.subset hV.subset).isChart (.euclidean _) (hX.mono (image.trans isOpen).subset) small).enlarge image,
    congrArg χ centre⟩

/-! ## Dimension -/

theorem IsConvexPolyhedron.isClosed {ι : Type} [Fintype ι] {P : Set (ι → ℝ)} : IsConvexPolyhedron P → IsClosed P := by
  rintro ⟨s, rfl⟩
  simp only [ofPred_forall]
  exact isClosed_biInter fun ℓ _ => isClosed_le ℓ.continuous_of_finiteDimensional continuous_const

/-- An injective PL map cannot lower the dimension, because it is affine on some ball. -/
theorem IsPLOn.dimension_le {m : ℕ} {f : R m → R n} {U : Set (R m)} (h : IsPLOn f U) (inj : InjOn f U) (hU : IsOpen U)
    (ne : U.Nonempty) : m ≤ n := by
  obtain ⟨pieces, cover, h⟩ := h
  have dense := dense_sUnion_interior_of_closed (S := insert Uᶜ (pieces : Set (Set (R m))))
    (forall_mem_insert.2 ⟨hU.isClosed_compl, fun P hP => (h P hP).1.isClosed⟩) (pieces.countable_toSet.insert _)
    (sUnion_eq_univ_iff.2 fun x => exists_mem_insert.2 (not_or_of_imp (cover x)))
  obtain ⟨x, inside, hx⟩ := dense.exists_mem_open hU ne
  obtain ⟨P, rfl | hP, inside⟩ := mem_iUnion₂.1 inside
  · exact (interior_subset inside hx).elim
  obtain ⟨-, A, eq⟩ := h P hP
  have near : U ∩ P ∈ 𝓝 x := inter_mem (hU.mem_nhds hx) (mem_interior_iff_mem_nhds.1 inside)
  have : Function.Injective A.linear := (injective_iff_map_eq_zero _).2 fun v zero => by
    have line : Continuous fun t : ℝ => t • v + x := by fun_prop
    obtain ⟨t, pos, mem⟩ : ∃ t > (0 : ℝ), t • v + x ∈ U ∩ P := ((line.tendsto' 0 x (by simp)).eventually_mem near).exists_gt
    have same : A (t • v + x) = A x := by simpa [zero] using A.map_vadd x (t • v)
    simpa [pos.ne'] using inj mem.1 hx (by rw [eq mem, eq (mem_of_mem_nhds near), same])
  simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective this

/-- An open subset of `ℝᵐ` is a manifold of no other dimension. -/
theorem IsPLManifold.dimension_eq {m : ℕ} {U : Set (R m)} (h : IsPLManifold n U) (hU : IsOpen U) (ne : U.Nonempty) :
    m = n := by
  obtain ⟨χ, ⟨V, hV, g, hχ, hg, maps, -, inv⟩, -⟩ := h _ ne.choose_spec
  exact le_antisymm (hg.dimension_le inv.2.injOn (hV.isOpen hU) ⟨_, maps (mem_ball_self one_pos)⟩)
    (hχ.dimension_le inv.1.injOn isOpen_ball ⟨_, mem_ball_self one_pos⟩)

end FourSphere
