import FourSphere.Homology.Simplices
import FourSphere.Triangulation.Realization

/-!
# A tetrahedron has two sides

Near a generic point of a face, a PL chart is affine on that face. So a triangulated 4-manifold has no faces of higher
dimension, and each tetrahedron looks somewhere like a hyperplane, with one 4-simplex on either side.
-/
namespace FourSphere.Homology

open Set Metric Filter Topology Module

variable {K : SimplicialComplex} {σ τ : Finset ℕ}

/-- Affine coordinates on a simplex: all the barycentric coordinates but one. -/
theorem exists_affine_coordinates {v : ℕ} (hv : v ∉ τ) : ∃ e : (τ → ℝ) →ᵃ[ℝ] ℕ → ℝ, Continuous e ∧
    (∀ u (i : τ), e u i = u i) ∧ (∀ x ∈ simplex (insert v τ), e (fun i => x i) = x) ∧
      ∀ u, e u ∈ openStar (insert v τ) → e u ∈ simplex (insert v τ) := by
  let e : (τ → ℝ) →ₗ[ℝ] ℕ → ℝ :=
    { toFun u w := if h : w ∈ τ then u ⟨w, h⟩ else if w = v then -∑ i, u i else 0
      map_add' _ _ := by ext; simp only [Pi.add_apply, Finset.sum_add_distrib]; split_ifs <;> ring
      map_smul' _ _ := by ext; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; split_ifs <;> simp }
  have on (u) (i : τ) : (e u + barycentre {v}) i = u i := by
    simp [e, barycentre, show i.1 ≠ v from fun h => hv (h ▸ i.2)]
  have apex (u) : (e u + barycentre {v}) v = 1 - ∑ i, u i := by simp [e, barycentre, hv, neg_add_eq_sub]
  have off (u w) (hw : w ∉ insert v τ) : (e u + barycentre {v}) w = 0 := by
    rw [Finset.mem_insert, not_or] at hw
    simp [e, barycentre, hw]
  refine ⟨⟨fun u => e u + barycentre {v}, e, fun _ _ => by simp [add_assoc]⟩, ?_⟩
  rw [AffineMap.coe_mk]
  beta_reduce
  refine ⟨e.continuous_on_pi.add continuous_const, on, fun x hx => funext fun w => ?_, fun u pos => ⟨fun w => ?_, off u, ?_⟩⟩
  · by_cases hw : w ∈ insert v τ
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · rw [apex, Finset.sum_coe_sort τ x, ← hx.2.2, Finset.sum_insert hv, add_sub_cancel_right]
      · exact on _ ⟨w, hw⟩
    · rw [off _ w hw, hx.2.1 w hw]
  · by_cases hw : w ∈ insert v τ
    exacts [(pos w hw).le, (off u w hw).ge]
  · simp only [Finset.sum_insert hv, apex, ← Finset.sum_coe_sort τ, on, sub_add_cancel]

/-- Somewhere, each face is a flat subspace of a chart. -/
theorem exists_flat (manifold : IsPLManifold 4 K.space) (hσ : σ ∈ K.faces) (ne : σ.Nonempty) :
    ∃ (χ : R 4 → ℕ → ℝ) (c : R 4) (r : ℝ) (H : Submodule ℝ (R 4)), 0 < r ∧ IsOpenEmb χ (ball c r) K.space ∧
      finrank ℝ H + 1 = σ.card ∧ ∀ y ∈ ball c r, σ ⊆ support (χ y) ∧ (support (χ y) = σ ↔ y - c ∈ H) := by
  obtain ⟨χ, chart, centre⟩ := manifold _ ⟨σ, hσ, barycentre_mem_simplex ne⟩
  have emb := chart.isOpenEmb K.isFiniteDimensional
  obtain ⟨_, ⟨V, hV, rfl⟩, ψ, -, ⟨pieces, cover, affine⟩, maps, maps', inv⟩ := chart
  obtain ⟨v, τ, hv, rfl⟩ : ∃ v τ, v ∉ τ ∧ insert v τ = σ :=
    ne.elim fun v hv => ⟨v, _, Finset.notMem_erase v σ, Finset.insert_erase hv⟩
  obtain ⟨e, cont, on, onto, inside⟩ := exists_affine_coordinates hv
  -- By Baire's theorem, an open set `O` of coordinates lies in one of the pieces.
  obtain ⟨P, hP, O, hO, ⟨u₀, hu₀⟩, sub⟩ :
      ∃ P ∈ pieces, ∃ O, IsOpen O ∧ O.Nonempty ∧ ∀ ⦃u⦄, u ∈ O → e u ∈ V ∩ openStar (insert v τ) ∩ P := by
    let W := e ⁻¹' (V ∩ openStar (insert v τ))
    have isOpen : IsOpen W := (hV.inter isOpen_openStar).preimage cont
    have := isOpen.baireSpace
    have : Nonempty W := ⟨fun i => barycentre (insert v τ) i, by
      rw [mem_preimage, onto _ (barycentre_mem_simplex ne)]
      exact ⟨centre ▸ (maps (mem_ball_self one_pos)).1, barycentre_mem_openStar subset_rfl⟩⟩
    have closed (P : pieces) : IsClosed (e ⁻¹' P) := ((affine P P.2).1.preimage e).isClosed
    obtain ⟨P, thick⟩ := nonempty_interior_of_iUnion_of_closed (X := W) (fun P => (closed P).preimage continuous_subtype_val)
      (iUnion_eq_univ_iff.2 fun u => let ⟨P, hP, mem⟩ := cover _ ⟨u.2.1, _, hσ, inside u u.2.2⟩; ⟨⟨P, hP⟩, mem⟩)
    exact ⟨P, P.2, _, isOpen.isOpenMap_subtype_val _ isOpen_interior, thick.image _,
      forall_mem_image.2 fun u hu => ⟨u.2, (interior_subset hu :)⟩⟩
  -- There the inverse of the chart is an affine map `L`.
  obtain ⟨L, flat⟩ : ∃ L : (τ → ℝ) →ᵃ[ℝ] R 4, ∀ u ∈ O, L u ∈ ball 0 1 ∧ χ (L u) = e u := by
    obtain ⟨-, A, eq⟩ := affine P hP
    refine ⟨A.comp e, fun u hu => ?_⟩
    have mem : e u ∈ V ∩ K.space := ⟨(sub hu).1.1, _, hσ, inside u (sub hu).1.2⟩
    rw [AffineMap.comp_apply, ← eq ⟨mem, (sub hu).2⟩]
    exact ⟨maps' mem, inv.2 mem⟩
  have shift (w) : L (w + u₀) = L.linear w + L u₀ := L.map_vadd u₀ w
  have inj : LinearMap.ker L.linear = ⊥ := LinearMap.ker_eq_bot'.2 fun w zero => by
    obtain ⟨ε, pos, near⟩ := Metric.isOpen_iff.1
      (hO.preimage (show Continuous fun t : ℝ => t • w + u₀ by fun_prop)) 0 (by simpa using hu₀)
    have := (flat _ (near (a := ε / 2) (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))).2
    rw [shift, map_smul, zero, smul_zero, zero_add, (flat _ hu₀).2] at this
    exact funext fun i => by simpa [pos.ne'] using (on _ i).symm.trans ((congrFun this i).trans (on _ i))
  obtain ⟨L', left⟩ := L.linear.exists_leftInverse_of_injective inj
  have near : IsOpen (χ ⁻¹' ({x | (fun i : τ => x i) ∈ O} ∩ openStar (insert v τ) ∩ K.space) ∩ ball 0 1 ∩
      {y | L' (y - L u₀) + u₀ ∈ O}) :=
    ((isOpenIn_preimage emb.continuousOn emb.mapsTo
      ⟨_, (hO.preimage (by fun_prop)).inter isOpen_openStar, rfl⟩).isOpen isOpen_ball).inter
      (hO.preimage (by have := L'.continuous_on_pi; fun_prop))
  obtain ⟨r, pos, small⟩ := Metric.isOpen_iff.1 near (L u₀) (by
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, flat u₀ hu₀, on, and_true, sub_self, map_zero, zero_add]
    exact ⟨⟨⟨hu₀, (sub hu₀).1.2⟩, _, hσ, inside _ (sub hu₀).1.2⟩, hu₀⟩)
  refine ⟨χ, _, r, LinearMap.range L.linear, pos, emb.restrict (.of_isOpen isOpen_ball fun y hy => (small hy).1.2), ?_,
    fun y hy => ?_⟩
  · rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 inj), Finset.card_insert_of_notMem hv]
    simp
  obtain ⟨⟨⟨⟨inO, star⟩, space⟩, ball⟩, inO'⟩ := small hy
  refine ⟨(mem_openStar space).1 star, fun eq => ⟨(fun i : τ => χ y i) - u₀, ?_⟩, fun ⟨w, hw⟩ => ?_⟩
  · have := emb.injOn (flat _ inO).1 ball ((flat _ inO).2.trans (onto _ (eq ▸ mem_simplex_support space)))
    rw [eq_sub_iff_add_eq, ← shift, sub_add_cancel, this]
  · rw [mem_ofPred_eq, ← hw, show L' (L.linear w) = w from LinearMap.congr_fun left w] at inO'
    rw [← sub_add_cancel y (L u₀), ← hw, ← shift, (flat _ inO').2]
    exact support_eq (inside _ (sub inO').1.2) (sub inO').1.2

theorem card_le_five (manifold : IsPLManifold 4 K.space) (hσ : σ ∈ K.faces) : σ.card ≤ 5 := by
  rcases σ.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨_, _, _, H, -, -, eq, -⟩ := exists_flat manifold hσ ne
  have : finrank ℝ H ≤ 4 := by simpa using H.finrank_le
  omega

/-- **Every tetrahedron is a face of exactly two 4-simplices.** -/
theorem exists_two_sides (manifold : IsPLManifold 4 K.space) (hτ : τ ∈ K.faces) (card : τ.card = 4) :
    ∃ σ₁ σ₂, σ₁ ≠ σ₂ ∧ ∀ σ, σ ∈ K.faces ∧ τ ⊂ σ ↔ σ = σ₁ ∨ σ = σ₂ := by
  obtain ⟨χ, c, r, H, pos, emb, rank, flat⟩ := exists_flat manifold hτ (Finset.card_pos.1 (by omega))
  obtain ⟨w, hw⟩ : ∃ w, w ∉ H := not_forall.1 fun all => by
    rw [Submodule.eq_top_iff'.2 all, card] at rank
    simp at rank
  obtain ⟨f, zero, one⟩ := LinearMap.exists_extend_of_notMem (0 : H →ₗ[ℝ] ℝ) hw 1
  obtain rfl : H = LinearMap.ker f := Submodule.eq_of_le_of_finrank_le (LinearMap.le_ker_iff_comp_subtype_eq_zero.2 zero) (by
    have : finrank ℝ (LinearMap.ker f) < 4 := by
      simpa using Submodule.finrank_lt (s := LinearMap.ker f) fun e => by simp [LinearMap.ker_eq_top.1 e] at one
    omega)
  simp only [LinearMap.mem_ker, map_sub, sub_eq_zero] at flat
  have centre : c ∈ ball c r := mem_ball_self pos
  have proper {y} (hy : y ∈ ball c r) (ne : f y ≠ f c) : support (χ y) ∈ K.faces ∧ τ ⊂ support (χ y) :=
    ⟨support_mem_faces (emb.mapsTo hy), lt_of_le_of_ne' (flat y hy).1 (mt (flat y hy).2.1 ne)⟩
  -- The support is constant on each side of the hyperplane `f y = f c`.
  have side {J : Set ℝ} (convex : Convex ℝ J) (off : f c ∉ J) {y z} (hy : y ∈ ball c r ∩ f ⁻¹' J)
      (hz : z ∈ ball c r ∩ f ⁻¹' J) : support (χ y) = support (χ z) := by
    have half := ((convex_ball c r).inter (convex.linear_preimage f)).isPreconnected
    refine eq_of_isPreconnected support (half.image χ (emb.continuousOn.mono inter_subset_left))
      (emb.mapsTo.mono_left inter_subset_left).image_subset (mem_image_of_mem χ hy) (mem_image_of_mem χ hz) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ sub
    have := card_le_five manifold (support_mem_faces (emb.mapsTo hb.1))
    have := Finset.card_lt_card (proper ha.1 (ne_of_mem_of_not_mem (s := J) ha.2 off)).2
    exact Finset.eq_of_subset_of_card_le sub (by omega)
  -- Take a point on each side, so close to the centre that the segment between their images stays in the chart.
  obtain ⟨V, hV, image⟩ := emb.isOpenIn_image
  have inV : χ c ∈ V := (image.subset ⟨c, centre, rfl⟩).1
  obtain ⟨C, ⟨nhd, convex⟩, sub⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (χ c)).mem_iff.1 (hV.mem_nhds inV)
  obtain ⟨ε, ε_pos, near⟩ := Metric.mem_nhds_iff.1
    ((show Continuous fun t : ℝ => c + t • w by fun_prop).tendsto' 0 c (by simp)
      (inter_mem (ball_mem_nhds c pos) (emb.continuousOn.continuousAt (ball_mem_nhds c pos) nhd)))
  have point (t : ℝ) (_ : -ε < t) (_ : t < ε) : ∃ y ∈ ball c r, χ y ∈ C ∧ f y = f c + t :=
    have := near (a := t) (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    ⟨_, this.1, this.2, by simp [one]⟩
  obtain ⟨y₁, hy₁, C₁, below⟩ := point (-ε / 2) (by linarith) (by linarith)
  obtain ⟨y₂, hy₂, C₂, above⟩ := point (ε / 2) (by linarith) (by linarith)
  have proper₁ := proper hy₁ (by linarith)
  refine ⟨support (χ y₁), support (χ y₂), fun same => ?_, fun σ => ⟨fun ⟨hσ, lt⟩ => ?_, ?_⟩⟩
  · -- Otherwise that segment would cross the hyperplane without meeting the tetrahedron.
    have inside {y} (hy : y ∈ ball c r) (h : χ y ∈ C) :
        χ y ∈ C ∩ (simplex (support (χ y)) ∩ openStar (support (χ y))) :=
      ⟨h, mem_simplex_support (emb.mapsTo hy), (mem_openStar (emb.mapsTo hy)).2 subset_rfl⟩
    have charted : C ∩ (simplex (support (χ y₁)) ∩ openStar (support (χ y₁))) ⊆ χ '' ball c r :=
      fun x hx => image ▸ ⟨sub hx.1, _, proper₁.1, hx.2.1⟩
    have left := emb.injOn.leftInvOn_invFunOn
    obtain ⟨x, hx, cross⟩ := (convex.inter (convex_simplex.inter convex_openStar)).isPreconnected.intermediate_value
      (inside hy₁ C₁) (same ▸ inside hy₂ C₂)
      (f.continuous_on_pi.comp_continuousOn ((emb.inverse left).continuousOn.mono charted))
      (show f c ∈ Icc _ _ by
        simp only [Function.comp_apply, left hy₁, left hy₂]
        constructor <;> linarith)
    obtain ⟨y, hy, rfl⟩ := charted hx
    rw [Function.comp_apply, left hy] at cross
    exact proper₁.2.ne (((flat y hy).2.2 cross).symm.trans (support_eq hx.2.1 hx.2.2))
  · obtain ⟨x, hx, mem, rfl⟩ := exists_interior_point hV inV
      (simplex_mono (((flat c centre).2.2 rfl).trans_le lt.le) (mem_simplex_support (emb.mapsTo centre)))
    obtain ⟨y, hy, rfl⟩ := image.symm.subset ⟨hx, _, hσ, mem⟩
    exact (lt_or_gt_of_ne (mt (flat y hy).2.2 lt.ne')).imp
      (fun h => side (convex_Iio (f c)) (lt_irrefl (f c)) ⟨hy, h⟩ ⟨hy₁, show f y₁ < f c by linarith⟩)
      fun h => side (convex_Ioi (f c)) (lt_irrefl (f c)) ⟨hy, h⟩ ⟨hy₂, show f c < f y₂ by linarith⟩
  · rintro (rfl | rfl)
    exacts [proper₁, proper hy₂ (by linarith)]

end FourSphere.Homology
