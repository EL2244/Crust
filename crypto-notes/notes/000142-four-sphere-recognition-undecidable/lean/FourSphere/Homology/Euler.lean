import FourSphere.Homology.Simplices
import FourSphere.Homology.Valuation
import FourSphere.Triangulation.Realization

/-!
# The Euler characteristic

We define the Euler characteristic of a compact polyhedron by inclusion and exclusion, with the value 1 on each convex
piece. So it is additive, and PL homeomorphisms preserve it. For a complex it is the alternating count of the faces.
-/
noncomputable section

namespace FourSphere

open Set Homology

open Classical in
/-- The Euler characteristic of a compact polyhedron. -/
def euler {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (X : Set E) : ℤ :=
  if h : ∃ n, Counts (convexBodies X) (X.indicator 1) n then h.choose else 0

namespace Homology

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Coords F] {X : Set E} {f : E → F}

theorem Counts.euler_eq {n : ℤ} (h : Counts (convexBodies X) (X.indicator 1) n) (hX : HasFewCoordinates X) :
    euler X = n :=
  (dite_eq_left ⟨n, h⟩).trans (Counts.unique hX (Exists.choose_spec _) h)

theorem HasFewCoordinates.of_coords (Y : Set F) : HasFewCoordinates Y := by
  refine ⟨(List.finRange _).map fun i => (LinearMap.proj i).comp (Coords.coord (E := F)).toLinearMap,
    List.forall_mem_map.2 fun i _ => (continuous_apply i).comp Coords.coord.continuous, fun x _ y _ same => ?_⟩
  exact Coords.coord.injective (funext fun i => List.forall_mem_map.1 same i (List.mem_finRange i))

/-- The compact convex subsets of `X` on which `f` is affine. -/
def affinePieces (f : E → F) (X : Set E) : Set (Set E) :=
  {C | C ∈ convexBodies X ∧ ContinuousOn f C ∧ ∃ A : E →ᵃ[ℝ] F, EqOn f A C}

/-- A piecewise affine injection preserves the Euler characteristic. -/
theorem euler_image_of_pieces [T2Space E] (hX : HasFewCoordinates X) (inj : InjOn f X) (L : List (Set E))
    (cover : ∀ x ∈ X, ∃ C ∈ L, x ∈ C) (affine : ∀ C ∈ L, C ∈ affinePieces f X) : euler (f '' X) = euler X := by
  obtain ⟨n, counts⟩ := exists_counts (𝒞 := affinePieces f X) (fun C ⟨hC, cont, A, eq⟩ D ⟨hD, _⟩ =>
    ⟨⟨inter_subset_left.trans hC.1, hC.2.1.inter_right hD.2.1.isClosed, hC.2.2.inter hD.2.2⟩,
      cont.mono inter_subset_left, A, eq.mono inter_subset_left⟩) L affine
  rw [show {x | ∃ C ∈ L, x ∈ C} = X from Subset.antisymm (fun x ⟨C, hC, hx⟩ => (affine C hC).1.1 hx) cover] at counts
  have same {C} (sub : C ⊆ X) {x} (hx : x ∈ X) : (f '' C).indicator 1 (f x) = C.indicator (1 : E → ℤ) x := by
    by_cases h : x ∈ C <;> simp [-mem_image, inj.mem_image_iff sub hx, h]
  have push {g n} (h : Counts (affinePieces f X) g n) :
      ∃ g', Counts (convexBodies (f '' X)) g' n ∧ (∀ x ∈ X, g' (f x) = g x) ∧ ∀ y ∉ f '' X, g' y = 0 := by
    induction h with
    | zero => exact ⟨0, .zero, fun _ _ => rfl, fun _ _ => rfl⟩
    | @piece C hC ne =>
      obtain ⟨⟨sub, compact, convex⟩, cont, A, eq⟩ := hC
      exact ⟨_, .piece ⟨image_mono sub, compact.image_of_continuousOn cont, eq.image_eq ▸ convex.affine_image A⟩
        (ne.image f), fun _ => same sub, fun y hy => indicator_of_notMem (fun h => hy (image_mono sub h)) _⟩
    | sub _ _ ih ih' =>
      obtain ⟨g, hg, on, off⟩ := ih
      obtain ⟨g', hg', on', off'⟩ := ih'
      exact ⟨g - g', hg.sub hg', fun x hx => by simp [on x hx, on' x hx], fun y hy => by simp [off y hy, off' y hy]⟩
  obtain ⟨g, hg, on, off⟩ := push counts
  rw [(counts.mono fun _ h => h.1).euler_eq hX]
  refine (hg.congr fun y => ?_).euler_eq (.of_coords _)
  by_cases hy : y ∈ f '' X
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [on x hx, same Subset.rfl hx]
  · exact (off y hy).trans (indicator_of_notMem hy _).symm

theorem counts_euler {Y Z : Set F} (hY : IsSemilinear Y) (compact : IsCompact Y) (sub : Y ⊆ Z) :
    Counts (convexBodies Z) (Y.indicator 1) (euler Y) := by
  obtain ⟨L, cover, pieces⟩ := hY.exists_convex_cover compact
  obtain ⟨n, counts⟩ := exists_counts (𝒞 := convexBodies Y)
    (fun C hC D hD => ⟨inter_subset_left.trans hC.1, hC.2.1.inter_right hD.2.1.isClosed, hC.2.2.inter hD.2.2⟩) L
    fun C hC => ⟨fun x hx => (cover x).2 ⟨C, hC, hx⟩, (pieces C hC).2⟩
  rw [← show Y = {x | ∃ C ∈ L, x ∈ C} from Set.ext cover] at counts
  rw [counts.euler_eq (.of_coords Y)]
  exact counts.mono fun _ h => ⟨h.1.trans sub, h.2⟩

end

theorem HasFewCoordinates.of_complex (K : SimplicialComplex) : HasFewCoordinates K.space := by
  refine ⟨(K.faces.biUnion id).toList.map LinearMap.proj, List.forall_mem_map.2 fun v _ => continuous_apply v, ?_⟩
  rintro x ⟨σ, hσ, hx⟩ y ⟨τ, hτ, hy⟩ same
  ext v
  by_cases hv : v ∈ K.faces.biUnion id
  · exact List.forall_mem_map.1 same v (Finset.mem_toList.2 hv)
  · rw [Finset.mem_biUnion] at hv
    rw [hx.2.1 v fun h => hv ⟨σ, hσ, h⟩, hy.2.1 v fun h => hv ⟨τ, hτ, h⟩]

/-- The Euler characteristic of a complex is the alternating count of its nonempty faces. -/
theorem euler_space (K : SimplicialComplex) :
    euler K.space = ∑ σ ∈ K.faces, ((if σ = ∅ then 1 else 0) - (-1) ^ σ.card) := by
  let cell (σ) : (ℕ → ℝ) → ℤ := {x | x ∈ K.space ∧ support x = σ}.indicator 1
  have sum_cells (S : Finset (Finset ℕ)) : ∑ σ ∈ S, cell σ = {x | x ∈ K.space ∧ support x ∈ S}.indicator 1 := by
    ext x
    by_cases hx : x ∈ K.space <;> simp [cell, indicator, hx]
  have open_cell (σ) : σ ∈ K.faces →
      Counts (convexBodies K.space) (cell σ) ((if σ = ∅ then 1 else 0) - (-1) ^ σ.card) := by
    induction σ using Finset.strongInduction with | _ σ ih
    intro hσ
    -- The closed simplex is convex, and its proper faces have been counted.
    have closed : Counts (convexBodies K.space) (∑ τ ∈ σ.powerset, cell τ)
        (∑ τ ∈ σ.powerset, ((if τ = ∅ then 1 else 0) - (-1) ^ τ.card)) := by
      rw [sum_cells, Finset.sum_sub_distrib, Finset.sum_powerset_neg_one_pow_card,
        show {x | x ∈ K.space ∧ support x ∈ σ.powerset} = simplex σ from Set.ext fun x =>
          ⟨fun h => simplex_mono (Finset.mem_powerset.1 h.2) (mem_simplex_support h.1),
            fun h => ⟨⟨σ, hσ, h⟩, Finset.mem_powerset.2 (support_subset h)⟩⟩]
      rcases σ.eq_empty_or_nonempty with rfl | ne
      · simpa using Counts.zero.congr (g := (simplex ∅).indicator 1) (by simp [simplex])
      · simpa [ne.ne_empty] using Counts.piece (𝒞 := convexBodies K.space)
          ⟨simplex_subset_space hσ, isCompact_simplex, convex_simplex⟩ ⟨_, barycentre_mem_simplex ne⟩
    have proper := Counts.sum (s := σ.powerset.erase σ) fun τ h =>
      have sub := Finset.mem_powerset.1 (Finset.mem_of_mem_erase h)
      ih τ (lt_of_le_of_ne sub (Finset.ne_of_mem_erase h)) (K.down_closed σ hσ τ sub)
    simpa only [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self σ), add_sub_cancel_right] using closed.sub proper
  refine Counts.euler_eq ?_ (.of_complex K)
  have := Counts.sum open_cell
  rwa [sum_cells, show {x | x ∈ K.space ∧ support x ∈ K.faces} = K.space from
    Set.ext fun _ => and_iff_left_of_imp support_mem_faces] at this

theorem simplex_inter_polyhedron (σ : Finset ℕ) {P : Set (ℕ → ℝ)} (hP : IsConvexPolyhedron P) :
    IsCompact (simplex σ ∩ P) ∧ Convex ℝ (simplex σ ∩ P) := by
  obtain ⟨halves, rfl⟩ := hP
  induction halves using Finset.cons_induction with
  | empty => simpa using ⟨isCompact_simplex, convex_simplex⟩
  | cons h halves new ih =>
    rw [show simplex σ ∩ {x | ∀ k ∈ halves.cons h new, k x ≤ 0} = simplex σ ∩ {x | ∀ k ∈ halves, k x ≤ 0} ∩ h ⁻¹' Iic 0 by
      ext; simp only [mem_inter_iff, mem_ofPred_eq, Finset.forall_mem_cons, mem_preimage, mem_Iic]; tauto]
    have closed := ((continuousOn_affine h).mono inter_subset_left).preimage_isClosed_of_isClosed ih.1.isClosed
      (isClosed_Iic (a := 0))
    exact ⟨ih.1.of_isClosed_subset closed inter_subset_left, ih.2.inter ((convex_Iic 0).affine_preimage h)⟩

end Homology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] {A B : Set E}

theorem euler_empty : euler (∅ : Set E) = 0 :=
  (Counts.zero.congr (by simp)).euler_eq (.of_coords _)

theorem euler_union_add_inter (hA : IsSemilinear A) (cA : IsCompact A) (hB : IsSemilinear B) (cB : IsCompact B) :
    euler (A ∪ B) + euler (A ∩ B) = euler A + euler B := by
  refine ((counts_euler (Y := A ∪ B) (by semilinear) (cA.union cB) Subset.rfl).add
    (counts_euler (Y := A ∩ B) (by semilinear) (cA.inter_right cB.isClosed) fun _ h => Or.inl h.1)).unique
    (.of_coords _)
    (((counts_euler hA cA subset_union_left).add (counts_euler hB cB subset_union_right)).congr fun x => ?_)
  exact (indicator_union_add_inter_apply 1 A B x).symm

theorem euler_image {f : E → F} (hA : IsSemilinear A) (cA : IsCompact A) (hf : IsSemilinearMap f)
    (cont : ContinuousOn f A) (inj : InjOn f A) : euler (f '' A) = euler A := by
  obtain ⟨L, cover, pieces⟩ := IsSemilinear.exists_convex_cover (S := (fun x => (x, f x)) '' A) (by semilinear)
    (cA.image_of_continuousOn (continuousOn_id.prodMk cont))
  refine euler_image_of_pieces (.of_coords A) inj (L.map (Prod.fst '' ·)) (fun x hx => ?_)
    (List.forall_mem_map.2 fun C hC => ?_)
  · obtain ⟨C, hC, mem⟩ := (cover _).1 ⟨x, hx, rfl⟩
    exact ⟨_, List.mem_map_of_mem hC, _, mem, rfl⟩
  · have graph (p) (hp : p ∈ C) : p.1 ∈ A ∧ f p.1 = p.2 := by
      obtain ⟨x, hx, rfl⟩ := (cover p).2 ⟨C, hC, hp⟩
      exact ⟨hx, rfl⟩
    obtain ⟨-, compact, convex⟩ := pieces C hC
    obtain ⟨M, b, eq⟩ := exists_affine_of_convex convex fun p hp => (graph p hp).2
    have sub : Prod.fst '' C ⊆ A := fun _ ⟨p, hp, e⟩ => e ▸ (graph p hp).1
    exact ⟨⟨sub, compact.image continuous_fst, convex.linear_image (LinearMap.fst ℝ E F)⟩, cont.mono sub,
      M.toAffineMap + .const ℝ E b, fun _ ⟨p, hp, e⟩ => e ▸ (graph p hp).2.trans (eq p hp)⟩

theorem PLHomeomorphic.euler_eq {K : SimplicialComplex} (h : PLHomeomorphic K.space A) : euler K.space = euler A := by
  obtain ⟨f, g, ⟨L, cover, pieces⟩, -, maps, maps', inv⟩ := h
  rw [← (inv.bijOn maps maps').image_eq]
  refine (euler_image_of_pieces (.of_complex K) inv.1.injOn
    (K.faces.toList.flatMap fun σ => L.toList.map (Homology.simplex σ ∩ ·)) (fun x hx => ?_) ?_).symm
  · obtain ⟨P, hP, mem⟩ := cover x hx
    obtain ⟨σ, hσ, hx⟩ := hx
    exact ⟨_, List.mem_flatMap.2 ⟨σ, Finset.mem_toList.2 hσ, List.mem_map_of_mem (Finset.mem_toList.2 hP)⟩, hx, mem⟩
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList]
  rintro _ ⟨σ, hσ, P, hP, rfl⟩
  obtain ⟨polyhedron, M, affine⟩ := pieces P hP
  replace affine := affine.mono (inter_subset_inter_left P (simplex_subset_space hσ))
  exact ⟨⟨fun _ hx => ⟨σ, hσ, hx.1⟩, simplex_inter_polyhedron σ polyhedron⟩,
    ((continuousOn_affine M).mono inter_subset_left).congr affine, M, affine⟩

theorem euler_standardSphere_four : euler (standardSphere 4) = 2 := (euler_space _).trans (by decide +kernel)

end FourSphere
