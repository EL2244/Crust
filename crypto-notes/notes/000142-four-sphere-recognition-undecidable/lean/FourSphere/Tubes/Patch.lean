import FourSphere.Tubes.Basic

/-!
# Changing a map inside some charts

Finitely many disjoint copies of a model space `A` are openly embedded in `N`. A map on `N` can be redefined on a part of
each copy. In particular, a homeomorphism of `A` with compact support extends to `N`.
-/
noncomputable section

namespace FourSphere

open Set Filter Topology

section
variable {ι E F H : Type} {f : ι → H → E} {B B' : Set H} {u : ι → H → F} {v : E → F} {z : E}

/-- The union of the copies of `B`. -/
def region (f : ι → H → E) (B : Set H) : Set E := {z | ∃ i, ∃ a ∈ B, f i a = z}

theorem mem_region (i : ι) {a : H} (ha : a ∈ B) : f i a ∈ region f B := ⟨i, a, ha, rfl⟩

theorem region_mono (h : B ⊆ B') : region f B ⊆ region f B' := fun _ ⟨i, a, ha, e⟩ => ⟨i, a, h ha, e⟩

theorem region_eq_iUnion : region f B = ⋃ i, f i '' B := by ext; simp [region]

open Classical in
/-- The map that is `u i` on the `i`th copy of `B`, and is `v` elsewhere. -/
def patch (f : ι → H → E) (B : Set H) (u : ι → H → F) (v : E → F) (z : E) : F :=
  if h : ∃ i, ∃ a ∈ B, f i a = z then u h.choose h.choose_spec.choose else v z

theorem patch_of_notMem (h : z ∉ region f B) : patch f B u v z = v z := dite_eq_right h

/-- Continuity can be checked in a chart. -/
theorem IsOpenEmb.continuousWithinAt_of_comp [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace H] {f : H → E}
    {A : Set H} {N X : Set E} {a : H} (h : IsOpenEmb f A N) (sub : X ⊆ N) (ha : a ∈ A) (hX : f a ∈ X)
    (hv : ContinuousOn (v ∘ f) (A ∩ f ⁻¹' X)) : ContinuousWithinAt v X (f a) := by
  refine tendsto_nhds.2 fun W hW mem => ?_
  obtain ⟨V, hV, eq⟩ := (h.restrictPreimage (A' := A ∩ f ⁻¹' X) sub fun _ => .rfl).isOpenIn _
    (isOpenIn_preimage hv (mapsTo_univ _ _) (.of_isOpen hW (subset_univ _)))
  refine mem_nhdsWithin.2 ⟨V, hV, (eq.subset ⟨a, ⟨mem, ha, hX⟩, rfl⟩).1, eq ▸ ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact hb.1

end

variable {ι E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Coords H]

/-- The maps `f i` embed disjoint copies of `A` as open subsets of `N`. -/
structure DisjointEmbs (f : ι → H → E) (A : Set H) (N : Set E) : Prop where
  emb : ∀ i, IsPLEmb (f i) A N
  disjoint : ∀ i j, ∀ a ∈ A, ∀ b ∈ A, f i a = f j b → i = j

theorem FramedAt.embs {p q : ℕ} {N : Set E} {T : ι → R p × R q → E} {r : ℝ} (h : FramedAt N T r) :
    DisjointEmbs T (tube r) N := ⟨h.emb, h.disjoint⟩

namespace DisjointEmbs

variable {f : ι → H → E} {A B K : Set H} {N X : Set E} {u : ι → H → F} {v : E → F} {a : H} {i : ι}
  (h : DisjointEmbs f A N)
include h

theorem eq_of_eq {j : ι} {b : H} (ha : a ∈ A) (hb : b ∈ A) (e : f i a = f j b) : i = j ∧ a = b := by
  obtain rfl := h.disjoint i j a ha b hb e
  exact ⟨rfl, (h.emb i).injOn ha hb e⟩

theorem mem_region_iff (sub : B ⊆ A) (ha : a ∈ A) : f i a ∈ region f B ↔ a ∈ B :=
  ⟨fun ⟨_, _, hb, e⟩ => (h.eq_of_eq (sub hb) ha e).2 ▸ hb, mem_region i⟩

theorem region_subset (sub : B ⊆ A) : region f B ⊆ N := fun _ ⟨i, _, ha, e⟩ => e ▸ (h.emb i).mapsTo (sub ha)

theorem isOpenIn_region (hB : IsOpenIn B A) : IsOpenIn (region f B) N := by
  rw [region_eq_iUnion]
  exact .iUnion fun i => (h.emb i).isOpenIn B hB

theorem patch_apply (sub : B ⊆ A) (ha : a ∈ B) : patch f B u v (f i a) = u i a := by
  have mem : ∃ j, ∃ b ∈ B, f j b = f i a := mem_region i ha
  obtain ⟨hb, e⟩ := mem.choose_spec.choose_spec
  obtain ⟨same, same'⟩ := h.eq_of_eq (sub hb) (sub ha) e
  exact (dite_eq_left mem).trans (congrArg₂ u same same')

variable [Finite ι]

theorem isCompact_region (sub : K ⊆ A) (hK : IsCompact K) : IsCompact (region f K) := by
  rw [region_eq_iUnion]
  exact isCompact_iUnion fun i => hK.image_of_continuousOn ((h.emb i).continuousOn.mono sub)

theorem isSemilinear_region (hB : IsSemilinear B) : IsSemilinear (region f B) := by
  semilinear

theorem isSemilinearMap_patch [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] (sub : B ⊆ A) (hB : IsSemilinear B)
    (hu : ∀ i, IsSemilinearMap (u i)) (hv : IsSemilinearMap v) : IsSemilinearMap (patch f B u v) := by
  have graph : {z : E × F | patch f B u v z.1 = z.2} =
      {z | (∃ i, ∃ a ∈ B, f i a = z.1 ∧ u i a = z.2) ∨ z.1 ∉ region f B ∧ v z.1 = z.2} := by
    ext ⟨z, y⟩
    have inside (i a) := h.patch_apply (i := i) (a := a) (u := u) (v := v) sub
    have outside := patch_of_notMem (f := f) (B := B) (u := u) (v := v) (z := z)
    simp only [region, mem_ofPred_eq] at outside ⊢
    grind
  rw [IsSemilinearMap, graph]; semilinear

/-- A patch is continuous if the two maps agree on the seam. -/
theorem continuousOn_patch [TopologicalSpace F] (hB : IsOpenIn B A) (BK : B ⊆ K) (KA : K ⊆ A) (hK : IsCompact K)
    (XN : X ⊆ N) (hu : ∀ i, ContinuousOn (u i) (K ∩ f i ⁻¹' X)) (hv : ContinuousOn v (X \ region f B))
    (seam : ∀ i, ∀ a ∈ K \ B, v (f i a) = u i a) : ContinuousOn (patch f B u v) X := by
  obtain ⟨V, hV, eq⟩ := h.isOpenIn_region hB
  have outside : X ∩ Vᶜ ⊆ X \ region f B := fun z hz => ⟨hz.1, fun mem => hz.2 (eq.subset mem).1⟩
  refine continuousOn_of_closed_cover (h.isCompact_region KA hK).isClosed hV.isClosed_compl
    (fun z hz => (em (z ∈ V)).imp_left fun mem => region_mono BK (eq.symm.subset ⟨mem, XN hz⟩)) ?_
    ((hv.mono outside).congr fun z hz => patch_of_notMem (outside hz).2)
  rintro _ ⟨hX, i, a, ha, rfl⟩
  have inside : A ∩ f i ⁻¹' (X ∩ region f K) ⊆ K ∩ f i ⁻¹' X := fun b hb => ⟨(h.mem_region_iff KA hb.1).1 hb.2.2, hb.2.1⟩
  refine (h.emb i).continuousWithinAt_of_comp (fun _ hz => XN hz.1) (KA ha) ⟨hX, mem_region i ha⟩
    (((hu i).congr fun b hb => ?_).mono inside)
  by_cases mem : b ∈ B
  · exact h.patch_apply hB.subset mem
  · exact (patch_of_notMem (mt (h.mem_region_iff hB.subset (KA hb.1)).1 mem)).trans (seam i b ⟨hb.1, mem⟩)

/-- **A PL homeomorphism of the model with compact support extends by the identity.** -/
theorem exists_extension {k : H → H} (hN : IsSemilinear N) (hk : IsPLEquiv k A A) (KA : K ⊆ A) (hK : IsCompact K)
    (fix : ∀ a ∈ A \ K, k a = a) :
    ∃ g, IsPLEquiv g N N ∧ (∀ i, ∀ a ∈ A, g (f i a) = f i (k a)) ∧ ∀ z ∉ region f K, g z = z := by
  have extend {k : H → H} (hk : IsPLEmb k A A) (fix : ∀ a ∈ A \ K, k a = a) : ∃ g : E → E, IsSemilinearMap g ∧
      ContinuousOn g N ∧ (∀ i, ∀ a ∈ A, g (f i a) = f i (k a)) ∧ ∀ z ∉ region f K, g z = z := by
    let g := patch f A (fun i => f i ∘ k) id
    have inside (i) (a) (ha : a ∈ A) : g (f i a) = f i (k a) := h.patch_apply Subset.rfl ha
    have outside (z) (hz : z ∉ region f K) : g z = z := by
      by_cases mem : z ∈ region f A
      · obtain ⟨i, a, ha, rfl⟩ := mem
        rw [inside i a ha, fix a ⟨ha, mt (mem_region i) hz⟩]
      · exact patch_of_notMem mem
    refine ⟨g, h.isSemilinearMap_patch Subset.rfl ‹IsPLEquiv _ A A›.source (fun i => ((h.emb i).comp hk).isSemilinear)
      (IsPLEquiv.refl hN).isSemilinear, fun z hz => ?_, inside, outside⟩
    by_cases mem : z ∈ region f K
    · obtain ⟨i, a, ha, rfl⟩ := mem
      exact (h.emb i).continuousWithinAt_of_comp Subset.rfl (KA ha) hz
        ((((h.emb i).comp hk).continuousOn.congr (inside i)).mono inter_subset_left)
    · exact (continuousAt_id.congr (((h.isCompact_region KA hK).isClosed.isOpen_compl.eventually_mem mem).mono
        fun z hz => (outside z hz).symm)).continuousWithinAt
  obtain ⟨k', hk', left, right⟩ := hk.symm
  obtain ⟨g, hg, cg, inside, outside⟩ := extend hk.1 fix
  obtain ⟨g', -, cg', inside', outside'⟩ := extend hk'.1 fun a ha => by simpa only [fix a ha] using left a ha.1
  have inverse (z) (hz : z ∈ N) : g z ∈ N ∧ g' z ∈ N ∧ g' (g z) = z ∧ g (g' z) = z := by
    by_cases mem : z ∈ region f K
    · obtain ⟨i, a, ha, rfl⟩ := region_mono KA mem
      rw [inside i a ha, inside' i a ha, inside' i _ (hk.mapsTo ha), inside i _ (hk'.mapsTo ha), left a ha, right a ha]
      exact ⟨(h.emb i).mapsTo (hk.mapsTo ha), (h.emb i).mapsTo (hk'.mapsTo ha), rfl, rfl⟩
    · simp [outside z mem, outside' z mem, hz]
  exact ⟨g, .of_inverse hN hg cg cg' (fun z hz => (inverse z hz).1) (fun z hz => (inverse z hz).2.1)
    (fun z hz => (inverse z hz).2.2.1) fun z hz => (inverse z hz).2.2.2, inside, outside⟩

end DisjointEmbs

end FourSphere
