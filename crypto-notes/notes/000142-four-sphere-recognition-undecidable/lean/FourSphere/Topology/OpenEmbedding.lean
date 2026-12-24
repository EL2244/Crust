import FourSphere.Definitions.PiecewiseLinear

/-!
# Open embeddings of one subspace in another

Our spaces are subsets, and our maps are defined on the whole of the surrounding space, so that they can be described by
formulas and restricted without changing their type. This is the notion of an open embedding for such maps.
-/
namespace FourSphere

open Set

variable {E F H : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace H]

namespace IsOpenIn

variable {U V X Y : Set E}

theorem subset : IsOpenIn U X → U ⊆ X := by rintro ⟨V, -, rfl⟩; exact inter_subset_right

theorem refl (X : Set E) : IsOpenIn X X := ⟨univ, isOpen_univ, (univ_inter X).symm⟩

theorem trans : IsOpenIn U X → IsOpenIn X Y → IsOpenIn U Y := by
  rintro ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
  exact ⟨V ∩ W, hV.inter hW, (inter_assoc ..).symm⟩

theorem inter : IsOpenIn U X → IsOpenIn V X → IsOpenIn (U ∩ V) X := by
  rintro ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩
  exact ⟨U ∩ V, hU.inter hV, (inter_inter_distrib_right ..).symm⟩

theorem restrict (h : IsOpenIn U X) (sub : Y ⊆ X) : IsOpenIn (U ∩ Y) Y := by
  obtain ⟨V, hV, rfl⟩ := h
  exact ⟨V, hV, by rw [inter_assoc, inter_eq_right.2 sub]⟩

theorem iUnion {ι : Type} {U : ι → Set E} (h : ∀ i, IsOpenIn (U i) X) : IsOpenIn (⋃ i, U i) X := by
  choose V hV eq using h
  exact ⟨⋃ i, V i, isOpen_iUnion hV, by ext; simp [eq]⟩

theorem union : IsOpenIn U X → IsOpenIn V X → IsOpenIn (U ∪ V) X := by
  rintro ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩
  exact ⟨U ∪ V, hU.union hV, (union_inter_distrib_right ..).symm⟩

theorem of_isOpen (h : IsOpen U) (sub : U ⊆ X) : IsOpenIn U X := ⟨U, h, (inter_eq_left.2 sub).symm⟩

theorem isOpen (h : IsOpenIn U X) (hX : IsOpen X) : IsOpen U := by obtain ⟨V, hV, rfl⟩ := h; exact hV.inter hX

theorem diff (h : IsClosed Y) : IsOpenIn (X \ Y) X := ⟨Yᶜ, h.isOpen_compl, by ext; simp [and_comm]⟩

theorem isClosed_diff (h : IsOpenIn U X) (hX : IsClosed X) : IsClosed (X \ U) := by
  obtain ⟨V, hV, rfl⟩ := h
  rw [show X \ (V ∩ X) = X \ V by ext; simp only [mem_sdiff, mem_inter_iff]; tauto]
  exact hX.sdiff hV

/-- Being open is a local property. -/
theorem of_local (sub : U ⊆ X) (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ X ⊆ U) : IsOpenIn U X := by
  choose V hV mem le using h
  refine ⟨⋃ x : U, V x.1 x.2, isOpen_iUnion fun x => hV _ _, Set.ext fun x => ⟨fun hx => ?_, fun ⟨hx, hX⟩ => ?_⟩⟩
  · exact ⟨mem_iUnion.2 ⟨⟨x, hx⟩, mem x hx⟩, sub hx⟩
  · obtain ⟨y, hy⟩ := mem_iUnion.1 hx
    exact le _ _ ⟨hy, hX⟩

end IsOpenIn

/-- The map `f` is a homeomorphism from `A` onto an open subset of `N`. -/
structure IsOpenEmb (f : E → F) (A : Set E) (N : Set F) : Prop where
  continuousOn : ContinuousOn f A
  injOn : InjOn f A
  isOpenIn : ∀ U, IsOpenIn U A → IsOpenIn (f '' U) N

variable {f f' : E → F} {g : F → E} {A A' C : Set E} {B N N' : Set F}

theorem isOpenIn_preimage (hf : ContinuousOn f A) (maps : MapsTo f A N) (h : IsOpenIn B N) : IsOpenIn (f ⁻¹' B ∩ A) A := by
  obtain ⟨V, hV, rfl⟩ := h
  obtain ⟨U, hU, eq⟩ := continuousOn_iff'.1 hf V hV
  exact ⟨U, hU, eq ▸ Set.ext fun x => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, maps h.2⟩, h.2⟩⟩⟩

namespace IsOpenEmb

theorem isOpenIn_image (h : IsOpenEmb f A N) : IsOpenIn (f '' A) N := h.isOpenIn A (.refl A)

theorem mapsTo (h : IsOpenEmb f A N) : MapsTo f A N := fun x hx => h.isOpenIn_image.subset ⟨x, hx, rfl⟩

theorem inclusion (h : IsOpenIn A' A) : IsOpenEmb id A' A :=
  ⟨continuousOn_id, fun _ _ _ _ e => e, fun U hU => by rw [image_id]; exact hU.trans h⟩

theorem comp {k : F → H} {P : Set H} (hk : IsOpenEmb k N P) (h : IsOpenEmb f A N) : IsOpenEmb (k ∘ f) A P :=
  ⟨hk.continuousOn.comp h.continuousOn h.mapsTo, hk.injOn.comp h.injOn h.mapsTo,
    fun U hU => by rw [image_comp]; exact hk.isOpenIn _ (h.isOpenIn U hU)⟩

theorem congr (h : IsOpenEmb f A N) (eq : EqOn f f' A) : IsOpenEmb f' A N :=
  ⟨h.continuousOn.congr eq.symm, h.injOn.congr eq, fun U hU => (eq.mono hU.subset).image_eq ▸ h.isOpenIn U hU⟩

/-- The restriction to an open subset. -/
theorem restrict (h : IsOpenEmb f A N) (hA : IsOpenIn A' A) : IsOpenEmb f A' N := h.comp (inclusion hA)

theorem enlarge (h : IsOpenEmb f A N) (hN : IsOpenIn N N') : IsOpenEmb f A N' := (inclusion hN).comp h

/-- The part of the embedding that lies over a subspace. -/
theorem restrictPreimage (h : IsOpenEmb f A N) (sub : N' ⊆ N) (hA : ∀ x, x ∈ A' ↔ x ∈ A ∧ f x ∈ N') : IsOpenEmb f A' N' := by
  have le : A' ⊆ A := fun x hx => ((hA x).1 hx).1
  refine ⟨h.continuousOn.mono le, h.injOn.mono le, ?_⟩
  rintro _ ⟨V, hV, rfl⟩
  have : f '' (V ∩ A') = f '' (V ∩ A) ∩ N' := by
    ext y; simp only [mem_image, mem_inter_iff, hA]; grind
  exact this ▸ (h.isOpenIn _ ⟨V, hV, rfl⟩).restrict sub

theorem codRestrict (h : IsOpenEmb f A N) (sub : N' ⊆ N) (maps : MapsTo f A N') : IsOpenEmb f A N' :=
  h.restrictPreimage sub fun _ => ⟨fun hx => ⟨hx, maps hx⟩, And.left⟩

theorem mem_image_iff (h : IsOpenEmb f A N) (sub : C ⊆ A) {x : E} (hx : x ∈ A) : f x ∈ f '' C ↔ x ∈ C :=
  h.injOn.mem_image_iff sub hx

/-- Removing a set and its image. -/
theorem diff (h : IsOpenEmb f A N) (sub : C ⊆ A) : IsOpenEmb f (A \ C) (N \ f '' C) :=
  h.restrictPreimage (fun _ h => h.1) fun _ => ⟨fun hx => ⟨hx.1, h.mapsTo hx.1, mt (h.mem_image_iff sub hx.1).1 hx.2⟩,
    fun hx => ⟨hx.1, mt (h.mem_image_iff sub hx.1).2 hx.2.2⟩⟩

/-- A map with a continuous inverse on an open subset. -/
theorem of_inverse (hf : ContinuousOn f A) (hg : ContinuousOn g B) (maps : MapsTo f A B) (maps' : MapsTo g B A)
    (left : ∀ x ∈ A, g (f x) = x) (right : ∀ y ∈ B, f (g y) = y) (hB : IsOpenIn B N) : IsOpenEmb f A N := by
  refine ⟨hf, fun x hx y hy e => by rw [← left x hx, e, left y hy], fun U hU => ?_⟩
  have : f '' U = g ⁻¹' U ∩ B := Set.ext fun y =>
    ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨by rwa [mem_preimage, left x (hU.subset hx)], maps (hU.subset hx)⟩,
      fun hy => ⟨g y, hy.1, right y hy.2⟩⟩
  exact this ▸ (isOpenIn_preimage hg maps' hU).trans hB

/-- The inverse of an open embedding. -/
theorem inverse (h : IsOpenEmb f A N) (left : ∀ x ∈ A, g (f x) = x) : IsOpenEmb g (f '' A) A := by
  refine of_inverse (continuousOn_iff'.2 fun U hU => ?_) h.continuousOn (by rintro _ ⟨x, hx, rfl⟩; rwa [left x hx])
    (mapsTo_image f A) (by rintro _ ⟨x, hx, rfl⟩; rw [left x hx]) left (.refl A)
  obtain ⟨V, hV, eq⟩ := (h.isOpenIn _ ⟨U, hU, rfl⟩).restrict h.isOpenIn_image.subset
  refine ⟨V, hV, eq ▸ ?_⟩
  ext y; simp only [mem_image, mem_inter_iff, mem_preimage]; grind

/-- A continuous injection of a compact space is a homeomorphism onto its image. -/
theorem of_isCompact [T2Space F] (hA : IsCompact A) (hf : ContinuousOn f A) (inj : InjOn f A) : IsOpenEmb f A (f '' A) := by
  refine ⟨hf, inj, ?_⟩
  rintro _ ⟨V, hV, rfl⟩
  refine ⟨(f '' (A ∩ Vᶜ))ᶜ,
    ((hA.inter_right hV.isClosed_compl).image_of_continuousOn (hf.mono inter_subset_left)).isClosed.isOpen_compl,
    Set.ext fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun ⟨z, hz, e⟩ => hz.2 (inj hz.1 hx.2 e ▸ hx.1), x, hx.2, rfl⟩
  · rintro ⟨no, x, hx, rfl⟩
    exact ⟨x, ⟨by_contra fun h => no ⟨x, ⟨hx, h⟩, rfl⟩, hx⟩, rfl⟩

end IsOpenEmb

/-- Continuity can be checked on each of two closed sets. -/
theorem continuousOn_of_closed_cover {C C' : Set E} (hC : IsClosed C) (hC' : IsClosed C') (cover : A ⊆ C ∪ C')
    (h : ContinuousOn f (A ∩ C)) (h' : ContinuousOn f (A ∩ C')) : ContinuousOn f A := by
  have part {C : Set E} (hC : IsClosed C) (h : ContinuousOn f (A ∩ C)) {x} (hx : x ∈ A) :
      ContinuousWithinAt f (A ∩ C) x := by
    by_cases mem : x ∈ C
    · exact h x ⟨hx, mem⟩
    · exact continuousWithinAt_of_notMem_closure fun bad => mem (closure_minimal inter_subset_right hC bad)
  exact fun x hx => ((part hC h hx).union (part hC' h' hx)).mono fun y hy => (cover hy).imp (⟨hy, ·⟩) (⟨hy, ·⟩)

end FourSphere
