import FourSphere.Homotopy.Paths

/-!
# Local embeddings

A map that is an open embedding near each point of a compact set, and is injective on that set, is an open embedding of
a neighbourhood of it. So a product neighbourhood of a knot needs to be checked only along the knot.
-/
namespace FourSphere

open Set Function Filter Topology

variable {E F D : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace D] {f f' : E → F} {g : F → D}
  {A A' C : Set E} {N N' : Set F} {P : Set D} {x : E}

/-- The map `f` takes a neighbourhood of `x` in `A` homeomorphically onto an open subset of `N`. -/
def IsLocalEmbAt (f : E → F) (A : Set E) (N : Set F) (x : E) : Prop := ∃ U, IsOpenIn U A ∧ x ∈ U ∧ IsOpenEmb f U N

theorem IsOpenEmb.isLocalEmbAt (h : IsOpenEmb f A N) (hx : x ∈ A) : IsLocalEmbAt f A N x := ⟨A, .refl A, hx, h⟩

theorem IsOpenIn.prod_left (h : IsOpenIn A' A) (P : Set D) : IsOpenIn (P ×ˢ A') (P ×ˢ A) := by
  obtain ⟨V, hV, rfl⟩ := h
  exact ⟨Prod.snd ⁻¹' V, hV.preimage continuous_snd, Set.ext fun _ => and_left_comm⟩

namespace IsLocalEmbAt

theorem comp (hg : IsLocalEmbAt g N P (f x)) (hf : IsLocalEmbAt f A N x) : IsLocalEmbAt (g ∘ f) A P x := by
  obtain ⟨U, hU, hx, hf⟩ := hf
  obtain ⟨V, hV, hy, hg⟩ := hg
  have isOpen := isOpenIn_preimage hf.continuousOn hf.mapsTo hV
  exact ⟨_, isOpen.trans hU, ⟨hy, hx⟩, hg.comp ((hf.restrict isOpen).codRestrict hV.subset fun _ h => h.1)⟩

theorem congr (h : IsLocalEmbAt f A N x) (eq : ∀ᶠ y in 𝓝 x, y ∈ A → f y = f' y) : IsLocalEmbAt f' A N x := by
  obtain ⟨U, hU, hx, hf⟩ := h
  obtain ⟨V, eq, hV, mem⟩ := eventually_nhds_iff.1 eq
  have isOpen : IsOpenIn (V ∩ U) U := ⟨V, hV, rfl⟩
  exact ⟨_, isOpen.trans hU, ⟨mem, hx⟩, (hf.restrict isOpen).congr fun y hy => eq y hy.1 (hU.subset hy.2)⟩

theorem enlarge (h : IsLocalEmbAt f A N x) (hA : IsOpenIn A A') (hN : IsOpenIn N N') : IsLocalEmbAt f A' N' x :=
  h.imp fun _ h => ⟨h.1.trans hA, h.2.1, h.2.2.enlarge hN⟩

theorem restrict (h : IsLocalEmbAt f A N x) (hA : IsOpenIn A' A) (hN : IsOpenIn N' N) (hx : x ∈ A') (hy : f x ∈ N') :
    IsLocalEmbAt f A' N' x :=
  comp (g := id) ⟨N', hN, hy, .inclusion (.refl N')⟩ (comp (f := id) h ((IsOpenEmb.inclusion hA).isLocalEmbAt hx))

/-- The product with an identity map. -/
theorem prod_left (h : IsLocalEmbAt f A N x) {p : D} (hp : p ∈ P) :
    IsLocalEmbAt (fun a : D × E => (a.1, f a.2)) (P ×ˢ A) (P ×ˢ N) (p, x) := by
  obtain ⟨U, hU, hx, hf⟩ := h
  have : Nonempty E := ⟨x⟩
  have left : ∀ x ∈ U, invFunOn f U (f x) = x := fun _ hx => hf.injOn.leftInvOn_invFunOn hx
  have inverse := (hf.inverse left).isMap
  refine ⟨P ×ˢ U, hU.prod_left P, ⟨hp, hx⟩, .of_inverse (g := fun a => (a.1, invFunOn f U a.2)) (B := P ×ˢ (f '' U))
    (continuous_fst.continuousOn.prodMk (hf.isMap.comp .snd).continuousOn)
    (continuous_fst.continuousOn.prodMk (inverse.comp .snd).continuousOn) (fun _ h => ⟨h.1, _, h.2, rfl⟩)
    (fun _ h => ⟨h.1, inverse.mapsTo h.2⟩) (fun a h => Prod.ext rfl (left _ h.2)) ?_ (hf.isOpenIn_image.prod_left P)⟩
  rintro ⟨q, _⟩ ⟨-, y, hy, rfl⟩
  simp only [left y hy]

end IsLocalEmbAt

/-- A local embedding that is injective on a compact set embeds a neighbourhood of it. -/
theorem exists_isOpenEmb_of_local [T2Space F] (compact : IsCompact C) (inj : InjOn f C)
    (h : ∀ x ∈ C, IsLocalEmbAt f A N x) : ∃ W, IsOpen W ∧ C ⊆ W ∧ IsOpenEmb f (W ∩ A) N := by
  have near (c : C) : ∃ U, IsOpen U ∧ ↑c ∈ U ∩ A ∧ IsOpenEmb f (U ∩ A) N := by
    obtain ⟨_, ⟨U, hU, rfl⟩, emb⟩ := h c c.2
    exact ⟨U, hU, emb⟩
  choose U hU mem emb using near
  have continuous {x c} (hx : x ∈ U c ∩ A) : ContinuousWithinAt f A x :=
    ((emb c).continuousOn x hx).mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨U c, hU c, hx.1, Subset.rfl⟩)
  obtain ⟨_, ⟨V, hV, rfl⟩, sub, injOn⟩ := InjOn.exists_isOpen_superset (f := fun x : A => f x) (s := Subtype.val ⁻¹' C)
    (fun x hx y hy eq => Subtype.ext (inj hx hy eq))
    (IsInducing.subtypeVal.isCompact_preimage' compact fun x hx => ⟨⟨x, (mem ⟨x, hx⟩).2⟩, rfl⟩)
    (fun x hx => (tendsto_nhdsWithin_iff_subtype x.2 f _).1 (continuous (mem ⟨x, hx⟩)))
    fun x hx => ⟨Subtype.val ⁻¹' U ⟨x, hx⟩, ((hU _).preimage continuous_subtype_val).mem_nhds (mem ⟨x, hx⟩).1,
      fun y hy z hz eq => Subtype.ext ((emb _).injOn ⟨hy, y.2⟩ ⟨hz, z.2⟩ eq)⟩
  have hW : IsOpen (V ∩ ⋃ c, U c) := hV.inter (isOpen_iUnion hU)
  refine ⟨_, hW, fun c hc => ⟨@sub ⟨c, (mem ⟨c, hc⟩).2⟩ hc, mem_iUnion.2 ⟨⟨c, hc⟩, (mem ⟨c, hc⟩).1⟩⟩, fun x hx => ?_,
    fun x hx y hy eq => congrArg Subtype.val (@injOn ⟨x, hx.2⟩ hx.1.1 ⟨y, hy.2⟩ hy.1.1 eq), fun O hO => ?_⟩
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hx.1.2
    exact (continuous ⟨hc, hx.2⟩).mono inter_subset_right
  · have covered : O ⊆ (⋃ c, U c) ∩ A := fun x hx => ⟨(hO.subset hx).1.2, (hO.subset hx).2⟩
    rw [← inter_eq_left.2 covered, iUnion_inter, inter_iUnion, image_iUnion]
    exact .iUnion fun c => (emb c).isOpenIn _ ((hO.trans ⟨_, hW, rfl⟩).restrict inter_subset_right)

end FourSphere
