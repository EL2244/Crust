import RelationGap.Background.Topology.Disc

/-!
# Attaching cells

`Attachment A B Φ` says that the subspace B is obtained from the subspace A by attaching n-cells, with characteristic maps
Φ. This is the form in which CW complexes and their covers are used.
-/

noncomputable section

open Set Filter Topology

namespace RelationGap

variable {X Y J : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {A B : Set X} {Φ : J → C(Disc n, X)}

/-- The part of O in A is open in A. -/
def OpenIn (A O : Set X) : Prop := ∀ a ∈ A, a ∈ O → O ∈ 𝓝[A] a

theorem OpenIn.mono {O : Set X} (h : OpenIn B O) (hAB : A ⊆ B) : OpenIn A O :=
  fun a ha hO => nhdsWithin_mono a hAB (h a (hAB ha) hO)

theorem OpenIn.eventually {O : Set X} (h : OpenIn A O) {a : X} (ha : a ∈ A) (hO : a ∈ O) : ∀ᶠ x in 𝓝 a, x ∈ A → x ∈ O :=
  eventually_nhdsWithin_iff.1 (h a ha hO)

theorem OpenIn.preimage {O : Set X} (h : OpenIn A O) (f : C(Y, X)) (hf : ∀ y, f y ∈ A) : IsOpen (f ⁻¹' O) :=
  isOpen_iff_mem_nhds.2 fun y hy =>
    ((f.continuous.tendsto y).eventually (h.eventually (hf y) hy)).mono fun z hz => hz (hf z)

/-- B is the disjoint union of A and the open cells, whose boundaries lie in A, and it has the quotient topology. -/
structure Attachment (A B : Set X) (Φ : J → C(Disc n, X)) : Prop where
  mem_iff {b : X} : b ∈ B ↔ b ∈ A ∨ ∃ j x, Φ j x = b
  cell_mem_iff {j : J} {x : Disc n} : Φ j x ∈ A ↔ x ∈ Disc.sphere n
  injective {i j : J} {x y : Disc n} : x ∉ Disc.sphere n → Φ i x = Φ j y → i = j ∧ x = y
  openIn {O : Set X} : OpenIn A O → (∀ j, IsOpen (Φ j ⁻¹' O)) → OpenIn B O

namespace Attachment

theorem subset (h : Attachment A B Φ) : A ⊆ B := fun _ ha => h.mem_iff.2 (.inl ha)

theorem cell_mem (h : Attachment A B Φ) (j : J) (x : Disc n) : Φ j x ∈ B := h.mem_iff.2 (.inr ⟨j, x, rfl⟩)

/-- Functions on A and on the discs that agree on the spheres fit together. -/
theorem exists_glue (h : Attachment A B Φ) {T : Type} (f : X → T) (g : J → Disc n → T)
    (hfg : ∀ j, ∀ x ∈ Disc.sphere n, g j x = f (Φ j x)) :
    ∃ F : X → T, (∀ a ∈ A, F a = f a) ∧ ∀ j x, F (Φ j x) = g j x := by
  have (b : X) : ∃ t : T, (b ∈ A → t = f b) ∧ ∀ j x, Φ j x = b → t = g j x := by
    by_cases hb : ∃ j x, x ∉ Disc.sphere n ∧ Φ j x = b
    · obtain ⟨j, x, hx, rfl⟩ := hb
      refine ⟨g j x, fun hA => (hx (h.cell_mem_iff.1 hA)).elim, fun i y e => ?_⟩
      obtain ⟨rfl, rfl⟩ := h.injective hx e.symm
      rfl
    · exact ⟨f b, fun _ => rfl, fun j x e => by rw [hfg j x (not_not.1 fun hx => hb ⟨j, x, hx, e⟩), e]⟩
  choose F hA hΦ using this
  exact ⟨F, hA, fun j x => hΦ _ j x rfl⟩

theorem continuousOn (h : Attachment A B Φ) {f : X → Y} (hA : ContinuousOn f A)
    (hΦ : ∀ j, Continuous fun x => f (Φ j x)) : ContinuousOn f B :=
  fun b hb => tendsto_nhds.2 fun V hV =>
    h.openIn (O := f ⁻¹' V) (fun a ha haV => hA a ha (hV.mem_nhds haV)) (fun j => hV.preimage (hΦ j)) b hb

/-- An open subset of the interior of a cell is open in B. -/
theorem openIn_image (h : Attachment A B Φ) (j : J) {V : Set (Disc n)} (hV : IsOpen V)
    (hS : ∀ x ∈ V, x ∉ Disc.sphere n) : OpenIn B (Φ j '' V) := by
  refine h.openIn ?_ fun i => isOpen_iff_mem_nhds.2 ?_
  · rintro _ ha ⟨x, hx, rfl⟩
    exact (hS x hx (h.cell_mem_iff.1 ha)).elim
  · rintro y ⟨x, hx, e⟩
    obtain ⟨rfl, rfl⟩ := h.injective (hS x hx) e
    exact mem_of_superset (hV.mem_nhds hx) fun z hz => ⟨z, hz, rfl⟩

/-- The part of B outside the inner halves of the cells is open in B. -/
theorem openIn_collar (h : Attachment A B Φ) : OpenIn B {b | ∀ j x, Φ j x = b → 1 / 2 < ‖x.1‖} := by
  have outer {x : Disc n} (hx : ‖x.1‖ = 1) : 1 / 2 < ‖x.1‖ := by linarith
  refine h.openIn (fun a _ _ => ?_) fun i => isOpen_iff_mem_nhds.2 fun y hy => ?_
  · exact mem_of_superset self_mem_nhdsWithin fun b hb j x e => outer (h.cell_mem_iff.1 (e ▸ hb))
  · filter_upwards [(isOpen_lt continuous_const continuous_subtype_val.norm).mem_nhds (hy i y rfl)] with z hz j x e
    by_cases hx : x ∈ Disc.sphere n
    · exact outer hx
    · exact (h.injective hx e).2 ▸ hz

/-- There is a deformation of B that fixes A and pushes every cell outwards. -/
theorem exists_push (h : Attachment A B Φ) : ∃ H : I × X → X, ContinuousOn H (univ ×ˢ B) ∧
    (∀ t, ∀ a ∈ A, H (t, a) = a) ∧ ∀ t j x, H (t, Φ j x) = Φ j (Disc.expand (t, x)) := by
  -- The tracks of the points fit together into a continuous map to the space of paths.
  let track (j : J) : C(Disc n, C(I, X)) := ((Φ j).comp (Disc.expand.comp .prodSwap)).curry
  obtain ⟨H, hA, hΦ⟩ := h.exists_glue (ContinuousMap.const I) (track ·)
    fun j x hx => ContinuousMap.ext fun t => congrArg (Φ j) (Disc.expand_of_mem_sphere t hx)
  have : ContinuousOn H B := h.continuousOn (ContinuousMap.continuous_const'.continuousOn.congr hA)
    fun j => (track j).continuous.congr fun x => (hΦ j x).symm
  exact ⟨fun p => H p.2 p.1, (this.comp continuousOn_snd fun _ hp => hp.2).eval continuousOn_fst,
    fun t a ha => congr($(hA a ha) t), fun t j x => congr($(hΦ j x) t)⟩

/-- B may be taken as the ambient space. -/
theorem restrict (h : Attachment A B Φ) :
    Attachment (X := B) (Subtype.val ⁻¹' A) univ
      fun j => ⟨fun x => ⟨Φ j x, h.cell_mem j x⟩, (Φ j).continuous.subtype_mk _⟩ where
  mem_iff {b} := by simpa [Subtype.ext_iff] using h.mem_iff.1 b.2
  cell_mem_iff := h.cell_mem_iff
  injective hx e := h.injective hx (congrArg Subtype.val e)
  openIn {O} hA hΦ b _ hb := by
    have hO : OpenIn B {x | ∀ hx : x ∈ B, ⟨x, hx⟩ ∈ O} := by
      refine h.openIn (fun a ha haO => ?_) fun j => ?_
      · obtain ⟨U, hU, hUO⟩ := (mem_nhds_subtype _ _ _).1 (hA.eventually (a := ⟨a, h.subset ha⟩) ha (haO _))
        exact eventually_nhdsWithin_iff.2 (mem_of_superset hU fun x hx hxA hxB => @hUO ⟨x, hxB⟩ hx hxA)
      · exact isOpen_iff_mem_nhds.2 fun x hx =>
          mem_of_superset ((hΦ j).mem_nhds (hx (h.cell_mem j x))) fun _ hy _ => hy
    exact mem_nhdsWithin_of_mem_nhds <| (mem_nhds_subtype _ _ _).2
      ⟨_, hO.eventually b.2 fun _ => hb, fun x hx => hx x.2 x.2⟩

/-- The cells can be attached in two batches. -/
theorem split (h : Attachment A B Φ) {J₁ J₂ : Type} (e₁ : J₁ → J) (e₂ : J₂ → J)
    (he : Function.Bijective (Sum.elim e₁ e₂)) :
    Attachment A (A ∪ ⋃ j, range (Φ (e₁ j))) (fun j => Φ (e₁ j)) ∧
    Attachment (A ∪ ⋃ j, range (Φ (e₁ j))) B fun j => Φ (e₂ j) := by
  have mem {b} : b ∈ A ∪ ⋃ j, range (Φ (e₁ j)) ↔ b ∈ A ∨ ∃ j x, Φ (e₁ j) x = b := or_congr_right mem_iUnion
  generalize A ∪ ⋃ j, range (Φ (e₁ j)) = M at mem ⊢
  have first (j x) : Φ (e₁ j) x ∈ M := mem.2 (.inr ⟨j, x, rfl⟩)
  have second {j x} : Φ (e₂ j) x ∈ M ↔ x ∈ Disc.sphere n := by
    rw [mem, h.cell_mem_iff, or_iff_left_iff_imp]
    exact fun ⟨i, y, e⟩ => not_not.1 fun hx => nomatch @he.1 (.inr j) (.inl i) (h.injective hx e.symm).1
  have memB {b} : b ∈ B ↔ b ∈ M ∨ ∃ j x, Φ (e₂ j) x = b := by
    rw [h.mem_iff, mem, he.2.exists, Sum.exists, or_assoc]; rfl
  refine ⟨⟨mem, h.cell_mem_iff, fun hx e => (h.injective hx e).imp_left fun e => Sum.inl.inj (he.1 e), ?_⟩,
    memB, second, fun hx e => (h.injective hx e).imp_left fun e => Sum.inr.inj (he.1 e), ?_⟩ <;> intro O hO hΦ
  · -- Adding the interiors of the second batch to O gives an open set of B.
    have : OpenIn B {b | b ∈ M → b ∈ O} := by
      refine h.openIn (fun a ha haO => mem_of_superset (hO a ha (haO (mem.2 (.inl ha)))) fun _ hb _ => hb)
        (he.2.forall.2 (Sum.forall.2 ⟨fun j => ?_, fun j => isOpen_iff_mem_nhds.2 fun x hx => ?_⟩))
      · exact isOpen_iff_mem_nhds.2 fun x hx => mem_of_superset ((hΦ j).mem_nhds (hx (first j x))) fun _ hy _ => hy
      by_cases hS : x ∈ Disc.sphere n
      · exact (((Φ (e₂ j)).continuous.tendsto x).eventually (hO.eventually (h.cell_mem_iff.2 hS) (hx (second.2 hS)))).mono
          fun y hy hM => hy (h.cell_mem_iff.2 (second.1 hM))
      · exact mem_of_superset (Disc.isClosed_sphere.compl_mem_nhds hS) fun y hy hM => (hy (second.1 hM)).elim
    intro b hb hbO
    filter_upwards [this.mono (fun _ hx => memB.2 (.inl hx)) b hb fun _ => hbO, self_mem_nhdsWithin] with x hx using hx
  · exact h.openIn (hO.mono fun _ ha => mem.2 (.inl ha))
      (he.2.forall.2 (Sum.forall.2 ⟨fun j => hO.preimage _ (first j), hΦ⟩))

end Attachment

/-- The sphere is the box with one cell attached. -/
theorem Disc.attachment_lid (n : ℕ) : Attachment (Disc.box n) (Disc.sphere (n + 1)) fun _ : Unit => Disc.lid where
  mem_iff {_} := by rw [sphere_succ, exists_const]; rfl
  cell_mem_iff := lid_mem_box
  injective _ e := ⟨rfl, Subtype.ext (congrArg (fun z : Disc (n + 1) => Fin.tail z.1) e)⟩
  openIn {O} hO hΦ b _ hb := by
    have h₁ : ∀ᶠ x in 𝓝 b, x ∈ box n → x ∈ O := by
      by_cases h : b ∈ box n
      · exact hO.eventually h hb
      · exact mem_of_superset (isClosed_box.compl_mem_nhds h) fun _ hx hx' => (hx hx').elim
    have h₂ : IsClosed (lid '' (lid ⁻¹' O)ᶜ) := lid.continuous.isClosedMap _ (hΦ ()).isClosed_compl
    rw [sphere_succ]
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [h₁, h₂.compl_mem_nhds (x := b) (by rintro ⟨x, hx, rfl⟩; exact hx hb)] with x hbox hlid
    rintro (hx | ⟨y, rfl⟩)
    · exact hbox hx
    · exact not_not.1 fun hy => hlid ⟨y, hy, rfl⟩

end RelationGap
