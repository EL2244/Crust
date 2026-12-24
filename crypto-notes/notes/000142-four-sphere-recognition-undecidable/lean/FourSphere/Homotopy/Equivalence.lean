import FourSphere.Homotopy.Marking

/-!
# Maps that induce an isomorphism of fundamental groups

Markings can be pulled back and pushed forward along such a map. Homotopy equivalences are such maps, and so are the
projections that forget a simply connected factor.
-/
noncomputable section

namespace FourSphere

open Set Function Holonomy
open scoped ContinuousMap

variable {E F D G H : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace D] [Group G] [Group H]
  {X A : Set E} {Y : Set F} {Z : Set D} {φ φ' : E → F} {ψ : F → D}

/-! ## Homotopy equivalent spaces -/

theorem _root_.ContinuousMap.HomotopyEquiv.isPathConnected (e : X ≃ₕ Y) (hY : IsPathConnected Y) : IsPathConnected X :=
  let ⟨y⟩ := hY.nonempty.to_subtype
  .of_base (e.symm y) fun x => ⟨((hY.path y (e x)).map e.symm.continuous).trans (e.left_inv.some.evalAt x)⟩

/-- **The fundamental group is a homotopy invariant.** -/
theorem _root_.ContinuousMap.HomotopyEquiv.nonempty_mulEquiv (e : X ≃ₕ Y) (m : Marking X G) (m' : Marking Y H) :
    Nonempty (G ≃* H) :=
  let ⟨x⟩ := m.nonempty.to_subtype
  have iso : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)
  ⟨(m.equiv x).symm.trans (iso.trans (m'.equiv _))⟩

theorem _root_.ContinuousMap.HomotopyEquiv.nonempty_marking (e : X ≃ₕ Y) (m : Marking Y G) : Nonempty (Marking X G) :=
  let ⟨_, _, _, hu⟩ := (e.isPathConnected m.isPathConnected).exists_isMarking
  (e.nonempty_mulEquiv hu.toMarking m).map hu.toMarking.ofEquiv

/-! ## Maps that are given by formulas -/

/-- The spaces `X` and `Y` are path connected, and `φ` induces an isomorphism of their fundamental groups. -/
structure IsPiOneIso (φ : E → F) (X : Set E) (Y : Set F) : Prop where
  isMap : IsMap φ X Y
  exists_marking : ∃ (G : Type) (_ : Group G) (m : Holonomy Y G), m.IsMarking ∧ (m.comap isMap).IsMarking

namespace IsPiOneIso

theorem isPathConnected_source (h : IsPiOneIso φ X Y) : IsPathConnected X :=
  let ⟨_, _, _, _, hm⟩ := h.exists_marking; hm.isPathConnected

theorem isPathConnected_target (h : IsPiOneIso φ X Y) : IsPathConnected Y :=
  let ⟨_, _, _, hm, _⟩ := h.exists_marking; hm.isPathConnected

theorem isMarking_comap (h : IsPiOneIso φ X Y) {m : Holonomy Y G} : (m.comap h.isMap).IsMarking ↔ m.IsMarking := by
  obtain ⟨hφ, _, _, u, hu, hu'⟩ := h
  obtain ⟨f, hf⟩ := hu.exists_induces m (.inclusion Subset.rfl)
  exact ((hf.comp (induces_comap u hφ)).isMarking_iff hu').trans (hf.isMarking_iff hu).symm

/-- A marking of the source gives a marking of the target. -/
theorem exists_push (h : IsPiOneIso φ X Y) {m : Holonomy X G} (hm : m.IsMarking) :
    ∃ m' : Holonomy Y G, m'.IsMarking ∧ m.Induces m' φ (.id G) := by
  obtain ⟨hφ, _, _, u, hu, hu'⟩ := h
  obtain ⟨f, hf⟩ := hu'.exists_induces m (.inclusion Subset.rfl)
  obtain ⟨a, ha⟩ := hf.exists_gauge
  refine ⟨u.map f, hu.map ((hf.isMarking_iff hu').1 hm), hφ, fun x => (a x)⁻¹, fun x y p => ?_⟩
  rw [show m.hol p = _ from ha x y p]
  simp [mul_assoc]

theorem comp (k : IsPiOneIso ψ Y Z) (h : IsPiOneIso φ X Y) : IsPiOneIso (ψ ∘ φ) X Z :=
  let ⟨G, _, m, hm, hm'⟩ := k.exists_marking
  ⟨k.isMap.comp h.isMap, G, _, m, hm, h.isMarking_comap.2 hm'⟩

theorem of_comp_left (k : IsPiOneIso ψ Y Z) (hφ : IsMap φ X Y) (h : IsPiOneIso (ψ ∘ φ) X Z) : IsPiOneIso φ X Y :=
  let ⟨G, _, _, hm, hm'⟩ := k.exists_marking
  ⟨hφ, G, _, _, hm', h.isMarking_comap.2 hm⟩

theorem of_comp_right (h : IsPiOneIso φ X Y) (hψ : IsMap ψ Y Z) (k : IsPiOneIso (ψ ∘ φ) X Z) : IsPiOneIso ψ Y Z :=
  let ⟨G, _, m, hm, hm'⟩ := k.exists_marking
  ⟨hψ, G, _, m, hm, h.isMarking_comap.1 hm'⟩

theorem of_induces {m : Holonomy X G} {m' : Holonomy Y H} {f : G →* H} (h : m.Induces m' φ f) (hm : m.IsMarking)
    (hm' : m'.IsMarking) (hf : Bijective f) : IsPiOneIso φ X Y :=
  ⟨h.isMap, H, _, m', hm', (h.isMarking_iff hm).2 hf⟩

theorem homotopic (h : IsPiOneIso φ X Y) (k : MapsHomotopic φ φ' X Y) : IsPiOneIso φ' X Y :=
  let ⟨_, _, m, hm, hm'⟩ := h.exists_marking
  of_induces ((induces_comap m h.isMap).homotopic k) hm' hm bijective_id

theorem congr (h : IsPiOneIso φ X Y) (eq : ∀ x ∈ X, φ x = φ' x) : IsPiOneIso φ' X Y :=
  h.homotopic (.of_eqOn h.isMap eq)

theorem isSimplyConnected_iff (h : IsPiOneIso φ X Y) : IsSimplyConnected X ↔ IsSimplyConnected Y :=
  let ⟨_, _, _, hm, hm'⟩ := h.exists_marking
  hm'.isSimplyConnected_iff.trans hm.isSimplyConnected_iff.symm

/-- A homotopy equivalence. -/
theorem of_homotopyInverse {ψ : F → E} (hφ : IsMap φ X Y) (hψ : IsMap ψ Y X) (left : MapsHomotopic (ψ ∘ φ) id X X)
    (right : MapsHomotopic (φ ∘ ψ) id Y Y) (connected : IsPathConnected X ∨ IsPathConnected Y) : IsPiOneIso φ X Y := by
  let e : X ≃ₕ Y := ⟨hφ.toContinuousMap, hψ.toContinuousMap, left.2.2, right.2.2⟩
  obtain ⟨_, _, u, hu⟩ := (connected.elim id e.isPathConnected).exists_isMarking
  obtain ⟨_, _, v, hv⟩ := (connected.elim e.symm.isPathConnected id).exists_isMarking
  obtain ⟨f, hf⟩ := hu.exists_induces v hφ
  obtain ⟨g, hg⟩ := hv.exists_induces u hψ
  exact of_induces hf hu hv ⟨Injective.of_comp (f := g) ((((hg.comp hf).homotopic left).isMarking_iff hu).1 hu).1,
    Surjective.of_comp (g := g) ((((hf.comp hg).homotopic right).isMarking_iff hv).1 hv).2⟩

/-- A homeomorphism. -/
theorem of_inverse {ψ : F → E} (hφ : IsMap φ X Y) (hψ : IsMap ψ Y X) (left : ∀ x ∈ X, ψ (φ x) = x)
    (right : ∀ y ∈ Y, φ (ψ y) = y) (connected : IsPathConnected X ∨ IsPathConnected Y) : IsPiOneIso φ X Y :=
  of_homotopyInverse hφ hψ (.of_eqOn (hψ.comp hφ) left) (.of_eqOn (hφ.comp hψ) right) connected

/-- A homeomorphism, given as an open embedding that is onto. -/
theorem of_isOpenEmb (h : IsOpenEmb φ X Y) (onto : φ '' X = Y) (connected : IsPathConnected X ∨ IsPathConnected Y) :
    IsPiOneIso φ X Y := by
  have : Nonempty E := connected.elim (fun ⟨x, _⟩ => ⟨x⟩) fun ⟨_, hy, _⟩ => ⟨(onto ▸ hy : _ ∈ φ '' X).choose⟩
  have left : ∀ x ∈ X, invFunOn φ X (φ x) = x := fun _ hx => h.injOn.leftInvOn_invFunOn hx
  refine of_inverse h.isMap (onto ▸ h.inverse left).isMap left (fun y hy => ?_) connected
  obtain ⟨x, hx, rfl⟩ : y ∈ φ '' X := onto ▸ hy
  rw [left x hx]

/-- Forgetting a simply connected factor. -/
theorem snd (hX : IsSimplyConnected X) (hY : IsPathConnected Y) : IsPiOneIso Prod.snd (X ×ˢ Y) Y :=
  let ⟨G, _, m, hm⟩ := hY.exists_isMarking
  ⟨.snd, G, _, m, hm, hX.nonempty.prod hY.nonempty, fun eq => Path.homotopic_of_fst_snd (hX.homotopic _ _) (hm.injective eq),
    fun a b g => let ⟨q, hq⟩ := hm.surjective ⟨_, a.2.2⟩ ⟨_, b.2.2⟩ g
      ⟨(hX.isPathConnected.path ⟨_, a.2.1⟩ ⟨_, b.2.1⟩).pair q, hq⟩⟩

/-- Any map between simply connected spaces. -/
theorem of_isSimplyConnected (hφ : IsMap φ X Y) (hX : IsSimplyConnected X) (hY : IsSimplyConnected Y) :
    IsPiOneIso φ X Y :=
  let ⟨m⟩ := hY.nonempty_marking (G := Unit)
  ⟨hφ, _, _, _, m.isMarking, hX.nonempty, fun _ => hX.homotopic _ _,
    fun x y _ => ⟨hX.isPathConnected.path x y, Subsingleton.elim _ _⟩⟩

protected theorem id (hX : IsPathConnected X) : IsPiOneIso id X X :=
  let ⟨G, _, m, hm⟩ := hX.exists_isMarking
  ⟨.inclusion Subset.rfl, G, _, m, hm, hm⟩

theorem inr (hX : IsSimplyConnected X) (hY : IsPathConnected Y) {x : E} (hx : x ∈ X) : IsPiOneIso (x, ·) Y (X ×ˢ Y) :=
  (snd hX hY).of_comp_left (.inr hx) (.id hY)

theorem swap (hX : IsPathConnected X) (hY : IsPathConnected Y) : IsPiOneIso Prod.swap (X ×ˢ Y) (Y ×ˢ X) :=
  of_inverse (ψ := Prod.swap) (.of_continuous (continuous_snd.prodMk continuous_fst) fun _ h => ⟨h.2, h.1⟩)
    (.of_continuous (continuous_snd.prodMk continuous_fst) fun _ h => ⟨h.2, h.1⟩) (fun _ _ => rfl) (fun _ _ => rfl)
    (.inl (hX.prod hY))

theorem fst (hX : IsPathConnected X) (hY : IsSimplyConnected Y) : IsPiOneIso Prod.fst (X ×ˢ Y) X :=
  (snd hY hX).comp (swap hX hY.isPathConnected)

theorem inl (hX : IsPathConnected X) (hY : IsSimplyConnected Y) {y : F} (hy : y ∈ Y) : IsPiOneIso (·, y) X (X ×ˢ Y) :=
  (swap hY.isPathConnected hX).comp (inr hY hX hy)

theorem prodMap {C : Type} [TopologicalSpace C] {W : Set C} {ψ : D → C} (h : IsPiOneIso φ X Y) (k : IsPiOneIso ψ Z W) :
    IsPiOneIso (fun a => (φ a.1, ψ a.2)) (X ×ˢ Z) (Y ×ˢ W) :=
  let ⟨_, _, _, hm, hm'⟩ := h.exists_marking
  let ⟨_, _, _, hk, hk'⟩ := k.exists_marking
  ⟨⟨(h.isMap.comp .fst).continuousOn.prodMk (k.isMap.comp .snd).continuousOn,
    fun _ ha => ⟨h.isMap.mapsTo ha.1, k.isMap.mapsTo ha.2⟩⟩, _, _, _, hm.prod hk, hm'.prod hk'⟩

/-- Every loop in the target is homotopic to the image of a loop. -/
theorem exists_lift (h : IsPiOneIso φ X Y) (x : X) (p : Path (⟨φ x, h.isMap.mapsTo x.2⟩ : Y) ⟨φ x, h.isMap.mapsTo x.2⟩) :
    ∃ q : Path x x, (q.image h.isMap).Homotopic p :=
  let ⟨_, _, m, hm, hm'⟩ := h.exists_marking
  (hm'.surjective x x (m.hol p)).imp fun _ => hm.injective

end IsPiOneIso

/-- An embedding is a homeomorphism from any subspace onto its image. -/
theorem IsOpenEmb.isPiOneIso (h : IsOpenEmb φ X Y) (sub : A ⊆ X) (hA : IsPathConnected A) : IsPiOneIso φ A (φ '' A) :=
  .of_isOpenEmb (h.restrictPreimage (h.mapsTo.mono_left sub).image_subset fun _ =>
    ⟨fun hx => ⟨sub hx, _, hx, rfl⟩, fun hx => (h.mem_image_iff sub hx.1).1 hx.2⟩) rfl (.inl hA)

/-- Transport of a marking along a homeomorphism. -/
theorem Marking.exists_image (m : Marking X G) (h : IsOpenEmb φ X Y) (onto : φ '' X = Y) :
    ∃ m' : Marking Y G, ∀ γ g, m.Reads γ g → m'.Reads (φ ∘ γ) g :=
  let ⟨_, hm', induces⟩ := (IsPiOneIso.of_isOpenEmb h onto (.inl m.isPathConnected)).exists_push m.isMarking
  ⟨hm'.toMarking, fun _ _ => induces.reads⟩

end FourSphere
