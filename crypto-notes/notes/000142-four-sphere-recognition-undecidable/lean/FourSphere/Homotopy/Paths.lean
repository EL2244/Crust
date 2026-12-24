import FourSphere.Homotopy.Defs
import FourSphere.Topology.OpenEmbedding

/-!
# Maps and paths in subspaces

Our maps are given by formulas on the ambient spaces, and our paths pass from one subspace to another. This file turns them
into Mathlib's continuous maps, homotopies and paths. It ends with the principle that every path is homotopic to a
succession of short ones.
-/
noncomputable section

namespace FourSphere

open Set unitInterval

variable {ι E F D : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace D] {X A : Set E} {Y B : Set F}
  {Z : Set D} {φ φ' : E → F} {ψ : F → D}

/-- A continuous map from `X` to `Y`. -/
structure IsMap (φ : E → F) (X : Set E) (Y : Set F) : Prop where
  continuousOn : ContinuousOn φ X
  mapsTo : MapsTo φ X Y

theorem IsOpenEmb.isMap (h : IsOpenEmb φ X Y) : IsMap φ X Y := ⟨h.continuousOn, h.mapsTo⟩

namespace IsMap

theorem of_continuous (h : Continuous φ) (maps : ∀ x ∈ X, φ x ∈ Y) : IsMap φ X Y := ⟨h.continuousOn, maps⟩

theorem inclusion (sub : A ⊆ X) : IsMap id A X := ⟨continuousOn_id, sub⟩

theorem comp (hψ : IsMap ψ Y Z) (hφ : IsMap φ X Y) : IsMap (ψ ∘ φ) X Z :=
  ⟨hψ.continuousOn.comp hφ.continuousOn hφ.mapsTo, hψ.mapsTo.comp hφ.mapsTo⟩

theorem restrict (h : IsMap φ X Y) (sub : A ⊆ X) (maps : ∀ x ∈ A, φ x ∈ B) : IsMap φ A B :=
  ⟨h.continuousOn.mono sub, maps⟩

theorem fst : IsMap Prod.fst (X ×ˢ Y) X := of_continuous continuous_fst fun _ h => h.1

theorem snd : IsMap Prod.snd (X ×ˢ Y) Y := of_continuous continuous_snd fun _ h => h.2

theorem inl {b : F} (hb : b ∈ Y) : IsMap (·, b) X (X ×ˢ Y) := of_continuous (by fun_prop) fun _ h => ⟨h, hb⟩

theorem inr {x : E} (hx : x ∈ X) : IsMap (x, ·) Y (X ×ˢ Y) := of_continuous (by fun_prop) fun _ h => ⟨hx, h⟩

/-- The map between the two subspaces. -/
def toContinuousMap (h : IsMap φ X Y) : C(X, Y) :=
  ⟨fun x => ⟨φ x, h.mapsTo x.2⟩, (h.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _⟩

/-- A map on a cylinder is a homotopy between its two ends. -/
def toHomotopy {K : ℝ × E → F} (hK : IsMap K (Icc 0 1 ×ˢ X) Y) (h : IsMap φ X Y) (h' : IsMap φ' X Y)
    (ends : ∀ x ∈ X, K (0, x) = φ x ∧ K (1, x) = φ' x) : h.toContinuousMap.Homotopy h'.toContinuousMap where
  toFun a := hK.toContinuousMap ⟨(a.1, a.2), a.1.2, a.2.2⟩
  continuous_toFun := by fun_prop
  map_zero_left x := Subtype.ext (ends x x.2).1
  map_one_left x := Subtype.ext (ends x x.2).2

end IsMap

/-- The maps `φ` and `φ'` from `X` to `Y` are homotopic. -/
def MapsHomotopic (φ φ' : E → F) (X : Set E) (Y : Set F) : Prop :=
  ∃ (h : IsMap φ X Y) (h' : IsMap φ' X Y), h.toContinuousMap.Homotopic h'.toContinuousMap

theorem IsMap.mapsHomotopic {K : ℝ × E → F} (hK : IsMap K (Icc 0 1 ×ˢ X) Y)
    (ends : ∀ x ∈ X, K (0, x) = φ x ∧ K (1, x) = φ' x) : MapsHomotopic φ φ' X Y :=
  have slice (t : I) {f : E → F} (eq : ∀ x ∈ X, K (t, x) = f x) : IsMap f X Y :=
    have h := hK.comp (.inr t.2)
    ⟨h.continuousOn.congr fun x hx => (eq x hx).symm, h.mapsTo.congr eq⟩
  ⟨slice 0 fun x hx => (ends x hx).1, slice 1 fun x hx => (ends x hx).2, ⟨hK.toHomotopy _ _ ends⟩⟩

theorem MapsHomotopic.of_eqOn (h : IsMap φ X Y) (eq : ∀ x ∈ X, φ x = φ' x) : MapsHomotopic φ φ' X Y :=
  (h.comp .snd).mapsHomotopic fun x hx => ⟨rfl, eq x hx⟩

/-- **Lebesgue's number lemma,** for a map into a subspace. -/
theorem IsMap.exists_lebesgue {V : Type} [MetricSpace V] {K : Set V} {φ : V → E} (hφ : IsMap φ K X) (hK : IsCompact K)
    {U : ι → Set E} (isOpen : ∀ i, IsOpenIn (U i) X) (cover : ∀ x ∈ X, ∃ i, x ∈ U i) :
    ∃ δ > 0, ∀ a ∈ K, ∃ i, ∀ b ∈ K, dist b a < δ → φ b ∈ U i := by
  have := isCompact_iff_compactSpace.1 hK
  choose O hO eq using isOpen
  obtain ⟨δ, pos, hδ⟩ := lebesgue_number_lemma_of_metric (c := fun i => {a : K | φ a ∈ O i}) isCompact_univ
    (fun i => (hO i).preimage hφ.toContinuousMap.continuous.subtype_val)
    fun a _ => mem_iUnion.2 <| (cover _ (hφ.mapsTo a.2)).imp fun i hi => ((eq i).subset hi).1
  exact ⟨δ, pos, fun a ha => (hδ ⟨a, ha⟩ trivial).imp fun i hi b hb near =>
    (eq i).superset ⟨@hi ⟨b, hb⟩ near, hφ.mapsTo hb⟩⟩

end FourSphere

open FourSphere Set unitInterval

variable {ι E F : Type} [TopologicalSpace E] [TopologicalSpace F] {X A : Set E} {Y : Set F} {x y z : X} {φ : E → F}

/-! ## Moving a path from one subspace to another -/

namespace Path

theorem source_mem (p : Path x y) (h : ∀ t, ↑(p t) ∈ A) : ↑x ∈ A := p.source ▸ h 0

theorem target_mem (p : Path x y) (h : ∀ t, ↑(p t) ∈ A) : ↑y ∈ A := p.target ▸ h 1

/-- A path of the ambient space, in a subspace that contains it. -/
def within {a b : E} (p : Path a b) (h : ∀ t, p t ∈ A) : Path (⟨a, p.source ▸ h 0⟩ : A) ⟨b, p.target ▸ h 1⟩ where
  toFun t := ⟨p t, h t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

/-- The same path, in another subspace that contains it. -/
def restrict (p : Path x y) (h : ∀ t, ↑(p t) ∈ A) : Path (⟨x, p.source_mem h⟩ : A) ⟨y, p.target_mem h⟩ :=
  (p.map continuous_subtype_val).within h

/-- The image of a path. -/
def image (p : Path x y) (h : IsMap φ X Y) : Path (⟨φ x, h.mapsTo x.2⟩ : Y) ⟨φ y, h.mapsTo y.2⟩ :=
  p.map h.toContinuousMap.continuous

/-- Two paths, run at the same time. -/
def pair {a b : Y} (p : Path x y) (q : Path a b) : Path (⟨(x, a), x.2, a.2⟩ : ↥(X ×ˢ Y)) ⟨(y, b), y.2, b.2⟩ :=
  (p.prod q).map (Homeomorph.Set.prod X Y).symm.continuous

@[simp] theorem coe_within_apply {a b : E} (p : Path a b) (h : ∀ t, p t ∈ A) (t : I) : (p.within h t : E) = p t := rfl

@[simp] theorem coe_restrict_apply (p : Path x y) (h : ∀ t, ↑(p t) ∈ A) (t : I) : (p.restrict h t : E) = p t := rfl

@[simp] theorem coe_mono_apply (p : Path x y) (h : X ⊆ A) (t : I) : (p.mono h t : E) = p t := rfl

@[simp] theorem coe_image_apply (p : Path x y) (h : IsMap φ X Y) (t : I) : (p.image h t : F) = φ (p t) := rfl

theorem mono_trans (p : Path x y) (q : Path y z) (h : X ⊆ A) : (p.trans q).mono h = (p.mono h).trans (q.mono h) :=
  p.map_trans q _

theorem image_trans (p : Path x y) (q : Path y z) (h : IsMap φ X Y) :
    (p.trans q).image h = (p.image h).trans (q.image h) := p.map_trans q _

theorem Homotopic.image {p q : Path x y} (h : p.Homotopic q) (hφ : IsMap φ X Y) : (p.image hφ).Homotopic (q.image hφ) :=
  h.map hφ.toContinuousMap

theorem Homotopic.mono {p q : Path x y} (h : p.Homotopic q) (sub : X ⊆ A) : (p.mono sub).Homotopic (q.mono sub) :=
  h.map (.inclusion sub)

theorem Homotopic.pair {a b : Y} {p p' : Path x y} {q q' : Path a b} (h : p.Homotopic p') (k : q.Homotopic q') :
    (p.pair q).Homotopic (p'.pair q') :=
  Homotopic.map ⟨Homotopic.prodHomotopy h.some k.some⟩ ⟨_, (Homeomorph.Set.prod X Y).symm.continuous⟩

@[fun_prop] theorem continuous_curve (p : Path x y) : Continuous p.curve := p.continuous_extend.subtype_val

theorem curve_mem (p : Path x y) (t : ℝ) : p.curve t ∈ X := (p.extend t).2

@[simp] theorem curve_coe (p : Path x y) (t : I) : p.curve t = p t := congrArg Subtype.val (p.extend_extends' t)

/-- **Induction along a path.** What holds for the paths inside each set of an open cover, and is kept by products and
homotopies, holds for all paths. -/
theorem induction_on_cover {U : ι → Set E} (isOpen : ∀ i, IsOpenIn (U i) X) (cover : ∀ x ∈ X, ∃ i, x ∈ U i)
    {P : ∀ {x y : X}, Path x y → Prop} (small : ∀ i {x y : X} (p : Path x y), (∀ t, ↑(p t) ∈ U i) → P p)
    (trans : ∀ {x y z : X} (p : Path x y) (q : Path y z), P p → P q → P (p.trans q))
    (homotopic : ∀ {x y : X} {p q : Path x y}, p.Homotopic q → P p → P q) (p : Path x y) : P p := by
  choose O hO eq using isOpen
  obtain ⟨t, start, mono, ⟨N, last⟩, short⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => {s | (p s : E) ∈ O i}) (fun i => (hO i).preimage p.continuous.subtype_val)
    fun s _ => mem_iUnion.2 <| (cover _ (p s).2).imp fun i hi => ((eq i).subset hi).1
  have upTo (n : ℕ) : P (p.subpath 0 (t n)) := by
    induction n with
    | zero =>
      obtain ⟨i, hi⟩ := cover _ (p 0).2
      rw [start, subpath_self]
      exact small i _ fun _ => hi
    | succ n ih =>
      obtain ⟨i, hi⟩ := short n
      refine homotopic ⟨.subpathTransSubpath p 0 (t n) _⟩ (trans _ _ ih (small i _ fun s => ?_))
      obtain ⟨u, hu, same⟩ := (p.range_subpath_of_le _ _ (mono n.le_succ)).subset ⟨s, rfl⟩
      exact same ▸ (eq i).superset ⟨hi hu, (p u).2⟩
  have uncast {x' y' : X} (hx : x' = x) (hy : y' = y) (h : P (p.cast hx hy)) : P p := by subst hx hy; exact h
  exact uncast p.source p.target (p.subpath_zero_one ▸ last N le_rfl ▸ upTo N)

end Path

/-! ## Path connected and simply connected subspaces -/

/-- A path between two given points. -/
def IsPathConnected.path (h : IsPathConnected X) (x y : X) : Path x y := (h.joinedIn x x.2 y y.2).joined_subtype.somePath

theorem IsPathConnected.of_base (x : X) (h : ∀ y : X, Joined x y) : IsPathConnected X :=
  ⟨x, x.2, fun y hy => (joinedIn_iff_joined x.2 hy).2 (h ⟨y, hy⟩)⟩

theorem IsSimplyConnected.homotopic (h : IsSimplyConnected X) (p q : Path x y) : p.Homotopic q :=
  have := h.simplyConnectedSpace
  SimplyConnectedSpace.paths_homotopic p q

theorem IsSimplyConnected.of_homotopic (connected : IsPathConnected X) (h : ∀ {x y : X} (p q : Path x y), p.Homotopic q) :
    IsSimplyConnected X :=
  simply_connected_iff_paths_homotopic'.2 ⟨isPathConnected_iff_pathConnectedSpace.1 connected, h⟩

theorem IsSimplyConnected.of_contraction {c : E} (hc : c ∈ X) (h : MapsHomotopic (fun _ => c) id X X) :
    IsSimplyConnected X :=
  let ⟨_, _, h⟩ := h
  have := (contractible_iff_id_nullhomotopic X).2 ⟨⟨c, hc⟩, h.symm⟩
  SimplyConnectedSpace.ofContractible X

section Convex

variable [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]

theorem StarConvex.isSimplyConnected {c : E} (h : StarConvex ℝ c X) (ne : X.Nonempty) : IsSimplyConnected X :=
  have := h.contractibleSpace ne
  SimplyConnectedSpace.ofContractible X

theorem Convex.isSimplyConnected (h : Convex ℝ X) (ne : X.Nonempty) : IsSimplyConnected X :=
  (h.starConvex ne.some_mem).isSimplyConnected ne

/-- The straight path between two points of a convex set. -/
def Convex.path (h : Convex ℝ X) (x y : X) : Path x y := (Path.segment x.1 y.1).within fun t => h.lineMap_mem x.2 y.2 t.2

@[simp] theorem Convex.coe_path_apply (h : Convex ℝ X) (x y : X) (t : I) : (h.path x y t : E) = x + (t : ℝ) • (y - x : E) :=
  (AffineMap.lineMap_apply_module' ..).trans (add_comm ..)

end Convex
