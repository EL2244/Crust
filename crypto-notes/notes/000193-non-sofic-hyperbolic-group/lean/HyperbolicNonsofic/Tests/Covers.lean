import HyperbolicNonsofic.Statements
import HyperbolicNonsofic.Topology.Covers

/-!
# A test of the definition of a cover

Theorem 1.2 speaks of all finite covers, so the danger is a definition that admits too few. Here any covering space with
finitely many sheets is triangulated, by lifting the simplices of the base. The main theorems use none of this.
-/

noncomputable section

namespace HyperbolicNonsofic

open AbstractSimplicialComplex Finset

variable {V M : Type} [DecidableEq V] {X : AbstractSimplicialComplex V} (f : M → X.realization)

/-- A point of the covering space that lies over a vertex. -/
@[ext] structure LiftedVertex where
  base : V
  point : M
  lies_over : (f point).1 = Pi.single base 1

variable [TopologicalSpace M]

/-- `σ` is a continuous section over the face `s`. -/
structure IsSection (s : Finset V) (σ : (V → ℝ) → M) : Prop where
  face : s ∈ X.faces
  continuousOn : ContinuousOn σ (simplex s)
  lies_over : ∀ x ∈ simplex s, (f (σ x)).1 = x

/-- The vertices `t` are the corners of the section `σ`. -/
structure Spans (t : Finset (LiftedVertex f)) (σ : (V → ℝ) → M) : Prop extends IsSection f (t.image (·.base)) σ where
  corner : ∀ w ∈ t, σ (Pi.single w.base 1) = w.point

variable {f} {s s' : Finset V} {σ σ' : (V → ℝ) → M} (cover : IsCoveringMap f)

include cover in
/-- A simplex is simply connected, so it has a section through each point over it. -/
theorem exists_isSection (hs : s ∈ X.faces) {m : M} (hm : (f m).1 ∈ simplex s) :
    ∃ σ, IsSection f s σ ∧ σ (f m) = m := by
  classical
  have := (convex_simplex s).contractibleSpace ⟨_, hm⟩
  have := (convex_simplex s).locallyPathConnectedSpace
  obtain ⟨σ, ⟨start, lifts⟩, -⟩ :=
    cover.existsUnique_continuousMap_lifts (.inclusion (simplex_subset hs)) ⟨_, hm⟩ m rfl
  refine ⟨fun x => if h : x ∈ simplex s then σ ⟨x, h⟩ else m, ⟨hs, ?_, fun x hx => ?_⟩, (dite_eq_left hm).trans start⟩
  · exact continuousOn_iff_continuous_domRestrict.2 (σ.continuous.congr fun x => by simp)
  · rw [dite_eq_left hx]
    exact congr(($lifts ⟨x, hx⟩).1)

include cover in
/-- Sections that agree at a point agree wherever both are defined. -/
theorem IsSection.eqOn (h : IsSection f s σ) (h' : IsSection f s' σ') {x} (hx : x ∈ simplex s ∩ simplex s')
    (e : σ x = σ' x) : Set.EqOn σ σ' (simplex s ∩ simplex s') :=
  cover.eqOn_of_comp_eqOn ((convex_simplex s).inter (convex_simplex s')).isPreconnected
    (h.continuousOn.mono Set.inter_subset_left) (h'.continuousOn.mono Set.inter_subset_right)
    (fun y hy => Subtype.ext ((h.lies_over y hy.1).trans (h'.lies_over y hy.2).symm)) hx e

include cover in
theorem Spans.eqOn {t t' w} (h : Spans f t σ) (h' : Spans f t' σ') (hw : w ∈ t) (hw' : w ∈ t') :
    Set.EqOn σ σ' (simplex (t.image (·.base)) ∩ simplex (t'.image (·.base))) :=
  h.toIsSection.eqOn cover h'.toIsSection
    ⟨single_mem_simplex (mem_image_of_mem _ hw), single_mem_simplex (mem_image_of_mem _ hw')⟩
    ((h.corner w hw).trans (h'.corner w hw').symm)

include cover in
/-- Each face lifts through each point over it. -/
theorem exists_spans (hs : s ∈ X.faces) {m : M} (hm : (f m).1 ∈ simplex s) :
    ∃ t σ, Spans f t σ ∧ t.image (·.base) = s ∧ σ (f m) = m := by
  classical
  obtain ⟨σ, h, through⟩ := exists_isSection cover hs hm
  let t : Finset (LiftedVertex f) := s.attach.image fun v : s => ⟨v, _, h.lies_over _ (single_mem_simplex v.2)⟩
  have base : t.image (·.base) = s := by simp [t, image_image, Function.comp_def]
  exact ⟨t, σ, ⟨base ▸ h, forall_mem_image.2 fun _ _ => rfl⟩, base, through⟩

include cover in
theorem exists_spans_mem (hs : s ∈ X.faces) {w : LiftedVertex f} (hw : w.base ∈ s) :
    ∃ t σ, Spans f t σ ∧ t.image (·.base) = s ∧ w ∈ t := by
  obtain ⟨t, σ, h, rfl, through⟩ := exists_spans cover hs (m := w.point) (w.lies_over ▸ single_mem_simplex hw)
  obtain ⟨w', hw', e⟩ := mem_image.1 hw
  exact ⟨t, σ, h, rfl, LiftedVertex.ext e (by rw [← h.corner w' hw', e, ← w.lies_over, through]) ▸ hw'⟩

theorem Spans.mono {t t'} (h : Spans f t σ) (sub : t' ⊆ t) (nonempty : t'.Nonempty) : Spans f t' σ :=
  have le := image_subset_image (f := LiftedVertex.base) sub
  ⟨⟨X.isRelLowerSet_faces.mem_of_le h.face le (nonempty.image _), h.continuousOn.mono (simplex_mono le),
    fun x hx => h.lies_over x (simplex_mono le hx)⟩, fun w hw => h.corner w (sub hw)⟩

/-- The faces of the cover are the lifts of the faces of the base. -/
def liftedComplex : AbstractSimplicialComplex (LiftedVertex f) where
  faces := {t | ∃ σ, Spans f t σ}
  isRelLowerSet_faces := fun _ ⟨σ, h⟩ => ⟨(X.isRelLowerSet_faces h.face).1.of_image, fun _ sub ne => ⟨σ, h.mono sub ne⟩⟩
  singleton_mem w :=
    let ⟨_, σ, h, _, mem⟩ := exists_spans_mem cover (X.singleton_mem w.base) (mem_singleton_self _)
    ⟨σ, h.mono (singleton_subset_iff.2 mem) (singleton_nonempty w)⟩

theorem isCover_liftedComplex : (liftedComplex cover).IsCover X (·.base) where
  injOn := fun _ ⟨_, h⟩ w hw w' hw' (e : w.base = w'.base) =>
    LiftedVertex.ext e (by rw [← h.corner w hw, e, h.corner w' hw'])
  bijOn a := by
    have sub {t t' σ σ'} (h : Spans f t σ) (h' : Spans f t' σ') (ha : a ∈ t) (ha' : a ∈ t')
        (e : t.image (·.base) = t'.image (·.base)) : t ⊆ t' := fun w hw => by
      have mem := mem_image_of_mem LiftedVertex.base hw
      obtain ⟨w', hw', same⟩ := mem_image.1 (e ▸ mem)
      refine LiftedVertex.ext same ?_ ▸ hw'
      rw [← h.corner w hw, ← h'.corner w' hw', same,
        h.eqOn cover h' ha ha' ⟨single_mem_simplex mem, single_mem_simplex (e ▸ mem)⟩]
    refine ⟨fun t ⟨⟨_, h⟩, ha⟩ => ⟨h.face, mem_image_of_mem _ ha⟩,
      fun t ⟨⟨_, h⟩, ha⟩ t' ⟨⟨_, h'⟩, ha'⟩ e => (sub h h' ha ha' e).antisymm (sub h' h ha' ha e.symm), fun s hs => ?_⟩
    obtain ⟨t, σ, h, base, mem⟩ := exists_spans_mem cover hs.1 hs.2
    exact ⟨t, ⟨⟨σ, h⟩, mem⟩, base⟩

/-! ## The space of this complex is the covering space -/

section

variable [DecidableEq (LiftedVertex f)] {t : Finset (LiftedVertex f)}

/-- The faces that contain a point have a vertex in common, so their sections send it to the same place. -/
theorem exists_common_value (y : (liftedComplex cover).realization) :
    ∃ m, ∀ {t σ}, Spans f t σ → y.1 ∈ simplex t → m = σ ((isCover_liftedComplex cover).map y) := by
  obtain ⟨t, ⟨σ, h⟩, hy⟩ := mem_realization.1 y.2
  obtain ⟨w, hw⟩ := exists_weight_ne_zero y
  have simplicial := isCover_liftedComplex cover
  exact ⟨_, fun h' hy' => h.eqOn cover h' (mem_of_weight_ne_zero hy hw) (mem_of_weight_ne_zero hy' hw)
    ⟨simplicial.push_mem_simplex ⟨_, h⟩ hy, simplicial.push_mem_simplex ⟨_, h'⟩ hy'⟩⟩

/-- The map to the covering space that is glued from the sections. -/
def glue (y : (liftedComplex cover).realization) : M := (exists_common_value cover y).choose

theorem Spans.glue_eq (h : Spans f t σ) {y} (hy : y.1 ∈ simplex t) :
    glue cover y = σ ((isCover_liftedComplex cover).map y) := (exists_common_value cover y).choose_spec h hy

theorem glue_lies_over (y) : f (glue cover y) = (isCover_liftedComplex cover).map y := by
  obtain ⟨t, ⟨σ, h⟩, hy⟩ := mem_realization.1 y.2
  rw [h.glue_eq cover hy]
  exact Subtype.ext (h.lies_over _ ((isCover_liftedComplex cover).push_mem_simplex ⟨σ, h⟩ hy))

/-- It is continuous on each of finitely many closed simplices. -/
theorem continuous_glue [Finite (LiftedVertex f)] : Continuous (glue cover) := by
  let Y := liftedComplex cover
  have simplicial := isCover_liftedComplex cover
  refine (locallyFinite_of_finite fun t : Y.faces => {y : Y.realization | y.1 ∈ simplex t.1}).continuous
    (Set.iUnion_eq_univ_iff.2 fun y => let ⟨t, face, hy⟩ := mem_realization.1 y.2; ⟨⟨t, face⟩, hy⟩)
    (fun t => (isCompact_simplex t.1).isClosed.preimage continuous_subtype_val) fun ⟨t, σ, h⟩ => ?_
  exact (h.continuousOn.comp simplicial.continuous_map.subtype_val.continuousOn
    fun _ => simplicial.push_mem_simplex ⟨σ, h⟩).congr fun _ => h.glue_eq cover

/-- If two points have the same image, then their sections agree, so the points are in the open star of one vertex. -/
theorem glue_injective : (glue cover).Injective := fun y y' eq => by
  have simplicial := isCover_liftedComplex cover
  have same : simplicial.map y = simplicial.map y' := by rw [← glue_lies_over cover, eq, glue_lies_over cover]
  obtain ⟨t, ⟨σ, h⟩, hy⟩ := mem_realization.1 y.2
  obtain ⟨t', ⟨σ', h'⟩, hy'⟩ := mem_realization.1 y'.2
  have agree := h.toIsSection.eqOn cover h'.toIsSection (x := simplicial.map y)
    ⟨simplicial.push_mem_simplex ⟨σ, h⟩ hy, by rw [same]; exact simplicial.push_mem_simplex ⟨σ', h'⟩ hy'⟩
    (by rw [← h.glue_eq cover hy, eq, same, h'.glue_eq cover hy'])
  obtain ⟨v, hv⟩ := exists_weight_ne_zero (simplicial.map y)
  obtain ⟨a, rfl, ha⟩ := exists_of_push_ne_zero hv
  rw [same] at hv
  obtain ⟨a', base, ha'⟩ := exists_of_push_ne_zero hv
  have corner := mem_of_weight_ne_zero hy ha
  have corner' := mem_of_weight_ne_zero hy' ha'
  obtain rfl : a' = a := LiftedVertex.ext base <| by
    rw [← h.corner a corner, ← h'.corner a' corner', base,
      agree ⟨single_mem_simplex (mem_image_of_mem _ corner), single_mem_simplex (mem_image.2 ⟨a', corner', base⟩)⟩]
  exact simplicial.eq_of_map_eq ha ha' same

theorem glue_surjective : (glue cover).Surjective := fun m => by
  obtain ⟨s, hs, hm⟩ := mem_realization.1 (f m).2
  obtain ⟨t, σ, h, rfl, through⟩ := exists_spans cover hs hm
  obtain ⟨y, hy, eq⟩ := (isCover_liftedComplex cover).exists_mem_simplex ⟨σ, h⟩ hm
  exact ⟨y, by rw [h.glue_eq cover hy, eq, through]⟩

/-- As a continuous bijection from a compact space to a Hausdorff one, the glued map is a homeomorphism. -/
theorem exists_homeomorph [Finite (LiftedVertex f)] :
    ∃ e : (liftedComplex cover).realization ≃ₜ M, ∀ y, f (e y) = (isCover_liftedComplex cover).map y := by
  have : CompactSpace (liftedComplex cover).realization :=
    isCompact_iff_compactSpace.1 ((Set.toFinite _).isCompact_biUnion fun t _ => isCompact_simplex t)
  have : T2Space M := ⟨fun a b ne => (eq_or_ne (f a) (f b)).elim (cover.isSeparatedMap a b · ne)
    (separated_by_continuous cover.continuous)⟩
  exact ⟨(continuous_glue cover).homeoOfEquivCompactToT2
    (f := .ofBijective _ ⟨glue_injective cover, glue_surjective cover⟩), glue_lies_over cover⟩

end

theorem finite_covers_are_simplicial : FiniteCoversAreSimplicial := fun V M _ _ _ X f cover finite => by
  have (v : V) := (finite (X.vertexPoint v)).to_subtype
  have : Finite (LiftedVertex f) := .of_surjective
    (fun x : Σ v, f ⁻¹' {X.vertexPoint v} => ⟨x.1, x.2, congrArg Subtype.val x.2.2⟩)
    fun w => ⟨⟨w.base, w.point, Subtype.ext w.lies_over⟩, rfl⟩
  have := Fintype.ofFinite (LiftedVertex f)
  have := Classical.decEq (LiftedVertex f)
  obtain ⟨e, he⟩ := exists_homeomorph cover
  exact ⟨_, inferInstance, inferInstance, _, _, e, isCover_liftedComplex cover, fun y v => by
    rw [he, sum_filter]; exact finsum_eq_sum_of_fintype _⟩

end HyperbolicNonsofic
