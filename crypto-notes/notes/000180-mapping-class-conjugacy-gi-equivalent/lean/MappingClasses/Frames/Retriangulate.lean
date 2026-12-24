import MappingClasses.Frames.Complete
import MappingClasses.Tracing.Classes
import MappingClasses.Arcs.Frames
import MappingClasses.Arcs.Coordinates
import MappingClasses.Cover.Lifts

/-!
# Changing to a triangulation that contains a given arc system

This is one of the operations on coordinates in Section 6.4 (`canFind_frame`). Another triangulation of the same
surface, or a *frame*, is given by an abstract triangulation `T'` and a class between `T` and `T'`.

Combing gives a list of the edges of the new triangulation. To see how they are glued, we find the third corner of the
triangle on the left of each. The coordinates of the edges are then the coordinates of the class from `T'` to `T`.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Triangulation

variable {T T' : Triangulation} {n : ℕ} {φ : Perm Cusp} {A B : List Chord} {x y z : Cusp}

/-! ## Numbering the edges -/

/-- The same triangulation, with its edges numbered in another way. -/
def reorder (T : Triangulation) (σ : Fin n ≃ Fin T.size) : Triangulation where
  size := n
  rev := σ.symm.permCongr T.rev
  next := σ.symm.permCongr T.next
  size_pos := (σ.symm ⟨0, T.size_pos⟩).pos
  rev_rev := by simp [T.rev_rev]
  rev_ne := by simp [Equiv.symm_apply_eq, T.rev_ne]
  next_next_next := by simp [T.next_next_next]
  next_ne := by simp [Equiv.symm_apply_eq, T.next_ne]
  connected e e' := by
    rw [← σ.symm_apply_apply e, ← σ.symm_apply_apply e']
    exact Relation.ReflTransGen.lift σ.symm (fun _ _ step => by simpa [Function.onFun] using step) _ _ (T.connected ..)

/-- Renumbering the edges does not change the surface. -/
theorem exists_isLift_reorder (T : Triangulation) (σ : Fin n ≃ Fin T.size) :
    ∃ g, IsLift (T.reorder σ) T g ∧ ∀ x y (e : Fin n), (T.reorder σ).Over x y e ↔ T.Over (g x) (g y) (σ e) := by
  obtain ⟨a, b, base⟩ := T.exists_over (σ ⟨0, (T.reorder σ).size_pos⟩)
  obtain ⟨g, hg, rfl, rfl⟩ := farey_base.exists_modular base.farey
  have image {x y : Cusp} {e : Fin (T.reorder σ).size} (h : (T.reorder σ).Over x y e) : T.Over (g x) (g y) (σ e) := by
    induction h with
    | base => exact base
    | rev _ ih => exact (σ.apply_symm_apply _).symm ▸ ih.rev
    | next _ triangle ih => exact (σ.apply_symm_apply _).symm ▸ ih.next (triangle.map hg)
  have under {x y : Cusp} (h : Farey x y) : T.under (g x) (g y) = σ ((T.reorder σ).under x y) :=
    (image (over_under _ h)).under_eq
  refine ⟨g, ⟨fun h => modular.preservesOrder hg h, fun γ => ?_⟩, fun x y e => ⟨image, fun h => ?_⟩⟩
  · rw [mem_deck_iff base.farey, mem_deck_iff farey_base, modular.mul_mem_cancel_right (inv_mem hg),
      modular.mul_mem_cancel_left hg]
    refine and_congr_right fun hγ => ?_
    simp only [Perm.mul_apply, Perm.coe_inv, symm_apply_apply, under farey_base, under (farey_base.map hγ)]
    exact σ.injective.eq_iff
  · have edge := (modular.farey_iff hg).1 h.farey
    exact over_iff.2 ⟨edge, σ.injective ((under edge).symm.trans h.under_eq)⟩

/-- `B` lists the images under `φ` of the oriented edges of `T'`, in order. -/
structure ListsEdges (T : Triangulation) (B : List Chord) (T' : Triangulation) (φ : Perm Cusp) : Prop where
  isLift : IsLift T' T φ
  length_eq : B.length = T'.size
  sameArc_iff : ∀ x y (e : Fin T'.size) (h : e.val < B.length), T.SameArc B[e.val] (φ x, φ y) ↔ T'.Over x y e

open Classical in
/-- One lift of each arc in a list, in each direction. -/
def oriented (T : Triangulation) (A : List Chord) : List Chord :=
  ((A ++ A.map fun a => (a.2, a.1)).map T.tidyArc).dedup

/-- The arcs of a maximal system are the edges of a triangulation, in whatever order they are listed. -/
theorem IsArcSystem.exists_listsEdges (h : T.IsArcSystem {a | a ∈ A})
    (maximal : ∀ x y, x ≠ y → Misses (T.arcs {a | a ∈ A}) x y → (x, y) ∈ T.arcs {a | a ∈ A}) :
    ∃ T' φ, T.ListsEdges (T.oriented A) T' φ := by
  obtain ⟨T', φ, hφ, sub⟩ := h.exists_frame
  have edges {c : Chord} : c ∈ T.arcs {a | a ∈ A} ↔ Farey (φ⁻¹ c.1) (φ⁻¹ c.2) :=
    have sub := hφ.isLiftedSystem.arcs_subset sub
    ⟨@sub c, fun hc => maximal c.1 c.2 (hφ.isLiftedSystem.ne hc) fun hw => hφ.isLiftedSystem.not_linked hc (sub hw)⟩
  have tidy {c : Chord} (hc : c ∈ T.arcs {a | a ∈ A}) := (h.lifted.isArcSystem.isArc hc).sameArc_tidyArc
  have mem {b : Chord} : b ∈ T.oriented A ↔ b ∈ T.arcs {a | a ∈ A} ∧ T.tidyArc b = b := by
    simp only [oriented, List.mem_dedup, List.mem_map, List.mem_append]
    constructor
    · rintro ⟨c, hc, rfl⟩
      replace hc : c ∈ T.arcs {a | a ∈ A} :=
        hc.elim (subset_arcs ·) fun ⟨a, ha, eq⟩ => eq ▸ swap_mem_arcs (a := a) (subset_arcs ha)
      exact ⟨(tidy hc).mem_arcs hc, (tidy hc).tidyArc_eq.symm⟩
    · rintro ⟨⟨a, ha, same | same⟩, eq⟩
      exacts [⟨a, .inl ha, same.tidyArc_eq.trans eq⟩, ⟨a.swap, .inr ⟨a, ha, rfl⟩, same.tidyArc_eq.trans eq⟩]
  have distinct : (T.oriented A).Nodup := List.nodup_dedup _
  generalize T.oriented A = B at mem distinct
  have listed (i : Fin B.length) := mem.1 (List.getElem_mem i.2)
  -- The list has one lift of each oriented edge of `T'`, so we renumber `T'` to agree with it.
  let σ (i : Fin B.length) := T'.under (φ⁻¹ B[i.val].1) (φ⁻¹ B[i.val].2)
  have lies (x y : Cusp) (i : Fin B.length) : T.SameArc B[i.val] (φ x, φ y) ↔ T'.Over x y (σ i) := by
    have lies := T'.over_under (edges.1 (listed i).1)
    rw [← sameArc_smul_iff hφ.inv, ← smul_chord φ (x, y), inv_smul_smul]
    exact ⟨fun ⟨γ, hγ, (hx : _ = x), (hy : _ = y)⟩ => hx ▸ hy ▸ lies.map hγ, lies.exists_deck⟩
  have bijective : Function.Bijective σ := by
    refine ⟨fun i j eq => ?_, fun e => ?_⟩
    · obtain ⟨x, y, hi⟩ := T'.exists_over (σ i)
      have same := (((lies x y i).2 hi).trans ((lies x y j).2 (eq ▸ hi)).symm).tidyArc_eq
      rw [(listed i).2, (listed j).2] at same
      exact Fin.ext ((List.getElem_inj distinct).1 same)
    · obtain ⟨x, y, he⟩ := T'.exists_over e
      have hc : (φ x, φ y) ∈ T.arcs {a | a ∈ A} := edges.2 (by simpa using he.farey)
      obtain ⟨i, lt, eq⟩ := List.getElem_of_mem (mem.2 ⟨(tidy hc).mem_arcs hc, (tidy hc).tidyArc_eq.symm⟩)
      exact ⟨⟨i, lt⟩, ((lies x y ⟨i, lt⟩).1 (eq ▸ (tidy hc).symm)).unique he⟩
  obtain ⟨g, hg, iff⟩ := T'.exists_isLift_reorder (.ofBijective σ bijective)
  exact ⟨_, φ * g, hφ.mul hg, rfl, fun x y e _ => (lies (g x) (g y) e).trans (iff x y e).symm⟩

/-! ## How the edges are glued -/

open Classical in
/-- The place of an arc in a list. -/
def arcIndex (T : Triangulation) (B : List Chord) (c : Chord) : ℕ := B.findIdx fun b => T.SameArc b c

/-- The far end of the first lift of `b` that one meets on turning the chord `c` to the left about its initial cusp. -/
def nextLift (T : Triangulation) (c b : Chord) : Cusp :=
  let r := (T.carryCusp b.1 c.1).1 b.2
  (T.loop c.1 ^ ((canFind_wholeTurns.run (T, c.1, r, c.2)).val + 1)) r

open Classical in
/-- The third corner of the triangle on the left of `c`, in the triangulation with the edges `B`. -/
def thirdCorner (T : Triangulation) (B : List Chord) (c : Chord) : Cusp :=
  ((B.map (T.nextLift c)).find? fun r =>
    Ccw c.1 c.2 r ∧ (∃ b ∈ B, T.SameArc b (c.2, r)) ∧ ∃ b ∈ B, T.SameArc b (r, c.1)).getD ⊤

@[polytime] theorem polyTime_thirdCorner :
    PolyTime fun p : Triangulation × List Chord × Chord => p.1.thirdCorner p.2.1 p.2.2 := by polytime

/-- A lift of `b` that is less than a full turn away is the first one. -/
theorem nextLift_eq {b : Chord} (same : T.SameArc b (x, z)) (ccw : Ccw x y z) (near : ¬ Ccw x y ((T.loop x)⁻¹ z)) :
    T.nextLift (x, y) b = z := by
  obtain ⟨γ, hγ, hx, hz⟩ := same
  have hδ := T.carryCusp_mem b.1 x
  have start := carryCusp_apply (T.puncture_eq_iff.2 ⟨γ, hγ, hx⟩)
  simp only [nextLift]
  dsimp only at hx hz start
  generalize (T.carryCusp b.1 x).1 = δ at *
  obtain ⟨j, eq⟩ := exists_eq_zpow_loop (p := x) (mul_mem hδ (inv_mem hγ))
    (by rw [Perm.mul_apply, Perm.inv_eq_iff_eq.2 hx.symm, start])
  have finish : δ b.2 = (T.loop x ^ j) z := by simp [← eq, ← hz]
  have ne : δ b.2 ≠ x := fun h => ccw.ne₁₃ ((T.loop x ^ j).injective (by rw [← finish, h, zpow_loop_apply_self]))
  obtain ⟨before, after⟩ := canFind_wholeTurns.spec (T, x, δ b.2, y) ⟨ne, ccw.ne₁₂.symm⟩
  generalize (canFind_wholeTurns.run (T, x, δ b.2, y)).val = k at *
  simp only [finish, ← Perm.mul_apply, ← zpow_add] at before after ⊢
  have lower : 0 > k + j := (T.ccw_zpow_loop_iff ccw.ne₁₃.symm).1 <| by
    rw [zpow_zero, Perm.one_apply]
    by_picture [ccw, before, ((T.ccw_zpow_loop_iff ccw.ne₁₃.symm).2 (lt_add_one (k + j))).ne₁₂]
  have upper : -1 < k + 1 + j := (T.ccw_zpow_loop_iff ccw.ne₁₃.symm).1 <| by
    rw [← zpow_neg_one] at near
    by_picture [after, near, ((T.ccw_zpow_loop_iff ccw.ne₁₃.symm).2 (lt_add_one (-1 : ℤ))).ne₁₂]
  rw [show k + 1 + j = 0 by omega, zpow_zero, Perm.one_apply]

namespace ListsEdges

variable (h : T.ListsEdges B T' φ) {e : Fin T'.size}
include h

theorem lt_length (e : Fin T'.size) : e.val < B.length := e.2.trans_eq h.length_eq.symm

theorem arcIndex_eq (lies : T'.Over x y e) : T.arcIndex B (φ x, φ y) = e := by
  rw [arcIndex, List.findIdx_eq (h.lt_length e)]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨(h.sameArc_iff ..).2 lies, fun j lt same =>
    lt.ne (congrArg Fin.val (((h.sameArc_iff x y ⟨j, lt.trans e.2⟩ _).1 same).unique lies))⟩

theorem exists_sameArc_iff : (∃ b ∈ B, T.SameArc b (φ x, φ y)) ↔ Farey x y := by
  refine ⟨fun ⟨b, mem, same⟩ => ?_, fun edge =>
    ⟨_, List.getElem_mem (h.lt_length _), (h.sameArc_iff ..).2 (T'.over_under edge)⟩⟩
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
  exact ((h.sameArc_iff x y ⟨i, h.length_eq ▸ lt⟩ lt).1 same).farey

/-- The third corner is among the candidates, because the angle of a triangle is at most a full turn. -/
theorem thirdCorner_eq (triangle : FareyTriangle x y z) : T.thirdCorner B (φ x, φ y) = φ z := by
  have system := h.isLift.isLiftedSystem
  have edge {x y : Cusp} (h : Farey x y) : (φ x, φ y) ∈ frameEdges φ := by simpa [frameEdges] using h
  have side := triangle.rotate.rotate.farey.symm
  obtain ⟨b, mem, same⟩ := h.exists_sameArc_iff.2 side
  have candidate : T.nextLift (φ x, φ y) b = φ z := by
    have turned := system.apply_mem (zpow_mem (T.loop_mem (φ x)) (-1)) (edge side)
    have before := (T.ccw_zpow_loop_iff (h.isLift.ccw triangle.ccw).ne₁₃.symm).2 (by omega : (-1 : ℤ) < 0)
    rw [zpow_loop_apply_self] at turned
    simp only [zpow_neg_one, zpow_zero, Perm.one_apply] at turned before
    exact nextLift_eq same (h.isLift.ccw triangle.ccw)
      (by by_picture [before, system.not_linked turned (edge triangle.rotate.farey)])
  have test (r : Cusp) : (Ccw (φ x) (φ y) r ∧ (∃ b ∈ B, T.SameArc b (φ y, r)) ∧ ∃ b ∈ B, T.SameArc b (r, φ x)) ↔
      r = φ z := by
    obtain ⟨r, rfl⟩ := φ.surjective r
    rw [h.exists_sameArc_iff, h.exists_sameArc_iff, h.isLift.ccw_iff, φ.injective.eq_iff]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => FareyTriangle.unique ⟨triangle.farey, h₂, h₃, h₁⟩ triangle,
      fun eq => eq ▸ ⟨triangle.ccw, triangle.rotate.farey, side.symm⟩⟩
  rw [thirdCorner]
  cases found : List.find? _ _ with
  | none =>
    exact absurd (by simpa only [decide_eq_true_eq] using (test _).2 candidate)
      (List.find?_eq_none.1 found _ (List.mem_map_of_mem mem))
  | some r => exact (test r).1 (by simpa only [decide_eq_true_eq] using List.find?_some found)

theorem exists_over (e : Fin T'.size) : ∃ x y, T'.Over x y e ∧ B.getD e (⊤, ⊤) = (φ x, φ y) :=
  ⟨φ⁻¹ (B[e.val]'(h.lt_length e)).1, φ⁻¹ (B[e.val]'(h.lt_length e)).2,
    (h.sameArc_iff _ _ e (h.lt_length e)).1 (by simpa using SameArc.refl _), by simp [h.lt_length e]⟩

theorem rev_eq (e : Fin T'.size) : (T'.rev e).val = T.arcIndex B ((B.getD e (⊤, ⊤)).2, (B.getD e (⊤, ⊤)).1) := by
  obtain ⟨x, y, lies, eq⟩ := h.exists_over e
  rw [eq, h.arcIndex_eq lies.rev]

theorem next_eq (e : Fin T'.size) :
    (T'.next e).val = T.arcIndex B ((B.getD e (⊤, ⊤)).2, T.thirdCorner B (B.getD e (⊤, ⊤))) := by
  obtain ⟨x, y, lies, eq⟩ := h.exists_over e
  rw [eq, h.thirdCorner_eq lies.farey.triangle, h.arcIndex_eq (lies.next lies.farey.triangle)]

theorem classCode_eq : classCode T' T φ = B.map fun b => T.arcCode b.1 b.2 := by
  refine List.ext_getElem (by simp [classCode, h.length_eq]) fun i lt _ => ?_
  simp only [classCode, List.length_ofFn, List.getElem_ofFn, List.getElem_map] at lt ⊢
  exact ((h.sameArc_iff _ _ ⟨i, lt⟩ _).2 (T'.over_liftEdge _)).arcCode_eq.symm

end ListsEdges

end Triangulation

/-- A triangulation can be found from the list of its edges. -/
theorem canFind_listsEdges : CanFind (fun p : Triangulation × List Chord => ∃ T' φ, p.1.ListsEdges p.2 T' φ)
    fun p T' => ∃ φ, p.1.ListsEdges p.2 T' φ := by
  choose T' φ h using fun p : {p : Triangulation × List Chord // ∃ T' φ, p.1.ListsEdges p.2 T' φ} => p.2
  refine .of_ptime (f := T') ?_ fun p => ⟨_, h p⟩
  have size : PTime (sub enc _) fun p => (T' p).size := .congr (by polytime) fun p => (h p).length_eq.symm
  have rev : PTime (ext (sub enc _) fun p => Fin (T' p).size) fun q => ((T' q.1).rev q.2).val :=
    .congr (by polytime) fun q => (h q.1).rev_eq q.2
  have next : PTime (ext (sub enc _) fun p => Fin (T' p).size) fun q => ((T' q.1).next q.2).val :=
    .congr (by polytime) fun q => (h q.1).next_eq q.2
  exact PTree.node size <| .node (PTime.lam (f := fun p e => (T' p).rev e) (.fin size) rev)
    (PTime.lam (f := fun p e => (T' p).next e) (.fin size) next)

/-- **Changing the triangulation.** Given an arc system, one can find a class to another triangulation that takes its
arcs to edges. -/
theorem canFind_frame : CanFind (fun ((T, A) : Triangulation × List Chord) => T.IsArcSystem {a | a ∈ A})
    fun (T, A) ((T', φ) : Triangulation × Lift) => IsLift T T' φ.1 ∧ ∀ a ∈ A, Farey (φ.1 a.1) (φ.1 a.2) := by
  refine ⟨fun p =>
    let B := p.1.oriented (Combing.comb p.1 p.2)
    let T' := canFind_listsEdges.run (p.1, B)
    (T', (traceClass T' p.1 (B.map fun b => p.1.arcCode b.1 b.2))⁻¹), by polytime, fun (T, A) system => ?_⟩
  obtain ⟨φ, h⟩ := canFind_listsEdges.spec (T, T.oriented (Combing.comb T A))
    ((Combing.isArcSystem_comb system).exists_listsEdges fun _ _ => Combing.mem_arcs_comb_of_misses system)
  obtain ⟨δ, hδ, eq⟩ := h.isLift.traceClass_eq
  dsimp only at h hδ eq ⊢
  rw [← h.classCode_eq, Subgroup.coe_inv, eq]
  refine ⟨(h.isLift.deck_mul hδ).inv, fun a ha => h.exists_sameArc_iff.1 ⟨T.tidyArc a, ?_, ?_⟩⟩
  · exact List.mem_dedup.2 (List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ ha)))
  · simpa [smul_chord] using (system.isArc ha).sameArc_tidyArc.symm.trans (T.sameArc_smul (inv_mem hδ) a)

end MappingClasses
