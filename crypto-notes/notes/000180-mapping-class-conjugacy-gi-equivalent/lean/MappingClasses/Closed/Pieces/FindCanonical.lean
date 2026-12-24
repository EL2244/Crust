import MappingClasses.Closed.Pieces.Periods
import MappingClasses.Closed.Words.Homotopy
import MappingClasses.Cutting.Canonical
import MappingClasses.Frames.Curves

/-!
# From one curve with a finite orbit to the canonical reduction system

This is the algorithm in the last paragraph of the proof of Theorem 4.1(a). Put the puncture on the curve, and ask the
algorithm for punctured surfaces for the canonical system of a lift of a power that fixes the resulting arc. This yields
all the other canonical curves. If there are none, then the given curve is canonical. In either case we now know one
canonical curve, and repeat the step with it.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

variable {T : Triangulation} {f φ : Lift} {a : Chord}

/-- On the closed surface of `T`, the class `f` has infinite order and the curve `γ` has a finite orbit. -/
structure Triangulation.ClosedReduces (T : Triangulation) (f γ : Perm Cusp) : Prop where
  isClosed : T.IsClosed
  isLift : IsLift T T f
  infinite : ¬ T.ClosedPeriodic f
  isCurve : T.IsCurve γ
  finite : T.ClosedFiniteOrbit f (T.axis γ)

open scoped Classical

/-- Lifts of small powers of `f` that fix the arc `a`. For each power we try to push the image of `a` back to `a`. -/
private def fixingLifts (T : Triangulation) (f : Lift) (a : Chord) : List Lift :=
  ((List.range (T.size * (T.size * T.size))).map fun n =>
    (canFind_pushBetween.run (T, ((T.power f (n + 1)).1 a.1, (T.power f (n + 1)).1 a.2), a)).1 *
      T.power f (n + 1)).filter
    fun φ => T.SameArc (φ.1 a.1, φ.1 a.2) a

private theorem of_mem_fixingLifts [T.IsClosed] (hf : IsLift T T f.1) (ha : T.IsArc a) (h : φ ∈ fixingLifts T f a) :
    T.IsClosedPower φ.1 f.1 ∧ T.act φ.1 (T.point a) = T.point a := by
  simp only [fixingLifts, List.mem_filter, List.mem_map, decide_eq_true_eq, hf.power_eq] at h
  obtain ⟨⟨n, -, rfl⟩, same⟩ := h
  have hg : IsLift T T (f ^ (n + 1)).1 := hf.pow _
  obtain ⟨push, -⟩ := canFind_pushBetween.spec (T, _, a) ⟨‹_›, ha.map hg, ha⟩
  exact ⟨⟨push.isLift.mul hg, n + 1, n.succ_pos, _, push_mem_pi push.mem,
    (act_mul push.isLift hg).trans (congrArg₂ _ push.act_eq (act_pow hf _))⟩,
    (act_point (push.isLift.mul hg) ha).trans same.point_eq⟩

private theorem fixingLifts_ne_nil_iff [T.IsClosed] (hf : IsLift T T f.1) (infinite : ¬ T.ClosedPeriodic f.1)
    (ha : T.IsArc a) : fixingLifts T f a ≠ [] ↔ T.ClosedFiniteOrbit f.1 (T.point a) := by
  refine ⟨fun ne => ?_, fun finite => ?_⟩
  · obtain ⟨power, fixed⟩ := of_mem_fixingLifts hf ha (List.head_mem ne)
    exact (power.closedFiniteOrbit_iff hf).1 ⟨1, Nat.one_pos, 1, one_mem _, by simpa using fixed⟩
  obtain ⟨_ | n, pos, le, same⟩ := finite.exists_period_le hf infinite
  · omega
  have hg : IsLift T T (f ^ (n + 1)).1 := hf.pow _
  obtain ⟨p, hp, eq⟩ := same.symm
  rw [← act_pow hf, act_point (hf.pow _) ha] at eq
  refine List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_range.2 le), ?_⟩)
  rw [decide_eq_true_eq, hf.power_eq]
  exact (canFind_pushBetween.spec (T, _, a) ⟨‹_›, ha.map hg, ha⟩).2 ⟨p, hp, eq.symm⟩

/-- One can find an arc that closes up to a given curve, and the two curves beside it. -/
private theorem canFind_arc : CanFind (fun ((T, γ) : Triangulation × Lift) => T.IsClosed ∧ T.IsCurve γ.1)
    fun (T, γ) ((a, β, β') : Chord × Lift × Lift) =>
      T.IsArc a ∧ T.axis γ.1 ∈ (T.point a).walls ∧ β.1 = T.beside a ∧ β'.1 = T.beside a.swap := by
  refine ⟨fun (T, γ) => let (x, β) := canFind_runsBeside.run (T, γ); ((x, β.1 x), β, toLift (T.loop x) * β⁻¹),
    by polytime, fun (T, γ) ⟨_, hγ⟩ => ?_⟩
  obtain ⟨eq, runs⟩ := canFind_runsBeside.spec (T, γ) hγ
  have mem := runs.isArc.sameCurve_axis_beside.mem_walls
  rw [runs.beside_eq] at mem
  refine ⟨runs.isArc, ?_, runs.beside_eq.symm, ?_⟩
  · obtain eq | eq := eq
    · exact congrArg (fun β : Lift => T.axis β.1) eq ▸ mem
    · rw [← (T.axis γ.1).rev_rev, ← hγ.axis_inv, ← Subgroup.coe_inv, ← eq]
      exact Circle.rev_mem_walls mem
  · rw [runs.isArc.beside_swap, runs.beside_eq, Subgroup.coe_mul, coe_toLift (deck_le_lifts (T.loop_mem _))]
    rfl

/-- For a class of infinite order, one can decide whether a curve has a finite orbit on the closed surface. -/
theorem canFind_closedFiniteOrbit : CanFind
    (fun ((T, f, γ) : Triangulation × Lift × Lift) => T.IsClosed ∧ IsLift T T f.1 ∧ ¬ T.ClosedPeriodic f.1 ∧
      T.IsCurve γ.1)
    fun (T, f, γ) (b : Bool) => b ↔ T.ClosedFiniteOrbit f.1 (T.axis γ.1) := by
  refine ⟨fun (T, f, γ) => !(fixingLifts T f (canFind_arc.run (T, γ)).1).isEmpty, by polytime,
    fun (T, f, γ) ⟨_, hf, infinite, hγ⟩ => ?_⟩
  obtain ⟨ha, mem, -⟩ := canFind_arc.spec (T, γ) ⟨‹_›, hγ⟩
  exact Iff.trans (by simp) ((fixingLifts_ne_nil_iff hf infinite ha).trans
    ⟨(·.of_mem_walls hf mem), (·.of_mem_walls hf (Circle.walls_eq mem ▸ Circle.self_mem_walls _))⟩)

/-- One step: the canonical curves of a lift that fixes the arc, apart from the two beside the arc. -/
private theorem canFind_others : CanFind
    (fun ((T, f, a, β, β') : Triangulation × Lift × Chord × Lift × Lift) => T.IsClosed ∧ IsLift T T f.1 ∧
      ¬ T.ClosedPeriodic f.1 ∧ T.IsArc a ∧ T.ClosedFiniteOrbit f.1 (T.point a) ∧
        β.1 = T.beside a ∧ β'.1 = T.beside a.swap)
    fun (T, f, a, _) (M : List Lift) =>
      ∃ φ, T.IsClosedPower φ f.1 ∧ T.act φ (T.point a) = T.point a ∧ T.curves M = T.crs φ \ T.pushOffs a := by
  refine ⟨fun (T, f, a, β, β') => (canFind_crs.run (T, (fixingLifts T f a).headD 1)).filter
    fun γ => !([β, β⁻¹, β', β'⁻¹].any fun α => canFind_sameCurve.run (T, α, γ)), by polytime,
    fun (T, f, a, β, β') ⟨_, hf, infinite, ha, finite, hβ, hβ'⟩ => ?_⟩
  obtain ⟨φ, l, eq⟩ := List.exists_cons_of_ne_nil ((fixingLifts_ne_nil_iff hf infinite ha).2 finite)
  obtain ⟨power, fixed⟩ := of_mem_fixingLifts hf ha (eq ▸ List.mem_cons_self)
  have test (γ : Lift) : ([β, β⁻¹, β', β'⁻¹].any fun α => canFind_sameCurve.run (T, α, γ)) ↔ γ.1 ∈ T.pushOffs a := by
    have same (α : Lift) (h : T.IsCurve α.1) : canFind_sameCurve.run (T, α, γ) ↔ T.SameCurve α.1 γ.1 :=
      canFind_sameCurve.spec (T, α, γ) h
    have curve := hβ ▸ ha.isCurve_beside
    have curve' := hβ' ▸ ha.swap.isCurve_beside
    simp [same β curve, same β⁻¹ curve.inv, same β' curve', same β'⁻¹ curve'.inv, pushOffs, saturate, hβ, hβ', or_assoc]
  refine ⟨φ, power, fixed, ?_⟩
  rw [← (canFind_crs.spec (T, φ) power.isLift).1]
  simp only [eq, List.headD_cons, curves, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, test]
  have hR := ha.isCurveSystem_pushOffs
  have key {α γ} (h : T.SameCurve α γ ∨ T.SameCurve α⁻¹ γ) : α ∈ T.pushOffs a ↔ γ ∈ T.pushOffs a := by
    obtain h | h := h
    exacts [⟨(hR.mem_of_sameCurve · h), (hR.mem_of_sameCurve · h.symm)⟩,
      hR.inv_mem_iff.symm.trans ⟨(hR.mem_of_sameCurve · h), (hR.mem_of_sameCurve · h.symm)⟩]
  exact Set.ext fun γ => ⟨fun ⟨α, hα, h⟩ => ⟨⟨α, hα.1, h⟩, mt (key h).2 hα.2⟩,
    fun ⟨⟨α, hα, h⟩, new⟩ => ⟨α, ⟨hα, mt (key h).1 new⟩, h⟩⟩

/-- The first round: one of the other canonical curves, or the given curve if there is none. -/
private theorem canFind_canonicalCurve :
    CanFind (fun ((T, f, γ) : Triangulation × Lift × Lift) => T.ClosedReduces f.1 γ.1)
    fun (T, f, _) (γ : Lift) => T.IsCurve γ.1 ∧ T.axis γ.1 ∈ T.closedCrs f.1 := by
  refine ⟨fun (T, f, γ) => (canFind_others.run (T, f, canFind_arc.run (T, γ))).headD γ, by polytime,
    fun (T, f, γ) ⟨_, hf, infinite, hγ, finite⟩ => ?_⟩
  obtain ⟨ha, mem, beside⟩ := canFind_arc.spec (T, γ) ⟨‹_›, hγ⟩
  obtain ⟨φ, power, fixed, eq⟩ := canFind_others.spec (T, f, canFind_arc.run (T, γ))
    ⟨‹_›, hf, infinite, ha, finite.of_mem_walls hf (Circle.walls_eq mem ▸ Circle.self_mem_walls _), beside⟩
  dsimp only
  generalize canFind_others.run _ = M at eq
  rw [← power.closedCrs_eq hf]
  obtain _ | ⟨δ, M⟩ := M
  · exact ⟨hγ, (isWallSystem_closedCrs power.isLift).walls_subset (ha.point_mem_closedCrs power.isLift fixed
      (mt (power.closedPeriodic hf) infinite) fun δ hδ => by_contra fun new =>
        (Set.ext_iff.1 (curves_nil.symm.trans eq) δ).2 ⟨hδ, new⟩) mem⟩
  · obtain ⟨hδ, new⟩ := eq ▸ mem_curves (T := T) (List.mem_cons_self (a := δ) (l := M))
    exact (ha.mem_curvesOver_of_mem_crs power.isLift fixed hδ new).imp_right And.right

/-- Given a curve with a finite orbit, one can put the puncture on a canonical curve `a`, and find the two curves beside
it and the other canonical curves. -/
theorem canFind_canonicalArc : CanFind (fun ((T, f, γ) : Triangulation × Lift × Lift) => T.ClosedReduces f.1 γ.1)
    fun (T, f, _) ((M, a, β, β') : List Lift × Chord × Lift × Lift) => T.IsArc a ∧ T.point a ∈ T.closedCrs f.1 ∧
      T.curves M = T.curvesOver (T.closedCrs f.1) a \ T.pushOffs a ∧ β.1 = T.beside a ∧ β'.1 = T.beside a.swap := by
  refine canFind_canonicalCurve.bind
    ⟨fun ((T, f, _), γ) => (canFind_others.run (T, f, canFind_arc.run (T, γ)), canFind_arc.run (T, γ)), by polytime,
      fun ((T, f, _), γ) ⟨⟨_, hf, infinite, _, _⟩, hγ, canonical⟩ => ?_⟩
  obtain ⟨ha, mem, beside⟩ := canFind_arc.spec (T, γ) ⟨‹_›, hγ⟩
  replace canonical := (Circle.walls_eq mem ▸ (isWallSystem_closedCrs hf).walls_subset canonical)
    (Circle.self_mem_walls _)
  obtain ⟨φ, power, fixed, eq⟩ :=
    canFind_others.spec (T, f, canFind_arc.run (T, γ)) ⟨‹_›, hf, infinite, ha, canonical.1, beside⟩
  refine ⟨ha, canonical, eq.trans ?_, beside⟩
  rw [← power.closedCrs_eq hf] at canonical ⊢
  rw [ha.curvesOver_closedCrs power.isLift fixed canonical, Set.union_sdiff_left]

/-- Given a curve with a finite orbit, one can find disjoint preimages of the canonical curves, one for each. -/
theorem canFind_closedCrs : CanFind (fun ((T, f, γ) : Triangulation × Lift × Lift) => T.ClosedReduces f.1 γ.1)
    fun (T, f, _) (L : List Lift) => T.IsCurveSystem (T.curves L) ∧ T.axis '' T.curves L = T.closedCrs f.1 ∧
      ∀ γ ∈ T.curves L, ∀ β ∈ T.curves L, (T.axis γ).SameCurve (T.axis β) → T.SameCurve γ β := by
  -- Of the two curves beside the arc we keep only `β`.
  refine canFind_canonicalArc.bind ⟨fun (_, M, _, β, _) => β :: M, by polytime,
    fun ((T, f, _), M, a, β, _) ⟨⟨_, hf, _, _, _⟩, ha, mem, others, hβ, _⟩ => ?_⟩
  have hW := isWallSystem_closedCrs hf
  have hR := hW.isCurveSystem ha
  have curve := ha.isCurve_beside
  have split : T.curves (β :: M) = T.saturate {T.beside a} ∪ T.curves M := by
    ext
    simp [curves, saturate, hβ]
  have sub : T.curves (β :: M) ⊆ T.curvesOver (T.closedCrs f.1) a := split ▸ Set.union_subset
    (hR.saturate_subset fun _ h => hW.pushOffs_subset ha mem (subset_saturate (.inl h))) fun _ h => (others ▸ h).1
  refine ⟨curves_eq_saturate ▸ hR.saturate fun _ ⟨_, h, eq⟩ => sub (eq ▸ mem_curves h), ?_, fun γ hγ δ hδ same => ?_⟩
  · refine Set.Subset.antisymm (fun _ ⟨_, h, eq⟩ => eq ▸ (sub h).2.2) fun w hw => ?_
    obtain ⟨γ, hγ, rfl⟩ := (hW.image_curvesOver ha mem).symm ▸ hw
    rw [split]
    by_cases beside : γ ∈ T.pushOffs a
    · rw [← ha.curvesOver_walls, ← Circle.walls_eq ha.sameCurve_axis_beside.mem_walls] at beside
      exact (curve.mem_walls_axis.1 beside.2.2).imp fun _ => .imp_left .inl
    · exact ⟨γ, .inr (others ▸ ⟨hγ, beside⟩), rfl⟩
  -- By (8.1), only `β` and its reverse could become homotopic. But no curve is homotopic to its reverse.
  obtain same | beside := ha.sameCurve_or_mem_pushOffs (sub hγ).1 (sub hδ).1 (sub hγ).2.1 (sub hδ).2.1 same
  · exact same
  have turned {γ δ} (h : T.SameCurve (T.beside a) γ) (h' : T.SameCurve (T.beside a)⁻¹ δ) :
      ¬ (T.axis γ).SameCurve (T.axis δ) := fun same =>
    let ⟨p, hp, eq⟩ := ((h.axis curve).trans same).trans (h'.axis curve.inv).symm
    Circle.apply_ne_rev hp _ (eq.symm.trans curve.axis_inv)
  rw [split, others] at hγ hδ
  obtain ⟨_, rfl, h | h⟩ := hγ.resolve_right (·.2 beside.1) <;>
    obtain ⟨_, rfl, k | k⟩ := hδ.resolve_right (·.2 beside.2)
  exacts [h.symm.trans k, absurd same (turned h k), absurd same.symm (turned k h), h.symm.trans k]

end MappingClasses
