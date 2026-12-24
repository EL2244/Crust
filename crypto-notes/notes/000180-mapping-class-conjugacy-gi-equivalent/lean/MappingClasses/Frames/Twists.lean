import MappingClasses.Frames.Curves
import MappingClasses.Gluing.Twists
import MappingClasses.Statements

/-!
# Words in Dehn twists

A word in Dehn twists, or in any classes, can be converted to coordinates in polynomial time. The paper takes this from
note 000179 on braids, in its remarks after Theorem 1.1.

To compute one twist, change to a triangulation that contains the arc beside its curve. Each edge then crosses at most
two axes, one near each end, so its image under a power of the twist can be written down, even if the exponent is given
in binary. A class is known once the images of the triangles are. Then we multiply the letters of the word.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Triangulation

variable {T : Triangulation} {R : Set (Perm Cusp)} {β : Perm Cusp} {p q x : Cusp}

open Classical in
/-- The axis of the oriented curve `β` that has `p` on its left and `q` on its right, or `1` if there is none. Here the
arc from `x` to `β x` is to run beside the curve, and the chord from `p` to `q` is not to cross that arc. -/
def axisNear (T : Triangulation) (x : Cusp) (β : Perm Cusp) (p q : Cusp) : Perm Cusp :=
  let δ := T.carryNext (x, β x) (p, q)
  if δ ∈ T.deck ∧ δ⁻¹ p ∈ leftOf β ∧ δ⁻¹ q ∉ leftOf β then δ * β * δ⁻¹ else 1

theorem RunsBeside.axisNear_spec (h : T.RunsBeside β x) (curve : T.IsCurve β) (apart : T.Apart (p, q) (x, β x)) :
    ∃ o : Option (Perm Cusp), T.axisNear x β p q = o.getD 1 ∧
      ∀ α, o = some α ↔ T.SameCurve β α ∧ p ∈ leftOf α ∧ q ∉ leftOf α := by
  have spec {α : Perm Cusp} := h.carryNext_spec (α := α) curve apart
  simp only [axisNear] at spec ⊢
  generalize T.carryNext (x, β x) (p, q) = δ at *
  split
  next found =>
    simp only [← mem_leftOf_conj (T.preservesOrder_of_mem found.1)] at found
    exact ⟨some _, rfl, fun α => Option.some_inj.trans
      ⟨fun eq => eq ▸ ⟨⟨δ, found.1, rfl⟩, found.2⟩, fun ⟨same, left, right⟩ => (spec same left right).2.1⟩⟩
  next missed =>
    refine ⟨none, rfl, fun α => ⟨nofun, fun ⟨same, left, right⟩ => ?_⟩⟩
    obtain ⟨hδ, rfl, -⟩ := spec same left right
    rw [mem_leftOf_conj (T.preservesOrder_of_mem hδ)] at left right
    exact (missed ⟨hδ, left, right⟩).elim

theorem axisNear_mem (hβ : β ∈ T.deck) : T.axisNear x β p q ∈ T.deck := by
  simp only [axisNear]
  split
  next h => exact mul_mem (mul_mem h.1 hβ) (inv_mem h.1)
  next => exact one_mem _

/-- The effect of a twist on a chord that does not cross the arc beside its curve. -/
theorem RunsBeside.twistShift_eq (h : T.RunsBeside β x) (curve : T.IsCurve β) (apart : T.Apart (p, q) (x, β x))
    (k : ℤ) : twistShift {α | T.SameCurve β α ∨ T.SameCurve β⁻¹ α} (fun _ => k) p q =
      (T.axisNear x β p q ^ k)⁻¹ * T.axisNear x β q p ^ k := by
  obtain ⟨first, eq, near⟩ := h.axisNear_spec curve apart
  obtain ⟨last, eq', far⟩ := h.axisNear_spec (p := q) (q := p) curve apart.swap_left
  have list : AxesCrossed {α | T.SameCurve β α ∨ T.SameCurve β⁻¹ α} p q (first.toList.map (·⁻¹) ++ last.toList) := by
    refine ⟨fun α => ?_, List.pairwise_append.2 ⟨by cases first <;> simp, by cases last <;> simp, ?_⟩⟩
    · simp only [List.mem_append, List.mem_map, Option.mem_toList, inv_eq_iff_eq_inv, exists_eq_right, near, far,
        Set.mem_ofPred_eq, or_and_right]
      refine or_comm.trans (or_congr (and_congr_right' and_comm) ?_)
      rw [show T.SameCurve β α⁻¹ ↔ T.SameCurve β⁻¹ α from ⟨(·.inv), (·.inv)⟩]
      exact and_congr_right fun same => by simp [(same.isCurve curve.inv).isHyperbolic.mem_leftOf_inv]
    · simp only [List.forall_mem_map, Option.mem_toList, near, far]
      rintro α ⟨same, left, right⟩ α' ⟨same', left', right'⟩
      have hα := same.isCurve curve
      have hα' := same'.isCurve curve
      have beside := (h.carryNext_spec curve apart same left right).2.2
      refine Set.ssubset_iff_subset_ne.2
        ⟨beside.leftOf_inv_subset hα.apply_ne hα'.isHyperbolic (fun γ hγ => ?_) right' left' right,
          fun eq => hα.not_sameCurve_inv (hα'.eq_of_leftOf_eq hα.inv eq ▸ same.symm.trans same')⟩
      obtain ⟨δ, hδ, rfl⟩ := same.symm.trans same'
      simpa using mt (separates_conj (T.preservesOrder_of_mem hδ)).1
        (beside.not_separates hα.apply_ne (mul_mem (inv_mem hδ) hγ))
  rw [twistShift, list.eq, eq, eq']
  cases first <;> cases last <;> simp

/-- The far end of the chord from `p` to `q` after `k` twists, when its near end is held in place. -/
def twistedEnd (T : Triangulation) (x : Cusp) (β : Lift) (k : Binary ℤ) (p q : Cusp) : Cusp :=
  (modularPow (T.axisNear x β.1 p q) k.val)⁻¹ (modularPow (T.axisNear x β.1 q p) k.val q)

@[polytime] theorem polyTime_twistedEnd : PolyTime fun a : Triangulation × Cusp × Lift × Binary ℤ × Cusp × Cusp =>
    a.1.twistedEnd a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := by polytime

/-- Some lift of the `k`-th power of the twist fixes a given vertex of the new triangulation, and moves its neighbours
as `twistedEnd` says. -/
theorem RunsBeside.exists_twist {T' : Triangulation} {φ : Perm Cusp} {β : Lift} (h : T.RunsBeside β.1 x)
    (curve : T.IsCurve β.1) (hφ : IsLift T T' φ) (edge : Farey (φ x) (φ (β.1 x))) (k : Binary ℤ) (u : Cusp) :
    ∃ δ ∈ T.deck, (δ * T.twist β.1 ^ k.val * φ⁻¹) u = φ⁻¹ u ∧
      ∀ v, Farey u v → (δ * T.twist β.1 ^ k.val * φ⁻¹) v = T.twistedEnd x β k (φ⁻¹ u) (φ⁻¹ v) := by
  have twisting := curve.isTwisting k.val
  refine ⟨_, inv_mem (twisting.twistShift_mem ⊤ (φ⁻¹ u)), ?_, fun v hv => ?_⟩
  · simp [curve.twist_zpow, twisting.multitwist_apply]
  · rw [Perm.mul_apply, Perm.mul_apply, curve.twist_zpow, twisting.multitwist_apply,
      ← twisting.twistShift_mul ⊤ (φ⁻¹ u) (φ⁻¹ v), h.twistShift_eq curve (hφ.apart_of_farey (a := (_, _)) hv edge)]
    simp [twistedEnd, modularPow_eq (T.deck_le_modular (axisNear_mem h.mem))]

end Triangulation

/-- A twist can be computed from a triangulation that contains the arc beside its curve. -/
private theorem exists_ptime_twist {A : Type} {e : A → Tree} {T T' : A → Triangulation} {x : A → Cusp} {β φ : A → Lift}
    {k : A → Binary ℤ} (hT : PTime e T) (hx : PTime e x) (hβ : PTime e β) (hT' : PTime e T') (hφ : PTime e φ)
    (hk : PTime e k) (beside : ∀ a, (T a).RunsBeside (β a).1 (x a)) (curve : ∀ a, (T a).IsCurve (β a).1)
    (frame : ∀ a, IsLift (T a) (T' a) (φ a).1) (edge : ∀ a, Farey ((φ a).1 (x a)) ((φ a).1 ((β a).1 (x a)))) :
    ∃ τ : A → Lift, PTime e τ ∧ ∀ a, ∃ δ ∈ (T a).deck, (τ a).1 = δ * (T a).twist (β a).1 ^ (k a).val := by
  choose δ mem near far using fun a => (beside a).exists_twist (curve a) (frame a) (edge a) (k a)
  have lift (a : A) := (((curve a).isLift_twist.zpow (k a).val).deck_mul (mem a ⊤)).mul (frame a).inv
  have forward := ptime_apply_of_triangles (e := e) (t := fun a i =>
      let E := (T' a).edge i
      ((φ a).1⁻¹ E.1, (T a).twistedEnd (x a) (β a) (k a) ((φ a).1⁻¹ E.1) ((φ a).1⁻¹ E.2),
        (T a).twistedEnd (x a) (β a) (k a) ((φ a).1⁻¹ E.1) ((φ a).1⁻¹ (apex E.1 E.2))))
    lift hT' (by simp only [near, fun a => far a ⊤ 0 farey_base]; polytime) (by polytime) fun a i => by
      have lies := (T' a).over_edge i
      dsimp only
      generalize (T' a).edge i = E at *
      have hγ := (lift a).inv_conj_mem (mul_mem (mem a E.1) (inv_mem (mem a ⊤)))
      refine ⟨_, _, _, lies.map hγ, lies.farey.triangle.map (Triangulation.deck_le_modular hγ), ?_⟩
      rw [← far a _ _ lies.farey, ← far a _ _ lies.farey.triangle.rotate.rotate.farey.symm, ← near a E.1]
      simp
  exact ⟨_, ((LiftTime.of_forward lift hT' hT forward).mul (.val hφ)).ptime, fun a => ⟨_, mem a ⊤, by simp⟩⟩

/-- One can compute a power of a Dehn twist, with the exponent in binary. -/
theorem canFind_twist : CanFind (fun p : Triangulation × Lift × Binary ℤ => p.1.IsCurve p.2.1.1)
    fun (T, γ, k) (τ : Lift) => ∃ δ ∈ T.deck, τ.1 = δ * T.twist γ.1 ^ k.val := by
  let P (p : Triangulation × Lift × Binary ℤ) := p.1.IsCurve p.2.1.1
  have input : PTime (sub enc P) fun p => p.1 := by polytime
  obtain ⟨arc, harc, beside⟩ : ∃ arc : Subtype P → Cusp × Lift, PTime (sub enc P) arc ∧
      ∀ p, ((arc p).2 = p.1.2.1 ∨ (arc p).2 = p.1.2.1⁻¹) ∧ p.1.1.RunsBeside (arc p).2.1 (arc p).1 :=
    ⟨_, canFind_runsBeside.ptime_run (input.fst.pair input.snd.fst), fun p => canFind_runsBeside.spec (_, _) p.2⟩
  obtain ⟨F, hF, frame⟩ : ∃ F : Subtype P → Triangulation × Lift, PTime (sub enc P) F ∧
      ∀ p, IsLift p.1.1 (F p).1 (F p).2.1 ∧ Farey ((F p).2.1 (arc p).1) ((F p).2.1 ((arc p).2.1 (arc p).1)) :=
    ⟨fun p => canFind_frame.run (p.1.1, [((arc p).1, (arc p).2.1 (arc p).1)]), by polytime, fun p =>
      (canFind_frame.spec (_, [_]) ((beside p).2.isArc.isArcSystem.mono fun _ => List.mem_singleton.1)).imp_right
        (· _ List.mem_cons_self)⟩
  have same (p : Subtype P) : p.1.1.IsCurve (arc p).2.1 ∧ p.1.1.twist (arc p).2.1 = p.1.1.twist p.1.2.1.1 := by
    obtain eq | eq := (beside p).1 <;> rw [eq]
    exacts [⟨p.2, rfl⟩, ⟨Triangulation.IsCurve.inv p.2, by simp [Triangulation.twist, or_comm]⟩]
  obtain ⟨τ, fast, right⟩ := exists_ptime_twist input.fst harc.fst harc.snd hF.fst hF.snd input.snd.snd
    (fun p => (beside p).2) (fun p => (same p).1) (fun p => (frame p).1) fun p => (frame p).2
  exact .of_ptime fast fun p => by simpa only [(same p).2] using right p

/-! ## Multiplying out -/

/-- The list consists of classes whose product is the class `φ`. -/
private structure Factors (T : Triangulation) (L : List Lift) (φ : Perm Cusp) : Prop where
  each : ∀ f ∈ L, IsLift T T f.1
  isLift : IsLift T T φ
  prod_eq : ∃ δ ∈ T.deck, L.prod.1 = δ * φ

namespace Factors

variable {T : Triangulation} {L : List Lift} {g : Lift} {φ ψ : Perm Cusp}

private theorem nil : Factors T [] 1 := ⟨nofun, .one T, 1, one_mem _, rfl⟩

private theorem cons (h : Factors T L φ) (hψ : IsLift T T ψ) (same : ∃ δ ∈ T.deck, g.1 = δ * ψ) :
    Factors T (g :: L) (ψ * φ) := by
  obtain ⟨δ, hδ, eq⟩ := h.prod_eq
  obtain ⟨δ', hδ', eq'⟩ := same
  refine ⟨List.forall_mem_cons.2 ⟨eq' ▸ hψ.deck_mul hδ', h.each⟩, hψ.mul h.isLift, _, mul_mem hδ' (hψ.conj_mem hδ), ?_⟩
  rw [List.prod_cons, Subgroup.coe_mul, eq, eq']
  simp [mul_assoc]

private theorem codeOfClass_eq (h : Factors T L φ) : codeOfClass T T (T.product L) = classCode T T φ := by
  obtain ⟨δ, hδ, eq⟩ := h.prod_eq
  have lift := eq ▸ h.isLift.deck_mul hδ
  rwa [T.product_eq h.each, lift.codeOfClass_eq, classCode_eq_iff lift h.isLift, eq, mul_inv_cancel_right]

end Factors

/-- A word in classes can be converted to coordinates in polynomial time. -/
theorem canFind_classWord : ProductsToCoordinates := by
  let classes (T : Triangulation) (w : List (ClassCode × Bool)) :=
    w.map fun t => if t.2 then (traceClass T T t.1)⁻¹ else traceClass T T t.1
  refine ⟨fun (T, w) => codeOfClass T T (T.product (classes T w)), by simp only [classes]; polytime,
    fun T w each => Factors.codeOfClass_eq ?_⟩
  induction w with
  | nil => exact .nil
  | cons letter w ih =>
    obtain ⟨lift, rest⟩ := List.forall_mem_cons.1 each
    obtain ⟨δ, hδ, eq⟩ := lift.traceClass_eq
    obtain ⟨φ, _ | _⟩ := letter
    · exact (ih rest).cons lift ⟨δ, hδ, eq⟩
    · exact (ih rest).cons lift.inv ⟨_, lift.inv.conj_mem (inv_mem hδ), by simp [eq, mul_assoc]⟩

/-- A word in Dehn twists can be converted to coordinates in polynomial time. -/
theorem canFind_twistWord : WordsToCoordinates := by
  let twists (T : Triangulation) (w : TwistWord) :=
    w.map fun t => canFind_twist.run (T, (T.traceCurves t.1).headD 1, t.2)
  refine ⟨fun (T, w) => codeOfClass T T (T.product (twists T w)), by simp only [twists]; polytime, fun T w φ h => ?_⟩
  suffices Factors T (twists T w) φ from ⟨this.isLift, this.codeOfClass_eq⟩
  induction h with
  | nil => exact .nil
  | @cons γ τ φ w k curve twist _ ih =>
    obtain rfl := curve.isTwist_iff.1 twist
    refine ih.cons (curve.isLift_twist.zpow k) ?_
    have system : T.IsCurveSystem (T.axes γ) := (curve.isTwisting 1).isCurveSystem
    have traced := system.curves_traceCurves
    dsimp only
    generalize T.traceCurves _ = L at traced ⊢
    obtain _ | ⟨β, L⟩ := L
    · exact absurd (traced ▸ Or.inl (Triangulation.SameCurve.refl γ) : γ ∈ T.curves []) (by simp [T.curves_nil])
    have mem : T.SameCurve γ β.1 ∨ T.SameCurve γ⁻¹ β.1 := traced.subset (T.mem_curves List.mem_cons_self)
    have same : T.twist β.1 = T.twist γ := by
      have iff {γ β : Perm Cusp} (h : T.SameCurve γ β) (α : Perm Cusp) : T.SameCurve β α ↔ T.SameCurve γ α :=
        ⟨h.trans, h.symm.trans⟩
      obtain h | h := mem <;> simp only [Triangulation.twist, iff h, iff h.inv, inv_inv, or_comm]
    exact same ▸ canFind_twist.spec (T, β, ⟨k⟩) (system.isCurve _ mem)

end MappingClasses
