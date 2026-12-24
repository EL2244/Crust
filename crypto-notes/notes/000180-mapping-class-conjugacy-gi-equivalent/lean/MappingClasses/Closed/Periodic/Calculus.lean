import MappingClasses.Closed.Periodic.Bicorns
import MappingClasses.Closed.Words.Homotopy
import MappingClasses.Closed.Words.Crossings
import MappingClasses.Frames.Crossings
import MappingClasses.Tracing.Classes
import MappingClasses.Arcs.Coordinates

/-!
# Computing on the circle of the closed surface

We give codes to the points of the circle and to the lifts that act on it. A point is written as a short chord that
depends only on its arc, and a member of `T.mod` as the lift that is read from its coordinates. The operations of Lemma
8.5 then become functions on these two types, and the second half of the file shows that they take polynomial time. So
the algorithms of this folder can be written as the formulas that occur in its proofs.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

namespace Lines

section
variable {T : Triangulation} [T.IsClosed] {u v x y : T.Circle}

/-- The chord that serves as the code of a point. -/
@[irreducible] def arcOf (x : T.Circle) : Chord := T.tidyArc x.chord

omit [T.IsClosed] in
theorem sameArc_arcOf (x : T.Circle) : T.SameArc x.chord (arcOf x) := by unfold arcOf; exact x.isArc.sameArc_tidyArc

omit [T.IsClosed] in
theorem isArc_arcOf (x : T.Circle) : T.IsArc (arcOf x) := x.isArc.congr (sameArc_arcOf x)

omit [T.IsClosed] in
@[simp] theorem point_arcOf (x : T.Circle) : T.point (arcOf x) = x := by simp [← (sameArc_arcOf x).point_eq]

/-- The lift that serves as the code of a class of the punctured surface. -/
@[irreducible] def liftOf (g : T.mod) : Lift := traceClass T T (classCode T T (mem_mod_iff.1 g.2).choose)

theorem liftOf_eq {g : T.mod} {φ : Perm Cusp} (h : IsLift T T φ) (eq : T.act φ = g.1) :
    liftOf g = traceClass T T (classCode T T φ) := by
  obtain ⟨h', -, eq'⟩ := (mem_mod_iff.1 g.2).choose_spec
  rw [liftOf, (classCode_eq_iff h' h).2 ((act_eq_act_iff h' h).1 (eq'.trans eq.symm))]

private theorem liftOf_spec (g : T.mod) : IsLift T T (liftOf g).1 ∧ T.act (liftOf g).1 = g.1 := by
  obtain ⟨φ, h, -, eq⟩ := mem_mod_iff.1 g.2
  obtain ⟨δ, hδ, traced⟩ := h.traceClass_eq
  rw [liftOf_eq h eq, traced, act_mul (.of_mem hδ) h, act_of_mem hδ, one_mul]
  exact ⟨h.deck_mul hδ, eq⟩

theorem isLift_liftOf (g : T.mod) : IsLift T T (liftOf g).1 := (liftOf_spec g).1

@[simp] theorem act_liftOf (g : T.mod) : T.act (liftOf g).1 = g.1 := (liftOf_spec g).2

scoped instance : Coded T.Circle :=
  ⟨fun x => enc (arcOf x), fun x y h => by simpa using congrArg T.point (enc_injective h)⟩

scoped instance (priority := high) : Coded T.mod :=
  ⟨fun g => enc (liftOf g), fun g h eq => Subtype.ext (by simpa using congrArg (T.act ·.1) (enc_injective eq))⟩

/-- A power of the push along an arc. -/
@[irreducible] def pushPow (x : T.Circle) (k : ℤ) : T.mod := ⟨x.push ^ k, zpow_push_mem_mod x k⟩

@[simp] theorem coe_pushPow (x : T.Circle) (k : ℤ) : (pushPow x k).1 = x.push ^ k := by rw [pushPow]

/-- The number of translations along `y` that bring `u` next to `v`. -/
def align (y u v : T.Circle) : ℤ := (canFind_pushFloor.run (T, arcOf y, arcOf u, arcOf v)).val

theorem align_spec (hu : Ccw y u y.rev) (hv : Ccw y v y.rev) :
    ¬ Ccw y (slide y (align y u v) u) v ∧ Ccw y (slide y (align y u v + 1) u) v := by
  simpa only [point_arcOf, slide, align] using canFind_pushFloor.spec (T, arcOf y, arcOf u, arcOf v)
    ⟨‹_›, isArc_arcOf y, isArc_arcOf u, isArc_arcOf v, by simp only [point_arcOf]; exact ⟨hu, hv⟩⟩

/-- The class of a lift. -/
@[irreducible] def classOf (T : Triangulation) [T.IsClosed] (φ : Lift) : T.mod :=
  open Classical in if h : IsLift T T φ.1 then ⟨T.act φ.1, act_mem_mod h⟩ else 1

theorem coe_classOf {φ : Lift} (h : IsLift T T φ.1) : (classOf T φ).1 = T.act φ.1 := by simp [classOf, h]

/-- The point of a chord. -/
@[irreducible] def pointOf (T : Triangulation) (a : Chord) : T.Circle :=
  open Classical in T.point (if T.IsArc a then a else (⊤, 0))

omit [T.IsClosed] in
theorem pointOf_eq {a : Chord} (h : T.IsArc a) : pointOf T a = T.point a := by simp [pointOf, h]

/-- A push that takes `x` to `y`, if there is one. -/
def pushTo (x y : T.Circle) : T.mod := classOf T (canFind_pushBetween.run (T, arcOf x, arcOf y)).1

theorem pushTo_spec (x y : T.Circle) : (pushTo x y).1 ∈ T.pi ∧ ((∃ p ∈ T.pi, p x = y) → (pushTo x y).1 x = y) := by
  obtain ⟨pushes, right⟩ := canFind_pushBetween.spec (T, arcOf x, arcOf y) ⟨‹_›, isArc_arcOf x, isArc_arcOf y⟩
  rw [pushTo, coe_classOf pushes.isLift]
  refine ⟨pushes.act_eq ▸ push_mem_pi pushes.mem, fun h => ?_⟩
  have := (right (by simpa using h)).point_eq
  rwa [← act_point pushes.isLift (isArc_arcOf x), point_arcOf, point_arcOf] at this

open Classical in
/-- A wall of `y` that follows `x`, if there is one. -/
def crossing (x y : T.Circle) : T.Circle :=
  let z := (classOf T (canFind_transverse.run (T, arcOf x, arcOf y))).1 y
  if z.Follows x then z else z.rev

theorem crossing_spec (x y : T.Circle) :
    crossing x y ∈ y.walls ∧ ∀ w ∈ y.walls, x.Transverse w → (crossing x y).Follows x := by
  obtain ⟨lift, mem, right⟩ := canFind_transverse.spec (T, arcOf x, arcOf y) ⟨‹_›, isArc_arcOf x, isArc_arcOf y⟩
  have wall := Circle.apply_mem_walls mem y.self_mem_walls
  simp only [point_arcOf] at right
  rw [crossing, coe_classOf lift]
  split_ifs with h
  · exact ⟨wall, fun _ _ _ => h⟩
  · exact ⟨Circle.rev_mem_walls wall, fun w hw t => (transverse_iff.1 (right ⟨w, hw, t⟩)).resolve_left h⟩

/-- The two bicorn curves between the crossing of `x` with `y` and the next crossing of the two curves along `x`. -/
def bicorns (x y : T.Circle) : T.Circle × T.Circle :=
  let c := canFind_firstCrossed.run (T, [y.chord], x.chord)
  (pointOf T (⊤, c.1), pointOf T (⊤, c.2))

open Classical in
/-- The next wall of the curve `y` that follows `x`. -/
def nextCrossing (x y : T.Circle) : T.Circle :=
  let z := slide (bicorns x y).1 1 y
  if canFind_apart.run (T, x.chord, y.chord) then slide x 1 y else if z.Follows x then z else z.rev

theorem nextCrossing_spec (h : y.Follows x) : IsNextCrossing x y (nextCrossing x y) ∧
    (nextCrossing x y ≠ slide x 1 y → AreBicorns x y (nextCrossing x y) (bicorns x y).1 (bicorns x y).2) := by
  have apart : canFind_apart.run (T, x.chord, y.chord) ↔ Misses (T.arcs {y.chord}) ⊤ x.1 :=
    (canFind_apart.spec (T, x.chord, y.chord) y.isArc).trans
      (.trans (by simp) ((forall_apart_iff (T := T) (A := {y.chord}) (a := x.chord)).trans
        ⟨fun h _ _ => h _, fun h _ => h⟩))
  by_cases misses : Misses (T.arcs {y.chord}) ⊤ x.1
  · simpa [nextCrossing, apart.2 misses] using isNextCrossing_of_misses h misses
  have single : {a | a ∈ [y.chord]} = {y.chord} := by ext; simp
  have first := canFind_firstCrossed.spec (T, [y.chord], x.chord)
    (by simpa only [single] using ⟨y.isArc.isArcSystem, misses⟩)
  simp only [single] at first
  have next := isNextCrossing_wall h first
  have both := areBicorns_wall h first
  rw [← pointOf_eq (isArc_unicorns first).1, ← pointOf_eq (isArc_unicorns first).2] at both
  generalize T.wall _ = z at next both
  have both : AreBicorns x y z (bicorns x y).1 (bicorns x y).2 := both
  have wrong : ¬ z.rev.Follows x := by by_picture [back z, next.follows]
  obtain rfl : nextCrossing x y = z := by
    rcases both.push_eq with eq | eq <;> simp [nextCrossing, mt apart.1 misses, slide, eq, next.follows, wrong]
  exact ⟨next, fun _ => both⟩

/-- The successive crossings of `x` with the curve of `y`. -/
theorem isNextCrossing_iterate (h : y.Follows x) (k : ℕ) :
    IsNextCrossing x ((nextCrossing x)^[k] y) ((nextCrossing x)^[k + 1] y) := by
  rw [Function.iterate_succ_apply']
  induction k with
  | zero => exact (nextCrossing_spec h).1
  | succ k ih => rw [Function.iterate_succ_apply']; exact (nextCrossing_spec ih.follows).1

end

/-! ## Running times -/

variable {A : Type} {e : A → Tree} {T : A → Triangulation} [∀ a, (T a).IsClosed] {x y z : ∀ a, (T a).Circle}
  {g h : ∀ a, (T a).mod} {k : A → ℤ}

omit [∀ a, (T a).IsClosed] in
@[ptime] theorem ptime_arcOf (hx : PTime e x) : PTime e fun a => arcOf (x a) := hx

@[ptime] theorem ptime_liftOf (hg : PTime e g) : PTime e fun a => liftOf (g a) := hg

/-- To compute a point, it is enough to compute any chord over it. -/
theorem ptime_of_point (c : A → Chord) (hT : PTime e T) (arc : ∀ a, (T a).IsArc (c a))
    (eq : ∀ a, (T a).point (c a) = x a) (hc : PTime e c := by polytime) : PTime e x :=
  (ptime_tidyArc hT hc).congr (g := fun a => arcOf (x a)) fun a => by rw [arcOf, ← eq, (arc a).sameArc_point.tidyArc_eq]

/-- To compute a class, it is enough to compute any of its lifts. -/
theorem ptime_of_act (φ : A → Lift) (hT : PTime e T) (lift : ∀ a, IsLift (T a) (T a) (φ a).1)
    (eq : ∀ a, (T a).act (φ a).1 = (g a).1) (hφ : PTime e φ := by polytime) : PTime e g :=
  (ptime_tidyClass hT hT hφ).congr (g := fun a => liftOf (g a)) fun a => by
    rw [liftOf_eq (lift a) (eq a), tidyClass, (lift a).codeOfClass_eq]

open Classical in
@[ptime] theorem ptime_pointOf {c : A → Chord} (hT : PTime e T) (hc : PTime e c) :
    PTime e fun a => pointOf (T a) (c a) :=
  ptime_of_point (fun a => if (T a).IsArc (c a) then c a else (⊤, 0)) hT
    (fun a => by split_ifs with h; exacts [h, (default : (T a).Circle).isArc]) fun a => by rw [pointOf]

open Classical in
@[ptime] theorem ptime_classOf {φ : A → Lift} (hT : PTime e T) (hφ : PTime e φ) :
    PTime e fun a => classOf (T a) (φ a) :=
  ptime_of_act (fun a => if IsLift (T a) (T a) (φ a).1 then φ a else 1) hT
    (fun a => by split_ifs with h; exacts [h, .one _]) fun a => by split_ifs with h <;> simp [classOf, h]

@[ptime] theorem ptime_rev (hT : PTime e T) (hx : PTime e x) : PTime e fun a => (x a).rev :=
  ptime_of_point (fun a => (arcOf (x a)).swap) hT (fun _ => (isArc_arcOf _).swap) fun _ => by
    simp [(isArc_arcOf _).point_swap]

@[ptime] theorem ptime_chord (hT : PTime e T) (hx : PTime e x) : PTime e fun a => (x a).chord :=
  let q (a : A) : Cusp := ((T a).carryCusp (arcOf (x a)).1 ⊤).1 (arcOf (x a)).2
  let k (a : A) : ℤ := (canFind_wholeTurns.run (T a, ⊤, 0, q a)).val
  PTime.congr (f := fun a => ((⊤ : Cusp), ((T a).loop ⊤ ^ (-k a)) (q a))) (by simp only [k, q]; polytime) fun a => by
    have top : ((T a).carryCusp (arcOf (x a)).1 ⊤).1 (arcOf (x a)).1 = ⊤ :=
      carryCusp_apply (puncture_eq_iff.2 ((T a).exists_deck_apply _ _))
    have same : (T a).SameArc (x a).chord (⊤, q a) := (sameArc_arcOf _).trans ⟨_, carryCusp_mem .., top, rfl⟩
    have mem := zpow_mem ((T a).loop_mem ⊤) (-k a)
    have floor : ¬ Ccw ⊤ (q a) (((T a).loop ⊤ ^ k a) 0) ∧ Ccw ⊤ (q a) (((T a).loop ⊤ ^ (k a + 1)) 0) :=
      canFind_wholeTurns.spec (T a, ⊤, 0, q a) ⟨WithTop.zero_ne_top, (same.ne (x a).isArc.ne).symm⟩
    rw [← ccw_apply_iff mem, ← ccw_apply_iff (y := q a) mem] at floor
    simp only [← Perm.mul_apply, ← zpow_add, neg_add_cancel, neg_add_cancel_left, zpow_loop_apply_self, zpow_zero,
      zpow_one, Perm.one_apply] at floor
    have same := same.trans (c := (⊤, ((T a).loop ⊤ ^ (-k a)) (q a))) ⟨_, mem, zpow_loop_apply_self .., rfl⟩
    generalize ((T a).loop ⊤ ^ (-k a)) (q a) = r at floor same
    have arc := (x a).isArc.congr same
    have inside : r = 0 ∨ 0 < r ∧ r < (T a).loop ⊤ 0 := by
      by_picture [lt_top_iff_ne_top.2 (WithTop.zero_ne_top (α := ℚ)), (lt_top_iff_ne_top.2 arc.ne.symm : r < ⊤),
        le_top (a := (T a).loop ⊤ 0), floor]
    let w : (T a).Circle := ⟨r, inside.imp_right (⟨arc, ·⟩)⟩
    exact congrArg Circle.chord (a₂ := w) (by simpa using SameArc.point_eq (b := w.chord) same)

@[ptime] theorem pdec_ccw (hT : PTime e T) (hx : PTime e x) (hy : PTime e y) (hz : PTime e z) :
    PDec e fun a => Ccw (x a) (y a) (z a) :=
  show PDec e fun a => Ccw (x a).chord.2 (y a).chord.2 (z a).chord.2 by
    have := ptime_chord hT hx
    have := ptime_chord hT hy
    have := ptime_chord hT hz
    polytime

@[ptime] theorem ptime_apply (hT : PTime e T) (hg : PTime e g) (hx : PTime e x) : PTime e fun a => (g a).1 (x a) :=
  ptime_of_point (fun a => (liftOf (g a)).1 • arcOf (x a)) hT (fun _ => (isArc_arcOf _).map (isLift_liftOf _))
    (fun _ => by rw [← act_point (isLift_liftOf _) (isArc_arcOf _), act_liftOf, point_arcOf])
    (by simp only [smul_chord]; polytime)

@[ptime] theorem ptime_one (hT : PTime e T) : PTime e fun a => (1 : (T a).mod) :=
  ptime_of_act (fun _ => 1) hT (fun _ => .one _) (by simp)

@[ptime] theorem ptime_mul (hT : PTime e T) (hg : PTime e g) (hh : PTime e h) : PTime e fun a => g a * h a :=
  ptime_of_act (fun a => liftOf (g a) * liftOf (h a)) hT (fun _ => (isLift_liftOf _).mul (isLift_liftOf _))
    fun _ => by simp [act_mul (isLift_liftOf _) (isLift_liftOf _)]

@[ptime] theorem ptime_inv (hT : PTime e T) (hg : PTime e g) : PTime e fun a => (g a)⁻¹ :=
  ptime_of_act (fun a => (liftOf (g a))⁻¹) hT (fun _ => (isLift_liftOf _).inv) fun _ => by
    simp [act_inv (isLift_liftOf _)]

@[ptime] theorem ptime_prod {L : ∀ a, List (T a).mod} (hT : PTime e T) (hL : PTime e L) :
    PTime e fun a => (L a).prod := by
  have both (a : A) : IsLift (T a) (T a) ((T a).product ((L a).map liftOf)).1 ∧
      (T a).act ((T a).product ((L a).map liftOf)).1 = (L a).prod.1 := by
    rw [product_eq (List.forall_mem_map.2 fun g _ => isLift_liftOf g)]
    induction L a with
    | nil => exact ⟨.one _, by simp⟩
    | cons g L ih =>
      simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul]
      exact ⟨(isLift_liftOf g).mul ih.1, by rw [act_mul (isLift_liftOf g) ih.1, ih.2, act_liftOf]⟩
  exact ptime_of_act (fun a => (T a).product ((L a).map liftOf)) hT (fun a => (both a).1) fun a => (both a).2

@[ptime] theorem ptime_pow {n : A → ℕ} (hT : PTime e T) (hg : PTime e g) (hn : PTime e n) :
    PTime e fun a => g a ^ n a :=
  PTime.congr (f := fun a => (List.replicate (n a) (g a)).prod) (by polytime) fun _ => (List.prod_replicate ..).symm

@[ptime] theorem pdec_mem_pi (hT : PTime e T) (hg : PTime e g) : PDec e fun a => (g a).1 ∈ (T a).pi :=
  PDec.congr (p := fun a => canFind_mem_pi.run (T a, liftOf (g a)) = true) (by polytime) fun a => by
    simpa using (canFind_mem_pi.spec (T a, liftOf (g a)) ⟨inferInstance, isLift_liftOf _⟩).symm

@[ptime] theorem ptime_pushPow (hT : PTime e T) (hx : PTime e x) (hk : BTime e k) :
    PTime e fun a => pushPow (x a) (k a) :=
  have spec (a : A) := canFind_pushPow.spec (T a, arcOf (x a), ⟨k a⟩) ⟨inferInstance, isArc_arcOf _⟩
  ptime_of_act (fun a => canFind_pushPow.run (T a, arcOf (x a), ⟨k a⟩)) hT (fun a => (spec a).1)
    fun a => by simpa using (spec a).2

@[ptime] theorem ptime_slide (hT : PTime e T) (hx : PTime e x) (hk : BTime e k) (hy : PTime e y) :
    PTime e fun a => slide (x a) (k a) (y a) :=
  (ptime_apply hT (ptime_pushPow hT hx hk) hy).congr fun a => by simp [slide]

@[ptime] theorem btime_inter (hT : PTime e T) (hx : PTime e x) (hy : PTime e y) : BTime e fun a => (x a).inter (y a) :=
  PTime.congr (f := fun a => canFind_inter.run (T a, arcOf (x a), arcOf (y a))) (by polytime) fun a =>
    congrArg Binary.mk (by
      simpa using (canFind_inter.spec (T a, arcOf (x a), arcOf (y a)) ⟨inferInstance, isArc_arcOf _,
        isArc_arcOf _⟩).symm)

@[ptime] theorem btime_align (hT : PTime e T) (hx : PTime e x) (hy : PTime e y) (hz : PTime e z) :
    BTime e fun a => align (x a) (y a) (z a) := by
  unfold align; polytime

@[ptime] theorem ptime_pushTo (hT : PTime e T) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => pushTo (x a) (y a) := by
  unfold pushTo; polytime

@[ptime] theorem pdec_follows (hT : PTime e T) (hx : PTime e x) (hy : PTime e y) :
    PDec e fun a => (x a).Follows (y a) := by
  unfold Circle.Follows; polytime

@[ptime] theorem ptime_crossing (hT : PTime e T) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => crossing (x a) (y a) := by
  unfold crossing; polytime

@[ptime] theorem ptime_bicorns (hT : PTime e T) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => bicorns (x a) (y a) := by
  unfold bicorns; polytime

@[ptime] theorem ptime_nextCrossing (hT : PTime e T) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => nextCrossing (x a) (y a) := by
  unfold nextCrossing; polytime

end Lines

end MappingClasses
