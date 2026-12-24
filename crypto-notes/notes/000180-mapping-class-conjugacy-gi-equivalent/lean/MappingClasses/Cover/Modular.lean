import MappingClasses.Cover.Tree

/-!
# The modular group

A map that is defined on one edge can be developed over the whole tessellation, triangle by triangle. So the symmetries
of the tessellation act simply transitively on its oriented edges. They form the group `PSL₂(ℤ)`, but we work with their
action on the edges instead of with matrices.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {γ δ : Perm Cusp} {a b x y z : Cusp} {E : Cusp × Cusp}

/-! ## Developing -/

/-- A map into any circle keeps the order of all cusps as soon as it keeps the order of the corners of each triangle. -/
theorem preservesOrder_of_triangles {α : Type*} [LinearOrder α] {φ : Cusp → α}
    (h : ∀ x y z, FareyTriangle x y z → Ccw (φ x) (φ y) (φ z)) : PreservesOrder φ := by
  have side {x y b : Cusp} (e : Farey x y) (k : b = x ∨ Ccw x b y) : φ b = φ x ∨ Ccw (φ y) (φ x) (φ b) :=
    k.imp (congrArg φ) fun k => Farey.induction_towards (P := fun x y => Ccw (φ x) (φ y) (φ b)) (fun x y => h x y b)
      (fun x y z t _ ih => by by_picture [h x y z t, ih]) (fun x y z t _ ih => by by_picture [h x y z t, ih])
      e.symm k.rotate.rotate
  intro a b c k
  obtain ⟨x, y, z, t, ha, hb, hc⟩ := exists_median k
  by_picture [h x y z t, side t.1 ha, side t.2.1 hb, side t.2.2.1 hc]

theorem PreservesOrder.injective {α : Type*} [LinearOrder α] {φ : Cusp → α} (h : PreservesOrder φ) :
    Function.Injective φ := fun _ _ eq => not_not.1 fun ne => (exists_ccw ne).elim fun _ k => (h k).ne₁₃ eq

/-- A map that keeps the order is onto if every chord crosses the images of only finitely many edges. Otherwise we could
walk for ever towards a point that is missed. -/
theorem PreservesOrder.surjective_of_finite {α : Type*} [LinearOrder α] {φ : Cusp → α} (order : PreservesOrder φ)
    (finite : ∀ u v, {E : Cusp × Cusp | Farey E.1 E.2 ∧ Linked u v (φ E.1) (φ E.2)}.Finite) :
    Function.Surjective φ := by
  intro v
  by_contra missed
  replace missed := not_exists.1 missed
  obtain ⟨E, e, left⟩ : ∃ E : Cusp × Cusp, Farey E.1 E.2 ∧ Ccw (φ E.1) (φ E.2) v :=
    (ccw_or_ccw (order.injective.ne farey_base.ne) (missed _) (missed _)).elim (⟨(_, _), farey_base, ·⟩)
      (⟨(_, _), farey_base.symm, ·⟩)
  -- The edges on the way from `E` to `v` all cross one chord, so there is a last one.
  have few : {w | Ccw (φ (walkEdge E w).1) (φ (walkEdge E w).2) v}.Finite := by
    refine ((finite (φ (apex E.2 E.1)) v).preimage (walkEdge_injective e).injOn).subset
      fun w (k : Ccw _ _ _) => ⟨farey_walkEdge e w, ?_⟩
    have right : Ccw (walkEdge E w).2 (walkEdge E w).1 (apex E.2 E.1) := by
      by_picture [e.symm.triangle.ccw, beyond_walkEdge e w]
    by_picture [k, order right]
  obtain ⟨w, (k : Ccw _ _ _), longest⟩ := Set.exists_max_image _ List.length few ⟨[], left⟩
  -- Neither turn leads on towards `v`, which must then be the image of the apex.
  have stops (t : Bool) : ¬ Ccw (φ (turnEdge (walkEdge E w) t).1) (φ (turnEdge (walkEdge E w) t).2) v := fun k => by
    simpa using longest (w ++ [t]) (by simpa [walkEdge_append] using k)
  have both := And.intro (stops true) (stops false)
  dsimp only [turnEdge] at both
  by_picture [k, both, missed (apex (walkEdge E w).1 (walkEdge E w).2)]

/-- Suppose that every `Edge` has a triangle on its left, with the corner `third`. Then the tessellation can be mapped
to these triangles, with a given edge going to a given `Edge`. -/
theorem Farey.exists_develop {α : Type*} {Edge : α → α → Prop} {third : α → α → α} {u v : α} (h : Farey a b)
    (edge : Edge u v) (symm : ∀ {u v}, Edge u v → Edge v u) (side : ∀ {u v}, Edge u v → Edge v (third u v))
    (closes : ∀ {u v}, Edge u v → third v (third u v) = u) : ∃ φ : Cusp → α, φ a = u ∧ φ b = v ∧
      ∀ x y z, FareyTriangle x y z → Edge (φ x) (φ y) ∧ φ z = third (φ x) (φ y) := by
  have closes' {u v : α} (e : Edge u v) : third (third u v) u = v := by simpa only [closes e] using closes (side e)
  -- First map the edges. Then check that the images of all edges at one cusp begin at the same point.
  obtain ⟨f, start, rev, next⟩ := h.exists_rec (X := {s : α × α // Edge s.1 s.2}) ⟨(u, v), edge⟩
    (fun _ _ s => ⟨(s.1.2, s.1.1), symm s.2⟩) (fun _ _ s => ⟨(s.1.2, third s.1.1 s.1.2), side s.2⟩) (fun _ _ _ _ => rfl)
    fun _ _ _ s _ => Subtype.ext (by simp only [closes s.2, closes' s.2])
  choose o ho using exists_farey
  have first {x y : Cusp} (e : Farey x y) : (f x (o x)).1.1 = (f x y).1.1 := by
    refine (ho x).induction_around (P := fun y => (f x (o x)).1.1 = (f x y).1.1) rfl (fun y z t => ?_) e
    simp only [rev z x t.2.2.1, next y z x t.rotate, next x y z t, closes (f x y).2]
  have second {x y : Cusp} (e : Farey x y) : (f y (o y)).1.1 = (f x y).1.2 := by rw [first e.symm, rev x y e]
  refine ⟨fun x => (f x (o x)).1.1, (first h).trans (by rw [start]), (second h).trans (by rw [start]),
    fun x y z t => ?_⟩
  dsimp only
  rw [first t.1, second t.1, second t.2.1, next x y z t]
  exact ⟨(f x y).2, rfl⟩

/-! ## Symmetries -/

theorem FareyTriangle.map (t : FareyTriangle x y z) (h : γ ∈ modular) : FareyTriangle (γ x) (γ y) (γ z) := (h ..).2 t
theorem Farey.map (e : Farey x y) (h : γ ∈ modular) : Farey (γ x) (γ y) := (e.triangle.map h).farey

theorem modular.preservesOrder (h : γ ∈ modular) : PreservesOrder γ :=
  preservesOrder_of_triangles fun _ _ _ t => (t.map h).ccw

theorem modular.farey_iff (h : γ ∈ modular) : Farey (γ x) (γ y) ↔ Farey x y :=
  ⟨fun e => by simpa using e.map (inv_mem h), (·.map h)⟩

theorem modular.apex_apply (h : γ ∈ modular) (e : Farey x y) : apex (γ x) (γ y) = γ (apex x y) :=
  (e.triangle.map h).apex_eq

theorem walkEdge_map (hγ : γ ∈ modular) (h : Farey E.1 E.2) (w : List Bool) :
    walkEdge (γ E.1, γ E.2) w = (γ (walkEdge E w).1, γ (walkEdge E w).2) := by
  induction w generalizing E with
  | nil => rfl
  | cons t w ih =>
    rw [walkEdge_cons, walkEdge_cons, ← ih (farey_turnEdge h t)]
    cases t <;> simp only [turnEdge, modular.apex_apply hγ h]

theorem walkApex_map (hγ : γ ∈ modular) (h : Farey E.1 E.2) (w : List Bool) :
    walkApex (γ E.1, γ E.2) w = γ (walkApex E w) := by
  simp only [walkApex, walkEdge_map hγ h, modular.apex_apply hγ (farey_walkEdge h w)]

/-- A permutation that keeps the order and takes edges to edges is in the modular group. -/
theorem mem_modular (order : PreservesOrder γ) (edges : ∀ x y, Farey x y → Farey (γ x) (γ y)) : γ ∈ modular := by
  have iff (x y : Cusp) : Farey (γ x) (γ y) ↔ Farey x y :=
    ⟨fun e => farey_of_forall_not_linked (ne_of_apply_ne γ e.ne) fun u v e' l =>
      e.not_linked (edges u v e') (order.linked l), edges x y⟩
  intro x y z
  simp only [FareyTriangle, iff, order.ccw_iff]

/-- Only the identity fixes two cusps. -/
theorem modular.eq_one (h : γ ∈ modular) (ne : x ≠ y) (hx : γ x = x) (hy : γ y = y) : γ = 1 := by
  -- It fixes the first triangle on the way from one to the other, and then all triangles.
  obtain ⟨z, e, hz⟩ : ∃ z, Farey x z ∧ γ z = z := by
    by_cases e : Farey x y
    · exact ⟨y, e, hy⟩
    obtain ⟨E, t, left⟩ := exists_first_edge ne e
    have t' := t.map h
    have left' := modular.preservesOrder h left
    rw [hx] at t'
    rw [hy] at left'
    exact ⟨E.2, t.2.2.1, by
      by_picture [t.ccw, left, t'.ccw, left', t.1.not_linked t'.2.2.1, t'.1.not_linked t.2.2.1]⟩
  refine Equiv.ext fun p => ?_
  obtain ⟨q, hq⟩ := exists_farey p
  refine (e.induction (P := fun x y => γ x = x ∧ γ y = y) ⟨hx, hz⟩ (fun _ _ _ => And.symm) (fun x y z t k => ?_) hq).1
  exact ⟨k.2, (t.map h).unique (by rwa [k.1, k.2])⟩

/-- A member of the modular group is determined by the images of two cusps. -/
theorem modular.ext (hγ : γ ∈ modular) (hδ : δ ∈ modular) (ne : x ≠ y) (hx : γ x = δ x) (hy : γ y = δ y) : γ = δ :=
  inv_mul_eq_one.1 <| modular.eq_one (mul_mem (inv_mem hγ) hδ) ne (by simp [← hx]) (by simp [← hy])

/-- A symmetry that reverses no edge and rotates no triangle takes some edge to itself or to an edge beyond it. -/
theorem modular.exists_beyond (hγ : γ ∈ modular) (reversed : ∀ {x y}, Farey x y → ¬ (γ x = y ∧ γ y = x))
    (rotated : ∀ {x y z}, FareyTriangle x y z → ¬ (γ x = y ∧ γ y = z ∨ γ y = x ∧ γ z = y)) :
    ∃ x y, Farey x y ∧ Beyond x y (γ x) (γ y) := by
  by_contra none
  have stays {x y : Cusp} (e : Farey x y) : ¬ Beyond x y (γ x) (γ y) := fun le => none ⟨x, y, e, le⟩
  -- Otherwise some edge and its image have each other on the left. Then the same holds for the next edge on the way
  -- from one to the other, and this cannot go on for ever.
  have faces {x y : Cusp} (e : Farey x y) : ¬ Beyond x y (γ y) (γ x) := fun le => by
    obtain ⟨b, hb⟩ := exists_ccw (e.map hγ).ne
    refine Farey.induction_towards (b := b) (P := fun x y => Ccw (γ x) b (γ y) → ¬ Beyond x y (γ y) (γ x)) ?_ ?_ ?_ e
      (by by_picture [hb, le]) hb le
    · intro x y t hb le
      have e := t.1.map hγ
      by_picture [t.ccw, hb, le, reversed t.1, e.not_linked t.2.1, e.not_linked t.2.2.1]
    all_goals
      intro x y z t k ih hb le
      have t' := t.map hγ
      by_picture [t.ccw, k, hb, le, reversed t.1, t'.1.not_linked t.2.1, t'.1.not_linked t.2.2.1, t'.ccw, rotated t,
        rotated t.rotate.rotate, t'.2.1.not_linked t.2.1, t'.2.1.not_linked t.2.2.1, t'.2.2.1.not_linked t.2.1,
        t'.2.2.1.not_linked t.2.2.1, stays t.2.1.symm, stays t.2.2.1.symm, ih]
  have e := farey_base
  rcases e.beyond_cases (e.map hγ) with k | k | k | k
  exacts [stays e k, faces e k, faces e.symm k, stays e.symm k]

/-- The modular group is transitive on the oriented edges. -/
theorem Farey.exists_modular (h : Farey a b) (h' : Farey x y) : ∃ γ ∈ modular, γ a = x ∧ γ b = y := by
  obtain ⟨φ, ha, hb, develops⟩ := h.exists_develop (third := apex) h' Farey.symm (fun e => e.triangle.2.1)
    fun e => e.triangle.rotate.apex_eq
  have triangles (x y z : Cusp) (t : FareyTriangle x y z) : FareyTriangle (φ x) (φ y) (φ z) :=
    (develops x y z t).2 ▸ (develops x y z t).1.triangle
  have order := preservesOrder_of_triangles fun x y z t => (triangles x y z t).ccw
  have onto (p : Cusp) : ∃ u, φ u = p := by
    obtain ⟨q, e⟩ := exists_farey p
    obtain ⟨u, _, -, hu, -⟩ : ∃ u v, Farey u v ∧ φ u = p ∧ φ v = q := by
      refine h'.induction (P := fun p q => ∃ u v, Farey u v ∧ φ u = p ∧ φ v = q) ⟨a, b, h, ha, hb⟩ ?_ ?_ e
      · exact fun _ _ _ ⟨u, v, e, k⟩ => ⟨v, u, e.symm, k.symm⟩
      · rintro _ _ r t ⟨u, v, e, rfl, rfl⟩
        exact ⟨v, _, e.triangle.2.1, rfl, (triangles _ _ _ e.triangle).unique t⟩
    exact ⟨u, hu⟩
  exact ⟨.ofBijective φ ⟨order.injective, onto⟩, mem_modular order fun _ _ e => (triangles _ _ _ e.triangle).1, ha, hb⟩

open Classical in
/-- The member of the modular group that takes the edge `∞ → 0` to the edge `x → y`. -/
def ofEdge (x y : Cusp) : Perm Cusp := if h : Farey x y then (farey_base.exists_modular h).choose else 1

private theorem ofEdge_spec (h : Farey x y) : ofEdge x y ∈ modular ∧ ofEdge x y ⊤ = x ∧ ofEdge x y 0 = y := by
  rw [ofEdge, dite_eq_left h]
  exact (farey_base.exists_modular h).choose_spec

theorem ofEdge_mem (x y : Cusp) : ofEdge x y ∈ modular := by
  by_cases h : Farey x y
  · exact (ofEdge_spec h).1
  · rw [ofEdge, dite_eq_right h]
    exact one_mem _

theorem Farey.ofEdge_top (h : Farey x y) : ofEdge x y ⊤ = x := (ofEdge_spec h).2.1
theorem Farey.ofEdge_zero (h : Farey x y) : ofEdge x y 0 = y := (ofEdge_spec h).2.2

theorem modular.ofEdge_eq (h : γ ∈ modular) : ofEdge (γ ⊤) (γ 0) = γ :=
  modular.ext (ofEdge_mem _ _) h farey_base.ne (farey_base.map h).ofEdge_top (farey_base.map h).ofEdge_zero

theorem modular.ofEdge_apply (h : γ ∈ modular) (e : Farey x y) : ofEdge (γ x) (γ y) = γ * ofEdge x y := by
  simpa only [Perm.mul_apply, e.ofEdge_top, e.ofEdge_zero] using modular.ofEdge_eq (mul_mem h (ofEdge_mem x y))

end MappingClasses
