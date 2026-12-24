import MappingClasses.Closed.Words.Tame

/-!
# Searching along rays

A simple arc, repeated over and over, is a *ray* from the base point that ends at the corresponding point of the circle.
We follow it along the edges on its left, and call an initial part of this path a *trail*. We can push the puncture to
the tip of any trail, and we can go far enough to come as near to the end of the ray as any given arc. If a property of
cusps holds at the tip of one trail and fails at the tip of another, then bisection finds an edge along which it is
lost, and so a push to that edge.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- The cusps on the left of a chord, from one end to the other. -/
def pathCusp (a b : Cusp) (i : ℕ) : Cusp :=
  if i = 0 then a else if i ≤ weight a b then (crossedEdge a b (i - 1)).1 else b

@[polytime] theorem polyTime_pathCusp : PolyTime fun p : Cusp × Cusp × Binary ℕ => pathCusp p.1 p.2.1 p.2.2.val := by
  polytime

@[simp] theorem pathCusp_zero (a b : Cusp) : pathCusp a b 0 = a := rfl

@[simp] theorem pathCusp_last (a b : Cusp) : pathCusp a b (weight a b + 1) = b := by simp [pathCusp]

theorem pathCusp_succ (a b : Cusp) (i : ℕ) :
    pathCusp a b i = pathCusp a b (i + 1) ∨ Farey (pathCusp a b i) (pathCusp a b (i + 1)) := by
  by_cases short : a = b ∨ Farey a b
  · cases i <;> simp [pathCusp, weight_eq_zero_iff.2 short, short]
  obtain ⟨ne, long⟩ := not_or.1 short
  have length := weight_eq_length_chordTurns ne long
  obtain _ | i := i
  · exact .inr (by simpa [pathCusp, length, crossedEdge_eq ne] using (fareyTriangle_firstEdge ne).rotate.farey.symm)
  have side := (farey_crossedEdge ne i).triangle.rotate.rotate.farey.symm
  obtain lt | rfl | gt := lt_trichotomy i (chordTurns a b).toList.length
  · have next := crossedEdge_add ne i 1
    rw [List.drop_eq_getElem_cons lt, List.take_succ_cons, List.take_zero] at next
    simp only [pathCusp, length, i.succ_ne_zero, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, next]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    cases (chordTurns a b).toList[i]
    exacts [.inr side, .inl rfl]
  · have last := walkApex_chordTurns ne long
    rw [walkApex, ← List.take_length (l := (chordTurns a b).toList), ← crossedEdge_eq ne] at last
    exact .inr (by simpa [pathCusp, length, last] using side)
  · exact .inl (by simp [pathCusp, length, gt.not_ge, gt.not_gt, Nat.succ_le_iff])

/-- A trail is given by the end of a simple arc from `∞`, and a number of steps along its ray. -/
abbrev Trail : Type := Cusp × Binary ℕ

open Classical in
/-- Two consecutive places on the way from `s` back to the base point and on to `t`, between which `g` is lost. -/
def Trail.change (g : Trail → Prop) (s t : Trail) : Trail × Trail :=
  if g (t.1, ⟨0⟩) then
    let n := bisect (fun n => g (t.1, ⟨n⟩)) t.2.val
    ((t.1, ⟨n⟩), t.1, ⟨n + 1⟩)
  else
    let n := bisect (fun n => ¬ g (s.1, ⟨n⟩)) s.2.val
    ((s.1, ⟨n + 1⟩), s.1, ⟨n⟩)

@[ptime] theorem Trail.ptime_change {A : Type} {e : A → Tree} {g : A → Trail → Prop} {s t : A → Trail}
    (hg : PDec (ext e fun _ => Trail) fun p => g p.1 p.2) (hs : PTime e s) (ht : PTime e t) :
    PTime e fun a => change (g a) (s a) (t a) := by
  unfold change
  polytime

namespace Triangulation

variable (T : Triangulation)

/-- The cusp at which a trail ends. -/
def tip (t : Trail) : Cusp :=
  modularPow (T.carryCusp ⊤ t.1).1 (t.2.val / (weight ⊤ t.1 + 1) : ℕ) (pathCusp ⊤ t.1 (t.2.val % (weight ⊤ t.1 + 1)))

@[polytime] theorem polyTime_tip : PolyTime fun p : Triangulation × Trail => p.1.tip p.2 := by polytime

/-- `y` is one of the two ends of the wall of `ℓ` that passes through the cusp `p`. -/
def EndAt (ℓ : Chord) (p : Cusp) (y : T.Circle) : Prop := y = T.site p (T.point ℓ) ∨ y = (T.site p (T.point ℓ)).rev

variable {T} [T.IsClosed] {ℓ X : Chord} {p q : Cusp} {w x y : T.Circle}

theorem tip_eq (j : ℕ) {i : ℕ} (le : i ≤ weight ⊤ q + 1) :
    T.tip (q, ⟨(weight ⊤ q + 1) * j + i⟩) = ((T.carryCusp ⊤ q).1 ^ j) (pathCusp ⊤ q i) := by
  simp only [tip, modularPow_eq (deck_le_modular (T.carryCusp_mem ⊤ q)), zpow_natCast, Nat.mul_add_mod,
    Nat.mul_add_div (Nat.add_one_pos _)]
  obtain rfl | lt := le.eq_or_lt
  · simp [pow_succ, carryCusp_apply_of_isClosed]
  · rw [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, add_zero]

theorem tip_zero (q : Cusp) : T.tip (q, ⟨0⟩) = ⊤ := by simpa using T.tip_eq (q := q) 0 (Nat.zero_le _)

theorem tip_succ (q : Cusp) (n : ℕ) :
    T.tip (q, ⟨n⟩) = T.tip (q, ⟨n + 1⟩) ∨ Farey (T.tip (q, ⟨n⟩)) (T.tip (q, ⟨n + 1⟩)) := by
  have lt := Nat.mod_lt n (weight ⊤ q).add_one_pos
  rw [← Nat.div_add_mod n (weight ⊤ q + 1), add_assoc, tip_eq _ lt.le, tip_eq _ lt]
  exact (pathCusp_succ ..).imp (congrArg _) (·.map (pow_mem (deck_le_modular (T.carryCusp_mem ⊤ q)) _))

/-- The property `G` of cusps is lost along the edge between the tips of two trails. -/
structure ChangesAt (T : Triangulation) (G : Cusp → Prop) (c : Trail × Trail) : Prop where
  left : T.IsArc (⊤, c.1.1)
  right : T.IsArc (⊤, c.2.1)
  farey : Farey (T.tip c.1) (T.tip c.2)
  before : G (T.tip c.1)
  after : ¬ G (T.tip c.2)

/-- Bisection along two trails finds an edge at which the property is lost. -/
theorem changesAt {g : Trail → Prop} (G : Cusp → Prop) {s t : Trail}
    (test : ∀ t : Trail, T.IsArc (⊤, t.1) → (g t ↔ G (T.tip t))) (hs : T.IsArc (⊤, s.1)) (ht : T.IsArc (⊤, t.1))
    (holds : G (T.tip s)) (fails : ¬ G (T.tip t)) : T.ChangesAt G (Trail.change g s t) := by
  have first (n : ℕ) := test (s.1, ⟨n⟩) hs
  have second (n : ℕ) := test (t.1, ⟨n⟩) ht
  unfold Trail.change
  split
  next base =>
    obtain ⟨-, before, after⟩ := bisect_spec (p := fun n => g (t.1, ⟨n⟩)) (N := t.2.val) base (mt (test t ht).1 fails)
    rw [second] at before after
    exact ⟨ht, ht, (tip_succ ..).resolve_left fun eq => after (eq ▸ before), before, after⟩
  next base =>
    rw [second, tip_zero, ← T.tip_zero s.1, ← first] at base
    obtain ⟨-, after, before⟩ :=
      bisect_spec (p := fun n => ¬ g (s.1, ⟨n⟩)) (N := s.2.val) base (not_not.2 ((test s hs).2 holds))
    rw [first] at before after
    exact ⟨hs, hs, ((tip_succ ..).resolve_left fun eq => before (eq ▸ after)).symm, not_not.1 before, after⟩

theorem EndAt.rev (h : T.EndAt ℓ p y) : T.EndAt ℓ p y.rev := by obtain rfl | rfl := h <;> simp [EndAt]

theorem EndAt.eq_or (h : T.EndAt ℓ p x) (h' : T.EndAt ℓ p y) : y = x ∨ y = x.rev := by
  obtain rfl | rfl := h <;> obtain rfl | rfl := h' <;> simp

theorem EndAt.apply {γ : Perm Cusp} (h : T.EndAt ℓ p y) (hγ : γ ∈ T.deck) : T.EndAt ℓ (γ p) (T.push γ y) := by
  rw [EndAt, site_apply hγ, Perm.mul_apply, Circle.rev_apply (pi_le_mod (push_mem_pi hγ))]
  exact Or.imp (congrArg _) (congrArg _) h

theorem EndAt.mem_walls (h : T.EndAt ℓ p y) : y ∈ (T.point ℓ).walls :=
  ⟨_, site_mem_pi p, h.imp_right (·.trans (Circle.rev_apply (pi_le_mod (site_mem_pi p)) _))⟩

theorem IsArc.endAt_anchor (hℓ : T.IsArc ℓ) (ne : X.1 ≠ X.2) : T.EndAt ℓ X.1 (T.anchor ℓ X) := by
  obtain ⟨D, hD, eq, room⟩ := hℓ.exists_door ne
  rw [hℓ.anchor_eq hD eq room, ← eq, EndAt, Circle.rev_apply (pi_le_mod (site_mem_pi _))]
  exact ((hℓ.mem_arcs_iff_point (hℓ.of_mem_arcs hD)).1 hD).imp (congrArg _) (congrArg _)

/-- Both ends of a wall lie on the same side of any other wall of the curve. -/
theorem EndAt.mem_side (h : T.EndAt ℓ p x) (h' : T.EndAt ℓ p y) (hw : w ∈ (T.point ℓ).walls) (side : x ∈ w.side) :
    y ∈ w.side := by
  obtain rfl | rfl := h.eq_or h'
  · exact side
  have apart := Circle.not_transverse_of_mem_walls ((Circle.walls_eq hw).symm ▸ h.mem_walls)
  show Ccw _ _ _
  by_picture [show Ccw _ _ _ from side, apart, Circle.rev_inj (x := x) (y := w), Circle.rev_eq_iff (x := x) (y := w)]

end Triangulation

open Triangulation

/-- One can push the puncture to the tip of a trail. -/
theorem canFind_drags_tip : CanFind (fun ((T, t) : Triangulation × Trail) => T.IsClosed ∧ T.IsArc (⊤, t.1))
    fun (T, t) (P : Lift) => T.Drags P ⊤ (T.tip t) := by
  refine ⟨fun (T, q, n) =>
    let i := n.val % (weight ⊤ q + 1)
    canFind_pushPow.run (T, (⊤, q), ⟨(n.val / (weight ⊤ q + 1) : ℕ)⟩) *
      if i = 0 then 1 else canFind_drags_crossedEdge.run (T, q, ⟨i - 1⟩), by polytime, ?_⟩
  rintro ⟨T, q, ⟨n⟩⟩ ⟨closed, arc⟩
  have lt := Nat.mod_lt n (weight ⊤ q).add_one_pos
  have hδ := T.carryCusp_mem ⊤ q
  simp only [tip, modularPow_eq (deck_le_modular hδ)]
  generalize n % _ = i, ((n / (weight ⊤ q + 1) : ℕ) : ℤ) = j at lt
  obtain ⟨lift, eq⟩ := canFind_pushPow.spec (T, (⊤, q), ⟨j⟩) ⟨closed, arc⟩
  have rest : T.Drags (if i = 0 then 1 else canFind_drags_crossedEdge.run (T, q, ⟨i - 1⟩)) ⊤ (pathCusp ⊤ q i) := by
    rw [pathCusp, ite_eq_left (Nat.le_of_lt_succ lt)]
    split
    exacts [.refl _, canFind_drags_crossedEdge.spec (T, q, ⟨i - 1⟩) ⟨closed, arc, show i - 1 < weight ⊤ q by omega⟩]
  refine ⟨lift.mul rest.isLift, (act_mul lift rest.isLift).trans ?_⟩
  simp [eq, rest.act_eq, site_apply (zpow_mem hδ j), push_zpow hδ,
    ← arc.push_wall hδ (carryCusp_apply_of_isClosed ..), wall_top]

/-- The arc that stands for the wall of `ℓ` through the tip of a trail. -/
def Triangulation.arcAt (T : Triangulation) (ℓ : Chord) (t : Trail) : Chord := (canFind_drags_tip.run (T, t)).1 • ℓ

theorem Triangulation.IsArc.arcAt {T : Triangulation} [T.IsClosed] {ℓ : Chord} (hℓ : T.IsArc ℓ) (t : Trail)
    (ht : T.IsArc (⊤, t.1)) : T.IsArc (T.arcAt ℓ t) ∧ T.point (T.arcAt ℓ t) = T.site (T.tip t) (T.point ℓ) := by
  obtain ⟨lift, eq⟩ := canFind_drags_tip.spec (T, t) ⟨inferInstance, ht⟩
  exact ⟨hℓ.map lift, by rw [Triangulation.arcAt, ← act_point lift hℓ, eq, site_top, inv_one, one_mul]⟩

/-- Enough pushes along `x` bring either end `y` of the arc `a` into any given interval around `x`, on its own side. -/
theorem Triangulation.Circle.ccw_pow_push_of_le {T : Triangulation} [T.IsClosed] {a u v : Chord} {x y : T.Circle}
    {n : ℕ} (ha : T.IsArc a) (hu : T.IsArc u) (hv : T.IsArc v) (order : Ccw (T.point u) x (T.point v))
    (either : y = T.point a ∨ y = (T.point a).rev) (ne : y ≠ x.rev)
    (large : T.pushesBetween v a + T.pushesBetween a u ≤ n) :
    Ccw (T.point u) ((x.push ^ n) y) (T.point v) ∧ (Ccw x y x.rev ↔ Ccw x ((x.push ^ n) y) (T.point v)) := by
  have same (c : Chord) : T.arcInter c y.chord = T.arcInter c (T.point a).chord := by
    obtain rfl | rfl := either
    exacts [rfl, (arcInter_congr (.refl c) (T.point a).isArc.swap.sameArc_point).symm.trans arcInter_swap_right]
  rw [pushesBetween_eq hv ha, pushesBetween_eq ha hu, T.arcInter_comm (T.point a).chord, ← same, ← same,
    T.arcInter_comm (T.point u).chord] at large
  generalize T.point u = u, T.point v = v at *
  have stays {a b : T.Circle} := (Circle.ccw_zpow_push_iff (x := x) (y := a) (z := b) n).2
  obtain rfl | side | side : y = x ∨ Ccw x y x.rev ∨ Ccw x x.rev y := by by_picture [ne, x.rev_ne]
  · rw [← zpow_natCast, Circle.zpow_push_apply_self]
    simpa using order
  · have := stays side
    rw [Circle.zpow_push_apply_rev, zpow_natCast] at this
    rw [iff_true_left side]
    by_picture [order, this, fun h : Ccw x v x.rev => Circle.ccw_pow_push (n := n) side h (by omega)]
  · have := stays side
    rw [Circle.zpow_push_apply_rev, zpow_natCast] at this
    rw [iff_false_left side.asymm]
    by_picture [order, this, fun h : Ccw x x.rev u => Circle.ccw_pow_push_right (n := n) side h (by omega)]

/-- One can follow the ray of `z` until a wall of `ℓ` ends between `u` and `v`. -/
theorem canFind_approach : CanFind
    (fun ((T, ℓ, u, z, v) : Triangulation × Chord × Chord × Chord × Chord) =>
      T.IsClosed ∧ T.IsArc ℓ ∧ T.IsArc u ∧ T.IsArc z ∧ T.IsArc v ∧ Ccw (T.point u) (T.point z) (T.point v))
    fun (T, ℓ, u, _, v) (t : Trail) =>
      T.IsArc (⊤, t.1) ∧ ∃ y, T.EndAt ℓ (T.tip t) y ∧ Ccw (T.point u) y (T.point v) := by
  refine ⟨fun (T, ℓ, u, z, v) =>
    (T.direction z, ⟨(weight ⊤ (T.direction z) + 1) * (T.pushesBetween v ℓ + T.pushesBetween ℓ u)⟩), by polytime, ?_⟩
  rintro ⟨T, ℓ, u, z, v⟩ ⟨closed, hℓ, hu, hz, hv, order⟩
  simp only [hz.direction_eq]
  obtain ⟨y, either, ne⟩ : ∃ y : T.Circle, (y = T.point ℓ ∨ y = (T.point ℓ).rev) ∧ y ≠ (T.point z).rev := by
    by_cases eq : T.point ℓ = (T.point z).rev
    exacts [⟨_, .inr rfl, eq ▸ Circle.rev_ne _⟩, ⟨_, .inl rfl, eq⟩]
  generalize hn : T.pushesBetween v ℓ + T.pushesBetween ℓ u = n
  have site : T.site (T.tip ((T.point z).1, ⟨(weight ⊤ (T.point z).1 + 1) * n⟩)) = (T.point z).push ^ n := by
    rw [← add_zero (_ * n), tip_eq n (Nat.zero_le _), pathCusp_zero, site_eq (pow_mem (T.carryCusp_mem ..) n) rfl,
      push_pow (T.carryCusp_mem ..), ← site_eq (T.carryCusp_mem ..) (carryCusp_apply_of_isClosed ..)]
    rfl
  refine ⟨(T.point z).isArc, ((T.point z).push ^ n) y, ?_, ?_⟩
  · rw [EndAt, Circle.rev_apply (pi_le_mod (site_mem_pi _)), site]
    exact either.imp (congrArg _) (congrArg _)
  · exact (Circle.ccw_pow_push_of_le hℓ hu hv order either ne hn.le).1

/-- In particular one can reach a wall of `ℓ` that ends on the left of the wall `b`. -/
theorem Triangulation.IsArc.approach_side {T : Triangulation} [T.IsClosed] {ℓ b : Chord} (hℓ : T.IsArc ℓ)
    (hb : T.IsArc b) :
    let t := canFind_approach.run (T, ℓ, b, canFind_mem_side.run (T, b), b.swap)
    T.IsArc (⊤, t.1) ∧ ∃ y, T.EndAt ℓ (T.tip t) y ∧ y ∈ (T.point b).side := by
  obtain ⟨arc, side⟩ := canFind_mem_side.spec (T, b) ⟨inferInstance, hb⟩
  rw [Circle.side, ← hb.point_swap] at side ⊢
  exact canFind_approach.spec (T, ℓ, b, _, b.swap) ⟨inferInstance, hℓ, hb, arc, hb.swap, side⟩

/-- Pushes are carried to pushes by a change of triangulation. -/
theorem Triangulation.Pushes.conj {T T' : Triangulation} [T.IsClosed] {P δ φ : Perm Cusp} (h : T.Pushes P δ)
    (hφ : IsLift T T' φ) (top : φ ⊤ = ⊤) : T'.Pushes (φ * P * φ⁻¹) (φ * δ * φ⁻¹) :=
  ⟨hφ.conj h.isLift, hφ.conj_mem h.mem, Equiv.ext <| hφ.circle.surjective.forall.2 fun x => by
    rw [← hφ.circle_act h.isLift, ← hφ.circle_push top h.mem, h.act_eq]⟩

/-- To find a push that puts the arc `a` in a given relation to `b`, we may suppose that `a` is an edge. -/
theorem canFind_push_of_edge (R : ∀ T : Triangulation, T.Circle → T.Circle → Prop)
    (natural : ∀ {T T' : Triangulation} [T.IsClosed] {φ} (hφ : IsLift T T' φ) x y,
      R T' (hφ.circle x) (hφ.circle y) ↔ R T x y)
    (search : CanFind (fun ((T, ℓ, b) : Triangulation × Chord × Chord) => T.IsClosed ∧ Farey ℓ.1 ℓ.2 ∧ T.IsArc b)
      fun (T, ℓ, b) (t : Trail) => (∃ p ∈ T.pi, R T (p (T.point ℓ)) (T.point b)) →
        T.IsArc (⊤, t.1) ∧ R T (T.site (T.tip t) (T.point ℓ)) (T.point b)) :
    CanFind (fun ((T, a, b) : Triangulation × Chord × Chord) => T.IsClosed ∧ T.IsArc a ∧ T.IsArc b)
      fun (T, a, b) ((P, δ) : Lift × Lift) => T.Pushes P.1 δ.1 ∧
        ((∃ p ∈ T.pi, R T (p (T.point a)) (T.point b)) → R T (T.act P.1 (T.point a)) (T.point b)) := by
  classical
  refine .bind (Q := fun (T, a, _) ((T', φ) : Triangulation × Lift) =>
    IsLift T T' φ.1 ∧ φ.1 ⊤ = ⊤ ∧ Farey (φ.1 a.1) (φ.1 a.2)) ⟨fun (T, a, _) =>
      let F := canFind_frame.run (T, [a])
      (F.1, F.1.carryCusp (F.2.1 ⊤) ⊤ * F.2), by polytime, ?_⟩
    ⟨fun ((_, a, b), T', φ) =>
      let t := search.run (T', φ.1 • a, φ.1 • b)
      if T'.IsArc (⊤, t.1)
        then (φ⁻¹ * canFind_drags_tip.run (T', t) * φ, φ⁻¹ * T'.carryCusp ⊤ (T'.tip t) * φ) else (1, 1),
      by polytime, ?_⟩
  · rintro ⟨T, a, b⟩ ⟨closed, ha, -⟩
    obtain ⟨hφ, edge⟩ := canFind_frame.spec (T, [a]) (by simpa using ha.isArcSystem)
    have := hφ.isClosed
    exact ⟨hφ.deck_mul (carryCusp_mem ..), carryCusp_apply_of_isClosed ..,
      (edge a (.head _)).map (deck_le_modular (carryCusp_mem ..))⟩
  rintro ⟨⟨T, a, b⟩, T', φ⟩ ⟨⟨closed, ha, hb⟩, hφ, top, edge⟩
  have closed' := hφ.isClosed
  have found (h : ∃ p ∈ T.pi, R T (p (T.point a)) (T.point b)) :=
    search.spec (T', φ.1 • a, φ.1 • b) ⟨closed', edge, hb.map hφ⟩ (by
    obtain ⟨p, hp, related⟩ := h
    obtain ⟨P, lift, -, rfl⟩ := mem_mod_iff.1 (pi_le_mod hp)
    rw [← natural hφ, hφ.circle_act lift, hφ.circle_point ha, hφ.circle_point hb] at related
    exact ⟨_, hφ.act_conj_mem_pi lift hp, related⟩)
  dsimp only
  generalize search.run _ = t at found
  by_cases arc : T'.IsArc (⊤, t.1)
  swap
  · rw [ite_eq_right arc]
    exact ⟨⟨.one T, one_mem _, by simp⟩, fun h => absurd (found h).1 arc⟩
  obtain ⟨lift, eq⟩ := canFind_drags_tip.spec (T', t) ⟨closed', arc⟩
  rw [site_top, inv_one, one_mul] at eq
  have pushes :=
    Pushes.conj ⟨lift, T'.carryCusp_mem .., eq.trans (site_eq (T'.carryCusp_mem ..) (carryCusp_apply_of_isClosed ..))⟩
    hφ.inv (Perm.inv_eq_iff_eq.2 top.symm)
  rw [inv_inv] at pushes
  rw [ite_eq_left arc]
  refine ⟨pushes, fun h => (natural hφ _ _).1 ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, hφ.circle_act pushes.isLift, hφ.circle_point ha, hφ.circle_point hb]
  simpa [mul_assoc, eq] using (found h).2

end MappingClasses
