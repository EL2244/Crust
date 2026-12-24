import MappingClasses.Closed.Words.Views

/-!
# A wall just before a point

The median tile of three points does not change when one of them, `z`, moves a little, but how little? We find two
points on opposite sides of the wall `z` that are *neighbours*, in the sense that they are ends of one wall of `ℓ`, or
of two walls that an edge joins. We push them along `z` until they cut off `z` from the other two points. No side of the
median passes between them, so it has no corner between `z` and the earlier neighbour.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

open Triangulation

/-- The points `x` and `y` are the ends of one wall, or are ends of the walls through the two cusps of an edge. In the
second case the wall of `x` lies wholly in the set `S`. -/
private def Neighbours (T : Triangulation) (ℓ : Chord) (S : Set T.Circle) (x y : T.Circle) : Prop :=
  ∃ v v', T.EndAt ℓ v x ∧ T.EndAt ℓ v' y ∧ (v = v' ∨ Farey v v' ∧ x.rev ∈ S)

/-- Bisection along two rays finds neighbours on opposite sides of the wall `z`. -/
private theorem canFind_neighbours : CanFind
    (fun ((T, ℓ, z) : Triangulation × Chord × Chord) =>
      T.IsClosed ∧ T.IsArc ℓ ∧ T.IsArc z ∧ T.point z ∉ (T.point ℓ).walls)
    fun (T, ℓ, z) ((a, b) : Chord × Chord) => T.IsArc a ∧ T.IsArc b ∧ T.point a ∈ (T.point z).side ∧
      T.point b ∉ (T.point z).side ∧ Neighbours T ℓ (T.point z).side (T.point a) (T.point b) := by
  classical
  let Left (T : Triangulation) (z a : Chord) := Ccw (T.direction z) (T.direction a) (T.direction z.swap)
  refine ⟨fun (T, ℓ, z) =>
    let s := canFind_approach.run (T, ℓ, z, canFind_mem_side.run (T, z), z.swap)
    let c := Trail.change (fun t => Left T z (T.arcAt ℓ t) ∧ Left T z (T.arcAt ℓ t).swap) s
      (canFind_approach.run (T, ℓ, z.swap, canFind_mem_side.run (T, z.swap), z))
    let a := T.arcAt ℓ s
    let b := T.arcAt ℓ c.2
    if ¬ Left T z a then (a.swap, a) else if ¬ Left T z a.swap then (a, a.swap)
    else (T.arcAt ℓ c.1, if Left T z b then b.swap else b), by simp only [Left]; polytime, ?_⟩
  rintro ⟨T, ℓ, z⟩ ⟨closed, hℓ, hz, -⟩
  have test {a : Chord} (ha : T.IsArc a) : Left T z a ↔ T.point a ∈ (T.point z).side :=
    (ccw_direction hz ha hz.swap).trans (by rw [hz.point_swap]; rfl)
  have both (t : Trail) (ht : T.IsArc (⊤, t.1)) :
      (Left T z (T.arcAt ℓ t) ↔ T.site (T.tip t) (T.point ℓ) ∈ (T.point z).side) ∧
      (Left T z (T.arcAt ℓ t).swap ↔ (T.site (T.tip t) (T.point ℓ)).rev ∈ (T.point z).side) := by
    obtain ⟨arc, eq⟩ := hℓ.arcAt t ht
    simp only [test arc, test arc.swap, arc.point_swap, eq, and_self]
  obtain ⟨hs, x, hx, left⟩ := hℓ.approach_side hz
  obtain ⟨ht, y, hy, right⟩ := hℓ.approach_side hz.swap
  rw [hz.point_swap, Circle.mem_side_rev] at right
  have change := changesAt (g := fun t => Left T z (T.arcAt ℓ t) ∧ Left T z (T.arcAt ℓ t).swap)
    (fun v => T.site v (T.point ℓ) ∈ (T.point z).side ∧ (T.site v (T.point ℓ)).rev ∈ (T.point z).side)
    (fun t ht => and_congr (both t ht).1 (both t ht).2) hs ht
  rw [Prod.swap_swap] at change
  dsimp only
  generalize Trail.change _ _ _ = c at change
  generalize canFind_approach.run (T, ℓ, z, _) = s at *
  obtain ⟨arc, eq⟩ := hℓ.arcAt s hs
  have eq' := arc.point_swap.trans (congrArg _ eq)
  by_cases first : Left T z (T.arcAt ℓ s)
  swap
  · rw [ite_eq_left first]
    rw [(both s hs).1] at first
    obtain rfl := hx.resolve_left fun h => first (h ▸ left)
    exact ⟨arc.swap, arc, eq' ▸ left, eq ▸ first, _, _, .inr eq', .inl eq, .inl rfl⟩
  rw [ite_eq_right (not_not.2 first)]
  rw [(both s hs).1] at first
  by_cases second : Left T z (T.arcAt ℓ s).swap
  swap
  · rw [ite_eq_left second]
    exact ⟨arc, arc.swap, eq ▸ first, (test arc.swap).not.1 second, _, _, .inl eq, .inr eq', .inl rfl⟩
  rw [ite_eq_right (not_not.2 second)]
  obtain ⟨h₁, h₂, edge, before, after⟩ := change ⟨first, (both s hs).2.1 second⟩ fun h => by
    obtain rfl | rfl := hy
    exacts [right.asymm h.1, right.asymm h.2]
  obtain ⟨ha, ea⟩ := hℓ.arcAt _ h₁
  obtain ⟨hb, eb⟩ := hℓ.arcAt _ h₂
  by_cases side : Left T z (T.arcAt ℓ c.2)
  · rw [ite_eq_left side]
    replace eb := hb.point_swap.trans (congrArg _ eb)
    exact ⟨ha, hb.swap, ea ▸ before.1, fun h => after ⟨(both _ h₂).1.1 side, eb ▸ h⟩, _, _, .inl ea, .inr eb,
      .inr ⟨edge, ea ▸ before.2⟩⟩
  · rw [ite_eq_right side]
    exact ⟨ha, hb, ea ▸ before.1, (test hb).not.1 side, _, _, .inl ea, .inl eb, .inr ⟨edge, ea ▸ before.2⟩⟩

/-- No side of a tile passes between two neighbours, unless it begins at the other end of the wall of `y`. -/
private theorem Neighbours.not_ccw {T : Triangulation} [T.IsClosed] {ℓ K : Chord} {p q : Cusp} {x y : T.Circle}
    (h : Neighbours T ℓ {t | Ccw (T.shade ℓ K q) t (T.shade ℓ K p)} x y) (hℓ : Farey ℓ.1 ℓ.2) (hK : Farey K.1 K.2)
    (edge : Farey p q) (side : Ccw (T.shade ℓ K q) x (T.shade ℓ K p)) (ne : y.rev ≠ T.shade ℓ K p) :
    ¬ Ccw (T.shade ℓ K p) y (T.shade ℓ K q) := by
  obtain ⟨v, v', hx, hy, near⟩ := h
  have own {a b : Cusp} (h : (T.shade ℓ K a).Covers (T.shade ℓ K b)) :=
    shade_eq_of_covers (q := b) hℓ hK h not_ccw_self_right
  have first := (T.isView hℓ hK v).covers hx
  have second := (T.isView hℓ hK v').covers hy
  by_cases same : T.shade ℓ K (T.view ℓ K v).1 = T.shade ℓ K (T.view ℓ K v').1
  · rw [same] at first
    generalize (T.view ℓ K v').1 = r at first second
    by_picture [side, @own r p, @own r q, (T.shade ℓ K r).rev_ne, first, second]
  obtain ⟨farey, side'⟩ := near.resolve_left fun eq => same (by rw [eq])
  obtain ⟨E, -, hE, room, room', site, site'⟩ := exists_edge_in_room hℓ hK farey same
  have left : Ccw (T.shade ℓ K q) (T.shade ℓ K E.1) (T.shade ℓ K p) := by
    obtain eq | eq := hx.eq_or (endAt_shade hℓ hE room site) <;> rwa [eq]
  have apart := T.not_linked_shade hℓ hK hE edge
  obtain eq | eq : T.shade ℓ K E.2 = y ∨ T.shade ℓ K E.2 = y.rev :=
    hy.eq_or (endAt_shade (E := (E.2, apex E.1 E.2)) hℓ hE.triangle.rotate.farey room' site')
  · by_picture [left, apart, eq]
  · by_picture [left, apart, eq, ne, Circle.rev_eq_iff.2 eq, @own E.2 p]

/-- One can reach a wall that ends just before `z`. If a side of a tile begins between `v` and `u`, and ends between `u`
and `z`, then this wall ends nearer to `z`. -/
theorem canFind_before : CanFind
    (fun ((T, ℓ, u, z, v) : Triangulation × Chord × Chord × Chord × Chord) => T.IsClosed ∧ Farey ℓ.1 ℓ.2 ∧ T.IsArc u ∧
      T.IsArc z ∧ T.IsArc v ∧ T.point z ∉ (T.point ℓ).walls ∧ Ccw (T.point u) (T.point z) (T.point v))
    fun (T, ℓ, u, z, v) (t : Trail) => T.IsArc (⊤, t.1) ∧ ∃ y, T.EndAt ℓ (T.tip t) y ∧
      ∀ (K : Chord) p q, Farey K.1 K.2 → Farey p q → Ccw (T.point v) (T.shade ℓ K p) (T.point u) →
        Ccw (T.point u) (T.shade ℓ K q) (T.point z) → Ccw (T.shade ℓ K q) y (T.point z) := by
  refine ⟨fun (T, ℓ, u, z, v) =>
    let N := canFind_neighbours.run (T, ℓ, z)
    let n := T.pushesBetween v N.1 + T.pushesBetween N.1 u + (T.pushesBetween v N.2 + T.pushesBetween N.2 u)
    let c := (canFind_pushPow.run (T, z, ⟨n⟩)).1 • N.2
    canFind_approach.run (T, ℓ, c, (canFind_pushPow.run (T, z, ⟨1⟩)).1 • c, z), by polytime, ?_⟩
  rintro ⟨T, ℓ, u, z, v⟩ ⟨closed, hℓ, hu, hz, hv, other, order⟩
  have spec := canFind_neighbours.spec (T, ℓ, z) ⟨closed, isArc_of_farey hℓ, hz, other⟩
  dsimp only
  generalize canFind_neighbours.run _ = N at spec
  obtain ⟨a, b⟩ := N
  obtain ⟨ha, hb, left, right, r, r', hx, hy, near⟩ := spec
  dsimp only
  generalize hn : T.pushesBetween v a + T.pushesBetween a u + (T.pushesBetween v b + T.pushesBetween b u) = n
  obtain ⟨lift, eq⟩ := canFind_pushPow.spec (T, z, ⟨n⟩) ⟨closed, hz⟩
  obtain ⟨lift', eq'⟩ := canFind_pushPow.spec (T, z, ⟨1⟩) ⟨closed, hz⟩
  have hc := hb.map lift
  have ec := act_point lift hb
  have ed := act_point lift' hc
  rw [eq] at ec
  rw [eq', zpow_one] at ed
  generalize (canFind_pushPow.run (T, z, ⟨n⟩)).1 • b = c at hc ec ed
  have ne {w : T.Circle} (hw : w ∈ (T.point ℓ).walls) : w ≠ T.point z ∧ w ≠ (T.point z).rev :=
    ⟨fun h => other (h ▸ hw), fun h => other (Circle.rev_eq_iff.2 h ▸ Circle.rev_mem_walls hw)⟩
  have power := zpow_mem (T.point z).push_mem_pi n
  have behind : Ccw (T.point z) (T.point z).rev (T.point c) := by
    have := (Circle.ccw_zpow_push_iff (x := T.point z) (y := (T.point z).rev) (z := T.point b) n).2
      (by by_picture [show ¬ Ccw _ _ _ from right, ne hy.mem_walls, (T.point z).rev_ne])
    rwa [Circle.zpow_push_apply_rev, ec] at this
  obtain ⟨arc, y, hy', between⟩ :=
    canFind_approach.spec (T, ℓ, c, _, z) ⟨closed, isArc_of_farey hℓ, hc, hc.map lift', hz,
    ed ▸ (Circle.ccw_push_right behind).rotate⟩
  refine ⟨arc, y, hy', fun K p q hK edge hp hq => ?_⟩
  -- After `n` pushes the left neighbour lies between `z` and `v`, and the right one, `c`, between `u` and `z`.
  have inside {w : T.Circle} (h : T.EndAt ℓ r w) (side : w ∈ (T.point z).side) :
      Ccw (T.shade ℓ K q) (((T.point z).push ^ n) w) (T.shade ℓ K p) := by
    by_picture [order, hp, hq,
      (Circle.ccw_pow_push_of_le (n := n) ha hu hv order (hx.eq_or h) (ne h.mem_walls).2 (by omega)).2.1 side]
  have within {w : T.Circle} (h : T.EndAt ℓ r' w) :=
    Circle.ccw_pow_push_of_le (n := n) hb hu hv order (hy.eq_or h) (ne h.mem_walls).2 (by omega)
  rw [zpow_natCast] at power ec
  obtain ⟨δ, hδ, pushes⟩ := mem_pi_iff.1 power
  have key := Neighbours.not_ccw (K := K) (p := p) (q := q) ⟨δ r, δ r', pushes ▸ hx.apply hδ, pushes ▸ hy.apply hδ,
    near.imp (congrArg δ) fun h =>
      ⟨h.1.map (deck_le_modular hδ), by rw [Circle.rev_apply (pi_le_mod power)]; exact inside hx.rev h.2⟩⟩
    (y := ((T.point z).push ^ n) (T.point b)) hℓ hK edge (inside hx left)
    (by rw [Circle.rev_apply (pi_le_mod power)]; by_picture [hp, (within hy.rev).1])
  have before : Ccw (T.point u) (T.point c) (T.point z) := by
    by_picture [order, ec, (within hy).1, (within hy).2.not.1 right, behind.ne₁₃]
  rw [ec] at key
  by_picture [order, hp, hq, before, key, between]

end MappingClasses
