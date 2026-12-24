import MappingClasses.Closed.Pushing.Tree

/-!
# Closed geodesics that miss an arc

The paper deduces (8.1) from the fact that the complement of an arc is the same on the punctured surface and on the
closed one. Here is that fact in terms of the two circles.

An axis that crosses no lift of the arc `a` lies in one of its regions. The sides of that region keep their order when
the puncture is filled in, so such axes cross on the closed surface if they cross on the punctured one. Conversely, a
wall that crosses no wall of `a` lies in a region of the closed surface, and so comes from a region of `a`.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable {T : Triangulation} {a b c e : Chord} {β γ δ : Perm Cusp} {z : Cusp}

/-! ## The region of an axis -/

/-- The axis of `γ` lies on the left of the chord `e`. -/
private def Towards (γ : Perm Cusp) (e : Chord) : Prop := ∃ z, Separates γ e.1 z ∧ Ccw e.1 e.2 z

private theorem Avoids.towards_iff (h : T.Avoids γ a) (hγ : IsHyperbolic γ) (he : e ∈ T.arcs {a})
    (far : Separates γ e.1 z) :
    Towards γ e ↔ Ccw e.1 e.2 z := by
  refine ⟨fun ⟨w, far', ccw⟩ => ?_, (⟨z, far, ·⟩)⟩
  have ends := h.iff he
  have unlinked : ¬ Linked e.1 e.2 z w := fun linked => by
    by_cases left : e.1 ∈ leftOf γ
    exacts [hγ.not_linked left (ends.1 left) (mt (iff_of_true left) far) (mt (iff_of_true left) far') linked,
      hγ.not_linked ((not_iff.1 far).1 left) ((not_iff.1 far').1 left) left (mt ends.2 left) linked.symm]
  by_picture [ccw, unlinked, show z ≠ e.1 from fun eq => far (by rw [eq]), show z ≠ e.2 from fun eq => far (eq ▸ ends)]

private theorem exists_separates (hγ : IsHyperbolic γ) (p : Cusp) : ∃ z, Separates γ p z := by
  by_cases left : p ∈ leftOf γ
  exacts [hγ.exists_right.imp fun _ h eq => h (eq.1 left), hγ.exists_left.imp fun _ h eq => left (eq.2 h)]

private theorem Avoids.towards_swap (h : T.Avoids γ a) (ha : T.IsArc a) (hγ : IsHyperbolic γ) (he : e ∈ T.arcs {a}) :
    Towards γ e.swap ↔ ¬ Towards γ e := by
  obtain ⟨z, far⟩ := exists_separates hγ e.1
  rw [h.towards_iff hγ he far, h.towards_iff hγ (swap_mem_arcs he) fun eq => far ((h.iff he).trans eq)]
  dsimp only [Prod.swap]
  by_picture [(ha.of_mem_arcs he).ne, show z ≠ e.1 from fun eq => far (by rw [eq]),
    show z ≠ e.2 from fun eq => far (eq ▸ h.iff he)]

private theorem Avoids.bounds_smul (h : T.Avoids γ a) (ha : T.IsArc a) (mem : γ ∈ T.deck) (hγ : IsHyperbolic γ)
    (hb : b ∈ T.arcs {a}) (inside : ∀ e ∈ T.arcs {a}, Towards γ e → OnLeft e b) : T.Bounds b (γ • b) := by
  have hc : γ • b ∈ _ := ha.lifted.apply_mem mem hb
  constructor <;> rw [arcs_singleton_eq hb]
  · exact hc
  refine (ha.lifted.sameRegion_or hb hc).resolve_right fun ⟨e, he, left, right⟩ => ?_
  refine (onLeft_swap (ha.lifted.ne he) (ha.lifted.ne hb)).1
    (inside _ (swap_mem_arcs he) ((h.towards_swap ha hγ he).2 ?_)) left
  rintro ⟨z, far, ccw⟩
  have side (p) : γ⁻¹ p ∈ leftOf γ ↔ p ∈ leftOf γ := zpow_neg_one γ ▸ hγ.zpow_apply_mem_leftOf (-1)
  have := inside (γ⁻¹ • e) (ha.lifted.apply_mem (inv_mem mem) he)
    ⟨γ⁻¹ z, by rwa [Separates, smul_chord, side, side], hγ.inv.preservesOrder ccw⟩
  exact right (by rwa [← onLeft_smul hγ.preservesOrder, smul_inv_smul] at this)

theorem Bounds.zpow_smul (h : T.Bounds b (γ • b)) (hb : T.IsArc b) (mem : γ ∈ T.deck) (k : ℤ) :
    T.Bounds b (γ ^ k • b) :=
  have keeps := zpow_mem (show γ ∈ hb.regionGroup b from ⟨mem, h.same⟩) k
  ⟨(sameArc_smul keeps.1 b).mem_arcs (self_mem_arcs b), keeps.2⟩

theorem Bounds.smul_side (h : T.Bounds b (γ • b)) (hb : T.IsArc b) (mem : γ ∈ T.deck) (hc : T.Bounds b c) :
    T.Bounds c (γ • c) :=
  (hc.symm.trans h).trans (hc.smul hb mem)

/-- A deck transformation that keeps a region has its axis there. -/
theorem Bounds.avoids (h : T.Bounds b (γ • b)) (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) (mem : γ ∈ T.deck)
    (hγ : IsHyperbolic γ) :
    T.Avoids γ a := by
  have orbit := h.zpow_smul (ha.of_mem_arcs hb) mem
  wlog right : b.1 ∉ leftOf γ generalizing γ
  · have back : T.Bounds b (γ⁻¹ • b) := zpow_neg_one γ ▸ orbit (-1)
    exact (this back (inv_mem mem) hγ.inv (back.zpow_smul (ha.of_mem_arcs hb) (inv_mem mem))
      (mt hγ.mem_leftOf_inv.1 right)).inv hγ.inv
  suffices ∀ e ∈ T.arcs {a}, e.1 ∈ leftOf γ → e.2 ∈ leftOf γ from
    avoids_iff_forall_mem_arcs.2 fun e he => ⟨this e he, this _ (swap_mem_arcs he)⟩
  refine fun e he left => by_contra fun crosses => ?_
  obtain ⟨k, ⟨low, high⟩, -⟩ := hγ.existsUnique_floor left right crosses
  have on := (((orbit (k + 1)).same.symm.trans (orbit (k - 1)).same) e ((arcs_singleton_eq hb).symm ▸ he)).1 (.inl high)
  simp only [OnLeft, smul_chord] at on
  by_picture [high.ne₁₂, low, (hγ.ccw_zpow_right left right).2 (sub_one_lt k), on]

variable [T.IsClosed] {p : Perm T.Circle} {x y : T.Circle}

private theorem Avoids.exists_inside (h : T.Avoids γ a) (ha : T.IsArc a) (hγ : IsHyperbolic γ) :
    ∃ b ∈ T.arcs {a}, ∀ e ∈ T.arcs {a}, Towards γ e → OnLeft e b := by
  have near (p) : ∃ e ∈ T.arcs {a}, Towards γ e ∧ (e.1 ∈ leftOf γ ↔ p ∈ leftOf γ) := by
    obtain ⟨q, he, -⟩ := ha.exists_sector (hγ.apply_ne p)
    by_cases towards : Towards γ (p, q)
    exacts [⟨_, he, towards, .rfl⟩, ⟨_, swap_mem_arcs he, (h.towards_swap ha hγ he).2 towards, (h.iff he).symm⟩]
  -- Start from lifts on opposite sides of the axis, and move one of them inwards for as long as possible.
  obtain ⟨c, hc, -⟩ := near ⊤
  obtain ⟨z, far⟩ := exists_separates hγ c.1
  obtain ⟨b, hb, -, side⟩ := near z
  induction n : chordsBetween (T.arcs {a}) c b using Nat.strong_induction_on generalizing b with | _ _ ih
  by_contra! none
  obtain ⟨e, he, towards, right⟩ := none b hb
  have side' := (not_not.1 fun far => right (.inl ((h.towards_iff hγ he far).1 towards))).trans side
  have left : OnLeft e c := .inl ((h.towards_iff hγ he fun eq => far (eq.symm.trans side')).1 towards)
  obtain ⟨b, hb, inside⟩ := ih _ (n ▸ (ha.lifted.chordsBetween_lt hc hb he left right).1) e he side' rfl
  obtain ⟨e, he, towards, right⟩ := none b hb
  exact right (inside e he towards)

/-- An axis that misses the arc lies in one of its regions. -/
theorem Avoids.exists_bounds (h : T.Avoids γ a) (ha : T.IsArc a) (mem : γ ∈ T.deck) (hγ : IsHyperbolic γ) :
    ∃ b ∈ T.arcs {a}, T.Bounds b (γ • b) :=
  let ⟨b, hb, inside⟩ := h.exists_inside ha hγ
  ⟨b, hb, h.bounds_smul ha mem hγ hb inside⟩

/-! ## From the punctured surface to the closed one -/

/-- A deck transformation that keeps a region runs along the chain of a given side, or moves the wall of that side. -/
theorem Bounds.eq_zpow_or_facing (h : T.Bounds b (γ • b)) (hb : T.IsArc b) (mem : γ ∈ T.deck) :
    (∃ k : ℤ, γ = T.beside b.swap ^ k) ∨ (T.wall b).Facing (T.push γ (T.wall b)) :=
  (h.eq_or_facing hb).imp (fun eq => (h.exists_zpow_smul hb eq).imp fun k eq =>
    deck_ext mem (zpow_mem hb.swap.beside_mem k) hb.ne (congrArg Prod.fst eq) (congrArg Prod.snd eq))
      (wall_deck_smul mem b ▸ ·)

/-- The fundamental group of a piece injects into that of the closed surface. -/
theorem Bounds.eq_of_push_eq (h : T.Bounds b (γ • b)) (h' : T.Bounds b (β • b)) (hb : T.IsArc b) (mγ : γ ∈ T.deck)
    (mβ : β ∈ T.deck) (eq : T.push γ = T.push β) : γ = β := by
  have mem := mul_mem (inv_mem mγ) mβ
  have keeps : T.Bounds b ((γ⁻¹ * β) • b) := by
    simpa only [mul_smul, inv_smul_smul] using (h.symm.trans h').smul (h.isArc hb) (inv_mem mγ)
  have one : T.push (γ⁻¹ * β) = 1 := by rw [push_mul (inv_mem mγ) mβ, push_inv mγ, eq, inv_mul_cancel]
  obtain ⟨k, power⟩ := (keeps.eq_zpow_or_facing hb mem).resolve_right fun facing => facing.1.ne₁₃ (by rw [one]; rfl)
  rw [power, push_zpow hb.swap.beside_mem, ← hb.swap.push_wall_eq_beside] at one
  rwa [Circle.zpow_push_eq_one one, zpow_zero, inv_mul_eq_one] at power

/-- A closed geodesic that misses an arc is not contractible on the closed surface. -/
theorem Avoids.notMem_contractible (h : T.Avoids γ a) (ha : T.IsArc a) (ne : ∀ p, γ p ≠ p) : γ ∉ T.contractible :=
  fun trivial => by
  have mem := contractible_le_deck trivial
  obtain ⟨b, hb, bounds⟩ := h.exists_bounds ha mem (isHyperbolic mem ne)
  have := bounds.eq_of_push_eq (β := 1) (.refl b) (ha.of_mem_arcs hb) mem (one_mem _)
    (by simp [push_of_mem_contractible trivial])
  exact ne ⊤ (by rw [this]; rfl)

/-- A side of a region lies on the same side of an axis in that region before and after the puncture is filled in. -/
private theorem Bounds.ccw_of_facing (h : T.Bounds b (γ • b)) (hb : T.IsArc b) (mem : γ ∈ T.deck) (hγ : IsHyperbolic γ)
    (eq : x.push = T.push γ) (facing : (T.wall b).Facing (T.push γ (T.wall b))) :
    (b.1 ∈ leftOf γ → Ccw x (T.wall b) x.rev) ∧ (b.1 ∉ leftOf γ → Ccw x x.rev (T.wall b)) := by
  have back : T.Bounds b (γ⁻¹ • b) := zpow_neg_one γ ▸ h.zpow_smul hb mem (-1)
  have left := fun ccw => back.not_ccw_wall h hb ccw
  have right := fun ccw => h.not_ccw_wall back hb ccw
  rw [wall_deck_smul mem, wall_deck_smul (inv_mem mem), push_inv mem, ← eq, ← Circle.push_rev] at left right
  rw [← eq] at facing
  rcases Circle.mem_side_or (x := x) (y := T.wall b) (fun eq => facing.1.ne₁₃ (by simp [eq]))
    (fun eq => facing.1.ne₁₃ (by simp [eq])) with side | side
  · refine ⟨fun _ => side, fun h => (right (hγ.mem_leftOf_inv.2 h).rotate ?_).elim⟩
    by_picture [Circle.ccw_push side, show Ccw x (T.wall b) (x.rev.push (T.wall b)) by
      simpa [Circle.push_rev] using (Circle.ccw_zpow_push_iff (-1)).2 (Circle.ccw_push side)]
  · rw [Circle.mem_side_rev] at side
    refine ⟨fun h => (left (Ccw.rotate h) ?_).elim, fun _ => side⟩
    by_picture [Circle.ccw_push_right side, show Ccw x (x.rev.push (T.wall b)) (T.wall b) by
      simpa [Circle.push_rev] using (Circle.ccw_zpow_push_iff (-1)).2 (Circle.ccw_push_right side)]

omit [T.IsClosed] in
/-- If two axes cross, then powers of the two transformations take any cusp into each of the four quadrants. -/
private theorem exists_quadrant (mγ : γ ∈ T.deck) (mβ : β ∈ T.deck) (hγ : IsHyperbolic γ) (hβ : IsHyperbolic β)
    (crosses : Crosses γ β) (z : Cusp) (P Q : Prop) :
    ∃ i j : ℤ, ((γ ^ i) ((β ^ j) z) ∈ leftOf γ ↔ P) ∧ ((γ ^ i) ((β ^ j) z) ∈ leftOf β ↔ Q) := by
  have reach {γ β} (crosses : Crosses β γ) (hβ : IsHyperbolic β) (mem : γ ∈ T.deck) (z : Cusp) (P : Prop) :
      ∃ k : ℤ, (γ ^ k) z ∈ leftOf β ↔ P := by
    obtain ⟨k, separates⟩ := crosses.exists_separates hβ mem z
    rw [← Perm.mul_apply _ γ, ← zpow_add_one, Separates] at separates
    by_cases first : (γ ^ k) z ∈ leftOf β ↔ P
    exacts [⟨k, first⟩, ⟨k + 1, (not_iff.1 separates).symm.trans (not_iff.1 first)⟩]
  obtain ⟨j, hj⟩ := reach crosses hγ mβ z P
  obtain ⟨i, hi⟩ := reach crosses.symm hβ mγ ((β ^ j) z) Q
  exact ⟨i, j, (hγ.zpow_apply_mem_leftOf i).trans hj, hi⟩

/-- An axis that crosses another one inside a region runs along no chain, so it moves the wall of every side. -/
private theorem Bounds.facing_of_crosses (keeps : T.Bounds c (γ • c)) (ha : T.IsArc a) (hc : c ∈ T.arcs {a})
    (mem : γ ∈ T.deck) (aβ : T.Avoids β a) (hβ : IsHyperbolic β) (crosses : Crosses β γ) :
    (T.wall c).Facing (T.push γ (T.wall c)) := by
  have arc := ha.of_mem_arcs hc
  refine (keeps.eq_zpow_or_facing arc mem).resolve_left ?_
  rintro ⟨k, rfl⟩
  have hα := arc.swap.isCurve_beside.isHyperbolic
  refine aβ.not_crosses ha hβ (ha.beside_mem_pushOffs (swap_mem_arcs hc)) ?_
  obtain ⟨n, crosses⟩ : ∃ n : ℕ, Crosses β (T.beside c.swap ^ n) := by
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg <;> exact ⟨n, by simpa [crosses_inv_right] using crosses⟩
  have pos : 0 < n := Nat.pos_of_ne_zero fun eq =>
    crosses.symm.apply_ne (pow_mem arc.swap.beside_mem n) ⊤ (by rw [eq]; rfl)
  rwa [hβ.crosses_iff (hα.pow pos), hα.leftOf_pow pos, ← hβ.crosses_iff hα] at crosses

/-- Axes that miss an arc and cross each other still cross on the closed surface. -/
theorem Avoids.transverse (aγ : T.Avoids γ a) (aβ : T.Avoids β a) (ha : T.IsArc a) (mγ : γ ∈ T.deck) (mβ : β ∈ T.deck)
    (crosses : Crosses γ β) (hx : x.push = T.push γ) (hy : y.push = T.push β) : x.Transverse y := by
  have hγ := isHyperbolic mγ (crosses.apply_ne mγ)
  have hβ := isHyperbolic mβ (crosses.symm.apply_ne mβ)
  obtain ⟨b, hb, inside⟩ := aγ.exists_inside ha hγ
  have arc := ha.of_mem_arcs hb
  have quadrant := exists_quadrant mγ mβ hγ hβ crosses b.1
  -- Both axes lie in the region of `b`.
  have kγ := aγ.bounds_smul ha mγ hγ hb inside
  have kβ := aβ.bounds_smul ha mβ hβ hb fun e he towards => inside e he <|
    let ⟨i, j, h₁, h₂⟩ := quadrant (e.1 ∉ leftOf γ) (e.1 ∉ leftOf β)
    ⟨_, fun eq => iff_not_self (eq.trans h₁), (aβ.towards_iff hβ he fun eq => iff_not_self (eq.trans h₂)).1 towards⟩
  -- That region has a side in each quadrant, and its wall lies on the corresponding sides of `x` and `y`.
  have wall (P Q : Prop) :
      ∃ w, ((P → Ccw x w x.rev) ∧ (¬ P → Ccw x x.rev w)) ∧ (Q → Ccw y w y.rev) ∧ (¬ Q → Ccw y y.rev w) := by
    obtain ⟨i, j, h₁, h₂⟩ := quadrant P Q
    have hc := (kγ.zpow_smul arc mγ i).trans ((kβ.zpow_smul arc mβ j).smul arc (zpow_mem mγ i))
    have cγ := kγ.smul_side arc mγ hc
    have cβ := kβ.smul_side arc mβ hc
    have mem := arcs_singleton_eq hb ▸ hc.mem
    rw [← h₁, ← h₂]
    exact ⟨_, cγ.ccw_of_facing (hc.isArc arc) mγ hγ hx (cγ.facing_of_crosses ha mem mγ aβ hβ crosses.symm),
      cβ.ccw_of_facing (hc.isArc arc) mβ hβ hy (cβ.facing_of_crosses ha mem mβ aγ hγ crosses)⟩
  obtain ⟨w₁, h₁, h₁'⟩ := wall True True
  obtain ⟨w₂, h₂, h₂'⟩ := wall True False
  obtain ⟨w₃, h₃, h₃'⟩ := wall False True
  obtain ⟨w₄, h₄, h₄'⟩ := wall False False
  by_picture [h₁.1 trivial, h₁'.1 trivial, h₂.1 trivial, h₂'.2 id, h₃.2 id, h₃'.1 trivial, h₄.2 id, h₄'.2 id]

/-- Every wall of a curve lies on or beyond a side of a given region. -/
theorem IsArc.exists_bounds_notMem_side (hb : T.IsArc b) (hy : y ∈ (T.wall b).walls) :
    ∃ c, T.Bounds b c ∧ ¬ Ccw (T.wall c) y (T.wall c).rev ∧ ¬ Ccw (T.wall c) y.rev (T.wall c).rev := by
  obtain behind | facing | nested : (¬ Ccw (T.wall b) y (T.wall b).rev ∧ ¬ Ccw (T.wall b) y.rev (T.wall b).rev) ∨
      (T.wall b).Facing y ∨ (T.wall b).Nested y := by
    by_picture [Circle.not_transverse_of_mem_walls hy, y.rev_ne, Circle.rev_inj (x := y) (y := T.wall b),
      Circle.rev_eq_iff (x := y) (y := T.wall b)]
  · exact ⟨b, .refl b, behind⟩
  · obtain ⟨c, hc, -, beyond⟩ := hb.exists_bounds_of_facing hy facing
    exact ⟨c, hc, by by_picture [beyond, Circle.rev_inj (x := y) (y := T.wall c)]⟩
  · obtain ⟨c, hc, -, beyond⟩ := hb.exists_bounds_of_facing (Circle.rev_mem_walls hy) (Circle.facing_rev.2 nested)
    rw [Circle.Nested, Circle.rev_rev] at beyond
    exact ⟨c, hc, by by_picture [beyond, Circle.rev_eq_iff (x := y) (y := T.wall c)]⟩

/-- An axis that misses an arc crosses none of its walls on the closed surface. -/
theorem Avoids.not_transverse (h : T.Avoids γ a) (ha : T.IsArc a) (mem : γ ∈ T.deck) (hγ : IsHyperbolic γ)
    (eq : x.push = T.push γ) (hy : y ∈ (T.wall a).walls) : ¬ x.Transverse y := by
  obtain ⟨b, hb, keeps⟩ := h.exists_bounds ha mem hγ
  have arc := ha.of_mem_arcs hb
  rw [← Circle.walls_eq (ha.mem_walls_wall.2 ⟨b, hb, rfl⟩)] at hy
  obtain ⟨c, hc, behind⟩ := arc.exists_bounds_notMem_side hy
  have image := (keeps.smul_side arc mem hc).eq_or_facing (hc.isArc arc)
  rw [wall_deck_smul mem, ← eq] at image
  generalize T.wall c = z at image behind
  rcases image with fixed | facing
  · by_picture [behind, Circle.eq_of_zpow_push_apply_eq (x := x) (y := z) one_ne_zero (by rwa [zpow_one]),
      Circle.rev_inj (x := z) (y := x), Circle.rev_eq_iff (x := z) (y := x)]
  have left {u} (fixed : x.push u = u) : Ccw z u z.rev := by
    have same : Ccw _ _ _ ↔ Ccw _ _ _ := Circle.apply_mem_side (x := z) (y := u) x.push_mem_mod
    by_picture [facing, fixed, same]
  by_picture [left x.push_apply_self, left x.push_apply_rev, behind]

/-! ## From the closed surface to the punctured one -/

/-- A wall that crosses no wall of a curve moves some wall of that curve to an adjacent one. We take the nearest. -/
theorem Circle.exists_adjacent_push (apart : ∀ z ∈ y.walls, ¬ x.Transverse z) (other : x ∉ y.walls)
    (facing : x.Facing y) :
    ∃ z ∈ y.walls, z.Adjacent (x.push z) := by
  have mod := x.push_mem_mod
  have moved {z} (facing : x.Facing z) : z.Facing (x.push z) := by
    have image := (facing_apply_iff mod).2 facing
    rw [push_apply_self] at image
    by_picture [facing, ccw_push facing.2, rev_apply mod z ▸ ccw_push (facing.1.trans facing.2), image,
      not_transverse_of_mem_walls (apply_mem_walls x.push_mem_pi z.self_mem_walls), apply_ne_rev x.push_mem_pi z]
  induction n : {z ∈ y.walls | y.Nested z ∧ x.Facing z}.ncard using Nat.strong_induction_on generalizing y with | _ _ ih
  have image := apply_mem_walls x.push_mem_pi y.self_mem_walls
  by_cases! nearer : ∃ z ∈ y.walls, y.Nested z ∧ x.Facing z
  · obtain ⟨z, hz, nested, facing'⟩ := nearer
    have finite : {z ∈ y.walls | y.Nested z ∧ x.Facing z}.Finite :=
      (finite_nested (rev_mem_walls image)).subset fun z ⟨hz, nested, facing⟩ =>
        ⟨hz, nested, nested_rev.2 (by by_picture [moved facing, (nested_apply_iff mod).2 nested])⟩
    rw [← walls_eq hz] at apart other ⊢
    refine ih _ (n ▸ Set.ncard_lt_ncard ?_ finite) apart other facing' rfl
    exact ⟨fun w hw => ⟨walls_eq hz ▸ hw.1, nested.trans hw.2.1, hw.2.2⟩, fun sub =>
      (sub ⟨hz, nested, facing'⟩).2.1.1.ne₁₂ rfl⟩
  refine ⟨y, y.self_mem_walls, image, moved facing, fun z hz ⟨nested, facing'⟩ => ?_⟩
  refine nearer _ (apply_mem_walls (inv_mem x.push_mem_pi) (rev_mem_walls hz))
    ((nested_apply_iff mod).1 (by simpa using nested_rev.2 facing'.symm)) ((facing_apply_iff mod).1 ?_)
  rw [push_apply_self, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, facing_rev]
  have image := (facing_apply_iff mod).2 facing
  rw [push_apply_self] at image
  by_picture [apart z hz, show x ≠ z from fun eq => other (eq ▸ hz),
    show x ≠ z.rev from fun eq => other (eq ▸ rev_mem_walls hz),
    rev_inj (x := x) (y := z), rev_eq_iff (x := x) (y := z), nearer z hz nested, facing, nested, image, facing']

/-- A deck transformation of the closed surface that keeps a region comes from that region of the punctured one. -/
theorem Bounds.exists_push_eq (h : T.Bounds b c) (hb : T.IsArc b) (hp : p ∈ T.pi) (eq : T.wall c = p (T.wall b)) :
    ∃ γ ∈ T.deck, T.push γ = p ∧ T.Bounds b (γ • b) := by
  obtain ⟨γ, hγ, rfl⟩ := mem_pi_iff.1 hp
  obtain ⟨δ, hδ, bounds⟩ := (h.isArc hb).exists_bounds_of_wall_eq ((sameArc_smul hγ b).mem_arcs h.symm.mem)
    ((wall_deck_smul hγ b).trans eq.symm)
  exact ⟨δ * γ, mul_mem (contractible_le_deck hδ) hγ,
    by rw [push_mul (contractible_le_deck hδ) hγ, push_of_mem_contractible hδ, one_mul], h.trans bounds⟩

end Triangulation

end MappingClasses
