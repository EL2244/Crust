import MappingClasses.Closed.Pushing.Regions
import MappingClasses.Closed.Pushing.Walls

/-!
# The tree of a curve on the closed surface

Walk from one lift of an arc to another. If we enter and leave a region through the same chain, we have only gone around
some punctures, and up to contractible loops we are back where we were. Otherwise each wall that we cross lies strictly
beyond the one before. So the walls of a curve are the edges of a tree, whose vertices are the regions of the arc up to
contractible loops. This is the tree of Bass and Serre.

We read off what one usually takes from hyperbolic geometry. The fundamental group acts faithfully, the walls of one
curve do not cross, the stabilizer of a wall is cyclic, and two curves cross finitely often.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable {T : Triangulation} [T.IsClosed] {a b c : Chord} {γ δ : Perm Cusp} {g p : Perm T.Circle} {x y z : T.Circle}

theorem wall_contractible_smul (hγ : γ ∈ T.contractible) (a : Chord) : T.wall (γ • a) = T.wall a := by
  rw [wall_deck_smul (contractible_le_deck hγ), push_of_mem_contractible hγ, Perm.one_apply]

theorem Bounds.eq_or_facing (h : T.Bounds a b) (ha : T.IsArc a) : T.wall b = T.wall a ∨ (T.wall a).Facing (T.wall b) :=
  (h.beside_eq_or_facing ha).imp_left ((h.isArc ha).wall_eq_of_beside_eq ha)

/-- Sides of a region that lie on the same wall belong to the same chain. -/
theorem Bounds.exists_zpow_smul (h : T.Bounds a b) (ha : T.IsArc a) (eq : T.wall b = T.wall a) :
    ∃ k : ℤ, b = T.beside a.swap ^ k • a :=
  (ha.swap.exists_zpow_smul_eq (h.isArc ha).swap
    (ha.lifted.isArcSystem.apart _ h.mem _ (self_mem_arcs a)).swap_left.swap_right
    ((h.beside_eq_or_facing ha).resolve_right fun facing => facing.1.ne₁₃ eq.symm)).imp fun _ => congrArg Prod.swap

variable (T) in
/-- The two lifts bound the same region, up to contractible loops. -/
private def Near (a b : Chord) : Prop := T.IsArc a ∧ ∃ γ ∈ T.contractible, T.Bounds a (γ • b)

namespace Near

omit [T.IsClosed] in
private theorem of_bounds (ha : T.IsArc a) (h : T.Bounds a b) : T.Near a b := ⟨ha, 1, one_mem _, h⟩

omit [T.IsClosed] in
private theorem symm (h : T.Near a b) : T.Near b a := by
  obtain ⟨ha, γ, hγ, h⟩ := h
  have mem := contractible_le_deck hγ
  exact ⟨(h.isArc ha).congr (sameArc_smul mem b).symm, γ⁻¹, inv_mem hγ,
    by simpa only [inv_smul_smul] using (h.smul ha (inv_mem mem)).symm⟩

omit [T.IsClosed] in
private theorem trans (h : T.Near a b) (h' : T.Near b c) : T.Near a c :=
  let ⟨⟨ha, γ, hγ, h⟩, hb, δ, hδ, h'⟩ := And.intro h h'
  ⟨ha, γ * δ, mul_mem hγ hδ, h.trans (h'.smul hb (contractible_le_deck hγ))⟩

private theorem eq_or_facing (h : T.Near a b) : T.wall b = T.wall a ∨ (T.wall a).Facing (T.wall b) :=
  let ⟨ha, _, hγ, h⟩ := h
  wall_contractible_smul hγ b ▸ h.eq_or_facing ha

/-- If the two lifts lie on one wall, the same holds on its other side. -/
private theorem swap (h : T.Near a b) (eq : T.wall b = T.wall a) : T.Near a.swap b.swap := by
  obtain ⟨ha, γ, hγ, h⟩ := h
  obtain ⟨k, eq⟩ := h.exists_zpow_smul ha ((wall_contractible_smul hγ b).trans eq)
  -- The two curves beside `a` differ by a peripheral loop.
  have step (k : ℤ) : T.Near (T.beside a.swap ^ k • a.swap) (T.beside a.swap ^ (k + 1) • a.swap) := by
    have mem := zpow_mem ha.swap.beside_mem k
    refine ⟨ha.swap.congr (sameArc_smul mem _), _,
      (IsLift.of_mem mem).conj_mem_contractible (inv_mem (T.loop_mem_contractible a.1)), ?_⟩
    have := (ha.swap.bounds_zpow_smul (-1)).smul ha.swap mem
    rw [Prod.swap_swap, zpow_neg_one, ← inv_mul_eq_of_eq_mul ha.beside_swap, smul_smul] at this
    rwa [smul_smul, zpow_add_one, mul_assoc, inv_mul_cancel_left, mul_assoc]
  have all (k : ℤ) : T.Near a.swap (T.beside a.swap ^ k • a.swap) := by
    induction k using Int.induction_on with
    | zero => exact of_bounds ha.swap (.refl _)
    | succ k ih => exact ih.trans (step k)
    | pred k ih => exact ih.trans (by simpa only [sub_add_cancel] using (step (-k - 1)).symm)
  exact (all k).trans ⟨(step k).1, γ, hγ, show T.Bounds (T.beside a.swap ^ k • a).swap (γ • b).swap from eq ▸ .refl _⟩

end Near

variable (T) in
/-- We cross the region on the left of `a`, and leave it across `b`, which lies on another wall. -/
private def Advances (a b : Chord) : Prop := T.Near a b.swap ∧ (T.wall a).Nested (T.wall b)

open Relation

omit [T.IsClosed] in
private theorem eq_or_nested (h : ReflTransGen T.Advances a c) : c = a ∨ (T.wall a).Nested (T.wall c) := by
  induction h with
  | refl => exact .inl rfl
  | tail _ step ih => exact .inr (ih.elim (· ▸ step.2) (·.trans step.2))

/-- Every lift can be reached without turning back. -/
private theorem exists_path (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) :
    ∃ s c t, (s = a ∨ s = a.swap) ∧ (t = b ∨ t = b.swap) ∧ ReflTransGen T.Advances s c ∧ T.Near c t ∧
      T.wall t = T.wall c := by
  let P (b : Chord) := ∃ s c t, (s = a ∨ s = a.swap) ∧ (t = b ∨ t = b.swap) ∧ ReflTransGen T.Advances s c ∧ T.Near c t ∧
    T.wall t = T.wall c
  have extend {s c b} (hs : s = a ∨ s = a.swap) (path : ReflTransGen T.Advances s c) (near : T.Near c b) : P b :=
    near.eq_or_facing.elim (⟨s, c, b, hs, .inl rfl, path, near, ·⟩) fun facing =>
      ⟨s, b.swap, b.swap, hs, .inr rfl, path.tail ⟨near, near.symm.1.wall_swap ▸ Circle.nested_rev.2 facing⟩,
        .of_bounds near.symm.1.swap (.refl _), rfl⟩
  refine ha.lifted.induction (P := P) (self_mem_arcs a) (extend (.inl rfl) .refl (.of_bounds ha (.refl a)))
    (fun _ _ ⟨s, c, t, hs, ht, rest⟩ => ⟨s, c, t, hs, ht.symm, rest⟩) ?_ hb
  rintro e he e' he' same ⟨s, c, t, hs, ht, path, near, eq⟩
  have next : T.Near e e' := .of_bounds (ha.of_mem_arcs he) (by constructor <;> rwa [arcs_singleton_eq he])
  rcases ht with rfl | rfl
  · exact extend hs path (near.trans next)
  have back := (near.swap eq).trans next
  cases path with
  | refl => exact extend (hs.symm.imp (congrArg Prod.swap) (congrArg Prod.swap)) .refl back
  | tail path step => exact extend hs path (step.1.trans back)

/-- The same, seen on the circle. -/
private theorem exists_path_walls (ha : T.IsArc a) (hy : y ∈ (T.wall a).walls) :
    ∃ c, (T.wall c = y ∨ T.wall c = y.rev) ∧
      (ReflTransGen T.Advances a c ∨ T.wall c = (T.wall a).rev ∨ (T.wall a).rev.Nested (T.wall c)) := by
  obtain ⟨b, hb, rfl⟩ := ha.mem_walls_wall.1 hy
  obtain ⟨s, c, t, hs, ht, path, -, eq⟩ := exists_path ha hb
  refine ⟨c, eq ▸ (ha.of_mem_arcs hb).wall_swap ▸ ht.imp (congrArg _) (congrArg _),
    hs.imp (fun eq : s = a => eq ▸ path) ?_⟩
  rintro rfl
  exact ha.wall_swap ▸ (eq_or_nested path).imp_left (congrArg _)

/-- Two lifts that lie on the same wall bound the same region, up to a contractible loop. -/
theorem IsArc.exists_bounds_of_wall_eq (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) (eq : T.wall b = T.wall a) :
    ∃ γ ∈ T.contractible, T.Bounds a (γ • b) := by
  obtain ⟨s, c, t, hs, ht, path, near, same⟩ := exists_path ha hb
  have swap := eq ▸ (ha.of_mem_arcs hb).wall_swap
  obtain rfl | nested := eq_or_nested path
  · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact near.2
    · exact absurd (swap ▸ same) (Circle.rev_ne _)
    · exact absurd (ha.wall_swap ▸ eq ▸ same).symm (Circle.rev_ne _)
    · exact (near.swap same).2
  · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      simp [← same, eq, swap, ha.wall_swap, Circle.Nested, not_ccw_self_left, not_ccw_self_outer] at nested

private theorem exists_path_of_nested (ha : T.IsArc a) (hy : y ∈ (T.wall a).walls) (nested : (T.wall a).Nested y) :
    ∃ c, ReflTransGen T.Advances a c ∧ T.wall c = y := by
  obtain ⟨c, eq, path | other⟩ := exists_path_walls ha hy
  · refine ⟨c, path, eq.resolve_right fun eq => ?_⟩
    have := (eq_or_nested path).imp_left (congrArg T.wall)
    rw [eq, Circle.nested_rev] at this
    by_picture [nested, this]
  · exfalso
    rcases eq with eq | eq <;> simp only [eq, Circle.Nested, Circle.rev_rev] at other <;> by_picture [nested, other]

/-- The walls of one curve do not cross. -/
theorem Circle.not_transverse_of_mem_walls (h : y ∈ x.walls) : ¬ x.Transverse y := by
  obtain ⟨c, eq, path⟩ := exists_path_walls x.isArc (y := y) (by rwa [wall_chord])
  have position := path.imp_left fun path => (eq_or_nested path).imp_left (congrArg T.wall)
  rcases eq with eq | eq <;> simp only [eq, wall_chord, Circle.Nested, Circle.rev_rev] at position <;>
    by_picture [position]

/-- A wall on the left of `a` lies on or beyond another side of the region of `a`. -/
theorem IsArc.exists_bounds_of_facing (ha : T.IsArc a) (hy : y ∈ (T.wall a).walls) (facing : (T.wall a).Facing y) :
    ∃ b, T.Bounds a b ∧ (T.wall a).Facing (T.wall b) ∧ (T.wall b = y ∨ y.Nested (T.wall b)) := by
  obtain ⟨c, path, eq⟩ := exists_path_of_nested ha (Circle.rev_mem_walls hy) (Circle.nested_rev.2 facing)
  obtain rfl | ⟨b, ⟨near, nested⟩, rest⟩ := path.cases_head
  · exact absurd eq facing.1.ne₁₂
  obtain ⟨γ, hγ, bounds⟩ := near.2
  have further := eq ▸ (eq_or_nested rest).imp_left (congrArg T.wall)
  refine ⟨_, bounds, ?_⟩
  rw [wall_contractible_smul hγ, show T.wall b.swap = _ from near.symm.1.swap.wall_swap]
  refine ⟨Circle.facing_rev.2 nested, further.imp (Circle.rev_eq_iff.2 ·.symm) ?_⟩
  simp only [Circle.Nested, Circle.rev_rev, Prod.swap_swap]
  by_picture []

/-- The walls that are adjacent to that of `a` are the walls of the other chains of its region. -/
theorem IsArc.adjacent_iff_bounds (ha : T.IsArc a) :
    (T.wall a).Adjacent y ↔ y ≠ T.wall a ∧ ∃ b, T.Bounds a b ∧ T.wall b = y := by
  have mem {b} (h : T.Bounds a b) : T.wall b ∈ (T.wall a).walls := ha.mem_walls_wall.2 ⟨b, h.mem, rfl⟩
  constructor
  · rintro ⟨hy, facing, none⟩
    obtain ⟨b, bounds, facing', beyond⟩ := ha.exists_bounds_of_facing hy facing
    exact ⟨facing.1.ne₁₃.symm, b, bounds, beyond.resolve_right fun nested =>
      none _ (Circle.rev_mem_walls (mem bounds)) ⟨Circle.nested_rev.2 facing', (Circle.facing_rev.2 nested).symm⟩⟩
  · rintro ⟨ne, b, bounds, rfl⟩
    refine ⟨mem bounds, (bounds.eq_or_facing ha).resolve_left ne, fun z hz ⟨nested, facing⟩ => ?_⟩
    obtain ⟨c, hc, -, beyond⟩ := ha.exists_bounds_of_facing (Circle.rev_mem_walls hz) (Circle.facing_rev.2 nested)
    rw [Circle.Nested, Circle.rev_rev] at beyond
    by_picture [facing, beyond, Circle.rev_eq_iff (x := T.wall c) (y := z),
      (hc.symm.trans bounds).eq_or_facing (hc.isArc ha)]

private theorem exists_mul_eq_zpow (hγ : γ ∈ T.deck) (fixed : T.push γ x = x) :
    ∃ δ ∈ T.contractible, ∃ k : ℤ, δ * γ = T.beside x.chord.swap ^ k ∧ T.push γ = x.push ^ (-k) := by
  have eq : T.wall (γ • x.chord) = T.wall x.chord := by rwa [wall_deck_smul hγ, wall_chord]
  obtain ⟨δ, hδ, bounds⟩ := x.isArc.exists_bounds_of_wall_eq ((sameArc_smul hγ _).mem_arcs (self_mem_arcs _)) eq
  obtain ⟨k, eq⟩ := bounds.exists_zpow_smul x.isArc ((wall_contractible_smul hδ _).trans eq)
  have mem := x.isArc.swap.beside_mem
  have eq : δ * γ = _ := deck_ext (mul_mem (contractible_le_deck hδ) hγ) (zpow_mem mem k) x.isArc.ne
    (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  refine ⟨δ, hδ, k, eq, ?_⟩
  simpa [push_mul (contractible_le_deck hδ) hγ, push_of_mem_contractible hδ, push_zpow mem,
    ← x.isArc.swap.push_wall_eq_beside, x.isArc.wall_swap, Circle.push_rev] using congrArg T.push eq

/-- **Fact 8.1(a).** The fundamental group of the closed surface injects into the classes of the punctured one. -/
theorem push_eq_one_iff (hγ : γ ∈ T.deck) : T.push γ = 1 ↔ γ ∈ T.contractible := by
  refine ⟨fun trivial => ?_, push_of_mem_contractible⟩
  obtain ⟨δ, hδ, k, eq, power⟩ := exists_mul_eq_zpow (x := default) hγ (by rw [trivial]; rfl)
  rw [neg_eq_zero.1 (Circle.zpow_push_eq_one (power.symm.trans trivial)), zpow_zero] at eq
  exact inv_eq_of_mul_eq_one_right eq ▸ inv_mem hδ

theorem push_eq_push_iff (hγ : γ ∈ T.deck) (hδ : δ ∈ T.deck) : T.push γ = T.push δ ↔ γ * δ⁻¹ ∈ T.contractible := by
  rw [← push_eq_one_iff (mul_mem hγ (inv_mem hδ)), push_mul hγ (inv_mem hδ), push_inv hδ, mul_inv_eq_one]

namespace Circle

/-- The stabilizer of a wall is generated by its push. -/
theorem exists_eq_zpow_push (hp : p ∈ T.pi) (fixed : p x = x) : ∃ k : ℤ, p = x.push ^ k := by
  obtain ⟨γ, hγ, rfl⟩ := mem_pi_iff.1 hp
  obtain ⟨-, -, k, -, eq⟩ := exists_mul_eq_zpow hγ fixed
  exact ⟨-k, eq⟩

/-- No deck transformation reverses a wall. -/
theorem apply_ne_rev (hp : p ∈ T.pi) (x : T.Circle) : p x ≠ x.rev := fun reverses => by
  obtain ⟨γ, hγ, rfl⟩ := mem_pi_iff.1 hp
  have arc := x.isArc.swap
  have eq : T.wall (γ • x.chord) = T.wall x.chord.swap := by rwa [wall_deck_smul hγ, x.isArc.wall_swap, wall_chord]
  obtain ⟨δ, hδ, bounds⟩ := arc.exists_bounds_of_wall_eq ⟨_, rfl, .inr (sameArc_smul hγ _)⟩ eq
  obtain ⟨k, eq⟩ := bounds.exists_zpow_smul arc ((wall_contractible_smul hδ _).trans eq)
  exact not_sameArc_swap x.isArc.ne (((sameArc_smul hγ _).trans (sameArc_smul (contractible_le_deck hδ) _)).trans
    (sameArc_iff.2 ⟨_, zpow_mem arc.swap.beside_mem k, eq.symm⟩).symm)

/-- Every wall on the left of `x` lies on or beyond a wall that is adjacent to `x`. -/
theorem exists_adjacent (h : y ∈ x.walls) (facing : x.Facing y) : ∃ z, x.Adjacent z ∧ (z = y ∨ y.Nested z) := by
  rw [← wall_chord x] at h facing ⊢
  obtain ⟨b, bounds, facing, beyond⟩ := x.isArc.exists_bounds_of_facing h facing
  exact ⟨_, x.isArc.adjacent_iff_bounds.2 ⟨facing.1.ne₁₃.symm, b, bounds, rfl⟩, beyond⟩

/-- Only finitely many walls of a curve lie between two of them. -/
theorem finite_nested (h : y ∈ x.walls) : {z ∈ x.walls | x.Nested z ∧ z.Nested y}.Finite := by
  by_cases nested : x.Nested y
  swap; · exact Set.finite_empty.subset fun z hz => nested (hz.2.1.trans hz.2.2)
  obtain ⟨c, path, rfl⟩ := exists_path_of_nested x.isArc (y := y) (by rwa [wall_chord]) (by rwa [wall_chord])
  clear h nested
  suffices T.wall c ∈ x.walls ∧ {z ∈ x.walls | x.Nested z ∧ z.Nested (T.wall c)}.Finite from this.2
  induction path with
  | refl => exact (wall_chord x).symm ▸
    ⟨x.self_mem_walls, Set.finite_empty.subset fun z hz => (hz.2.1.trans hz.2.2).1.ne₁₂ rfl⟩
  | @tail b c path step ih =>
    obtain ⟨hb, γ, hγ, bounds⟩ := id step.1
    have adjacent : (T.wall b).Adjacent (T.wall c).rev := hb.adjacent_iff_bounds.2
      ⟨step.2.1.ne₁₃.symm, _, bounds, (wall_contractible_smul hγ _).trans step.1.symm.1.swap.wall_swap⟩
    simp only [Adjacent, walls_eq ih.1, facing_rev] at adjacent
    refine ⟨by simpa using rev_mem_walls adjacent.1, (ih.2.insert (T.wall b)).subset fun z ⟨hz, low, high⟩ => ?_⟩
    refine Or.imp_right (⟨hz, low, ·⟩) (?_ : z = T.wall b ∨ z.Nested (T.wall b))
    have before := wall_chord x ▸ (eq_or_nested path).imp_left (congrArg T.wall)
    by_picture [high, step.2, not_transverse_of_mem_walls ((walls_eq ih.1).symm ▸ hz), adjacent.2.2 z hz,
      rev_inj (x := z) (y := T.wall b), low, before, rev_inj (x := x) (y := T.wall b)]

/-- Two curves cross finitely often. -/
theorem finite_transverse (x y : T.Circle) :
    ∃ s : Finset T.Circle, ∀ z ∈ y.walls, x.Transverse z → ∃ k : ℤ, (x.push ^ k) z ∈ s := by
  let Across (z : T.Circle) := z ∈ y.walls ∧ Ccw x z x.rev ∧ Ccw x x.rev z.rev
  have moved {z} (h : Across z) (k : ℤ) : Across ((x.push ^ k) z) :=
    ⟨apply_mem_walls (zpow_mem x.push_mem_pi k) h.1, (zpow_push_mem_side k).2 h.2.1,
      by simpa [rev_apply (zpow_mem x.push_mem_mod k)] using (ccw_zpow_push_iff k).2 h.2.2⟩
  have nested {u v} (hu : Across u) (hv : Across v) (ccw : Ccw x u v) : u.Nested v := by
    by_picture [hu.2, ccw, hv.2, rev_inj (x := u) (y := v), not_transverse_of_mem_walls ((walls_eq hu.1).symm ▸ hv.1)]
  obtain ⟨s, finite, meets⟩ : ∃ s : Set T.Circle, s.Finite ∧ ∀ z, Across z → ∃ k : ℤ, (x.push ^ k) z ∈ s := by
    by_cases! some : ∃ u, Across u
    swap; · exact ⟨∅, Set.finite_empty, fun z hz => (some z hz).elim⟩
    obtain ⟨u, hu⟩ := some
    have hv : Across (x.push u) := by simpa only [zpow_one] using moved hu 1
    refine ⟨_, (finite_nested ((walls_eq hv.1).symm ▸ hu.1)).insert u, fun z hz => ?_⟩
    obtain ⟨k, low, high⟩ := exists_zpow_push_between hu.2.1 hz.2.1
    have hw := moved hz k
    exact ⟨k, ((ccw_trichotomy hu.2.1.ne₁₂.symm hw.2.1.ne₁₂.symm).resolve_left high).imp .symm fun high =>
      ⟨(walls_eq hv.1).symm ▸ hw.1, nested hv hw low, nested hw hu high⟩⟩
  refine ⟨(finite.union (finite.image rev)).toFinset, fun z hz crosses => ?_⟩
  simp only [Set.Finite.mem_toFinset]
  rcases crosses with h | h
  · exact (meets z ⟨hz, h.1, h.2.rotate.rotate⟩).imp fun _ => .inl
  · exact (meets z.rev ⟨rev_mem_walls hz, h.1, by simpa using h.2.rotate.rotate⟩).imp fun k mem =>
      .inr ⟨_, mem, by rw [rev_apply (zpow_mem x.push_mem_mod k), rev_rev]⟩

end Circle

end Triangulation

end MappingClasses
