import MappingClasses.Closed.Pushing.Birman

/-!
# The walls of a curve

The powers of a push move the circle from one end of its wall to the other, as those of a hyperbolic isometry do. It
follows that every interval of the circle contains both ends of some wall of any given curve.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable {T : Triangulation} [T.IsClosed] {a b : Chord} {g p : Perm T.Circle} {u v x y z : T.Circle}

namespace Circle

@[simp] theorem rev_inj : x.rev = y.rev ↔ x = y := (Function.Involutive.injective rev_rev).eq_iff

theorem rev_eq_iff : x.rev = y ↔ x = y.rev := Function.Involutive.eq_iff rev_rev

theorem nested_apply_iff (hg : g ∈ T.mod) : (g x).Nested (g y) ↔ x.Nested y := by
  simp only [Nested, rev_apply hg, (preservesOrder_of_mem_mod hg).ccw_iff]

theorem transverse_apply_iff (hg : g ∈ T.mod) : (g x).Transverse (g y) ↔ x.Transverse y := by
  simp only [Transverse, rev_apply hg, (preservesOrder_of_mem_mod hg).linked_iff]

theorem facing_rev : x.Facing y.rev ↔ x.Nested y := by rw [Facing, Nested, rev_rev]

theorem nested_rev : x.Nested y.rev ↔ x.Facing y := by rw [← facing_rev, rev_rev]

omit [T.IsClosed] in
theorem Nested.trans (h : x.Nested y) (h' : y.Nested z) : x.Nested z := by by_picture [h, h']

/-! ## The powers of a push -/

@[simp] theorem zpow_push_apply_self (x : T.Circle) (k : ℤ) : (x.push ^ k) x = x :=
  Perm.zpow_apply_eq_self_of_apply_eq_self x.push_apply_self k

@[simp] theorem zpow_push_apply_rev (x : T.Circle) (k : ℤ) : (x.push ^ k) x.rev = x.rev :=
  Perm.zpow_apply_eq_self_of_apply_eq_self x.push_apply_rev k

theorem ccw_zpow_push_iff (k : ℤ) : Ccw x ((x.push ^ k) y) ((x.push ^ k) z) ↔ Ccw x y z := by
  rw [← (preservesOrder_of_mem_mod (zpow_mem x.push_mem_mod k)).ccw_iff (x := x) (y := y), zpow_push_apply_self]

theorem zpow_push_mem_side (k : ℤ) : (x.push ^ k) y ∈ x.side ↔ y ∈ x.side := by
  rw [← apply_mem_side (zpow_mem x.push_mem_mod k) (y := y), zpow_push_apply_self]

/-- An orbit on the left of `x` approaches it monotonically. -/
theorem ccw_zpow_push_lt_iff (hy : y ∈ x.side) {i j : ℤ} : Ccw x ((x.push ^ j) y) ((x.push ^ i) y) ↔ i < j := by
  have step (i : ℤ) : Ccw x ((x.push ^ (i + 1)) y) ((x.push ^ i) y) := by
    rw [zpow_add_one, Perm.mul_apply, ccw_zpow_push_iff]
    exact ccw_push hy
  have mono {i j : ℤ} (lt : i < j) : Ccw x ((x.push ^ j) y) ((x.push ^ i) y) :=
    Int.leInduction (step i) (fun j _ => (step j).trans) j lt
  refine ⟨fun h => ?_, mono⟩
  obtain lt | rfl | lt := lt_trichotomy i j
  exacts [lt, absurd rfl h.ne₂₃, absurd h (mono lt).asymm]

/-- A power of a push fixes only the two ends of its wall. -/
theorem eq_of_zpow_push_apply_eq {k : ℤ} (ne : k ≠ 0) (fixed : (x.push ^ k) y = y) : y = x ∨ y = x.rev := by
  have left {x : T.Circle} {k : ℤ} (ne : k ≠ 0) (fixed : (x.push ^ k) y = y) : y ∉ x.side := fun side => by
    obtain lt | lt := ne.lt_or_gt <;> simpa [fixed] using (ccw_zpow_push_lt_iff side).2 lt
  by_contra! other
  exact (mem_side_or other.1 other.2).elim (left ne fixed) (left (neg_ne_zero.2 ne) (by simpa [push_rev]))

theorem zpow_push_eq_one {k : ℤ} (eq : x.push ^ k = 1) : k = 0 := by_contra fun ne =>
  let ⟨y, (side : Ccw x y x.rev)⟩ := x.side_nonempty
  (eq_of_zpow_push_apply_eq (x := x) ne (by rw [eq]; rfl)).elim side.ne₁₂.symm side.ne₂₃

theorem ccw_pow_push_right (hy : Ccw x x.rev y) (hz : Ccw x x.rev z) {n : ℕ}
    (large : T.arcInter y.chord z.chord + 3 ≤ n) :
    Ccw x z ((x.push ^ n) y) := by
  have back := ccw_pow_push (mem_side_rev.2 hz) (mem_side_rev.2 hy) large
  have : Ccw x ((x.rev.push ^ n) z) y := by by_picture [hy, back]
  simpa [push_rev] using (ccw_zpow_push_iff n).2 this

/-- Every point but the other end of the wall tends to `x`. -/
theorem eventually_ccw_pow_push (near : Ccw u x v) (ne : y ≠ x.rev) :
    ∀ᶠ n : ℕ in Filter.atTop, Ccw u ((x.push ^ n) y) v := by
  rw [Filter.eventually_atTop]
  obtain rfl | ne' := eq_or_ne y x
  · exact ⟨0, fun n _ => by rwa [← zpow_natCast, zpow_push_apply_self]⟩
  rcases mem_side_or ne' ne with left | right
  · refine ⟨T.arcInter v.chord y.chord + 3, fun n large => ?_⟩
    have stays : Ccw x ((x.push ^ n) y) x.rev := zpow_natCast x.push n ▸ (zpow_push_mem_side n).2 left
    by_picture [near, stays, fun h : Ccw x v x.rev => ccw_pow_push left h large]
  · refine ⟨T.arcInter y.chord u.chord + 3, fun n large => ?_⟩
    rw [mem_side_rev] at right
    have stays := (ccw_zpow_push_iff n).2 right
    rw [zpow_push_apply_rev, zpow_natCast] at stays
    by_picture [near, stays, fun h : Ccw x x.rev u => ccw_pow_push_right right h large]

/-- The interval from `x.push y` to `y` meets every orbit on the left of `x`. -/
theorem exists_zpow_push_between (hy : y ∈ x.side) (hz : z ∈ x.side) :
    ∃ k : ℤ, Ccw x (x.push y) ((x.push ^ k) z) ∧ ¬ Ccw x y ((x.push ^ k) z) := by
  obtain ⟨m, far⟩ := exists_ccw_pow_push hy hz
  obtain ⟨n, near⟩ := exists_ccw_pow_push hz hy
  by_contra! never
  have all (i : ℕ) : Ccw x y ((x.push ^ ((i : ℤ) - m)) z) := by
    induction i with
    | zero => simpa using (ccw_zpow_push_iff (-m)).2 far
    | succ i ih =>
      refine never _ ?_
      rw [show ((i + 1 : ℕ) : ℤ) - m = 1 + (i - m) by omega, zpow_one_add]
      simpa using (ccw_zpow_push_iff 1).2 ih
  exact near.asymm (by simpa using all (n + m))

/-! ## The walls of one curve -/

theorem self_mem_walls (x : T.Circle) : x ∈ x.walls := ⟨1, one_mem _, .inl rfl⟩

theorem rev_mem_walls (h : y ∈ x.walls) : y.rev ∈ x.walls := by
  obtain ⟨p, hp, rfl | rfl⟩ := h <;> exact ⟨p, hp, by simp [rev_apply (pi_le_mod hp)]⟩

theorem apply_mem_walls (hp : p ∈ T.pi) (h : y ∈ x.walls) : p y ∈ x.walls :=
  let ⟨q, hq, eq⟩ := h
  ⟨p * q, mul_mem hp hq, eq.imp (congrArg p) (congrArg p)⟩

theorem mem_walls_symm (h : y ∈ x.walls) : x ∈ y.walls := by
  obtain ⟨p, hp, rfl | rfl⟩ := h <;> exact ⟨p⁻¹, inv_mem hp, by simp [rev_apply (pi_le_mod hp)]⟩

theorem walls_eq (h : y ∈ x.walls) : y.walls = x.walls := by
  have sub {x y : T.Circle} (h : y ∈ x.walls) : y.walls ⊆ x.walls := by
    rintro _ ⟨p, hp, rfl | rfl⟩
    exacts [apply_mem_walls hp h, apply_mem_walls hp (rev_mem_walls h)]
  exact Set.Subset.antisymm (sub h) (sub (mem_walls_symm h))

theorem apply_mem_walls_apply (hg : g ∈ T.mod) : g y ∈ (g x).walls ↔ y ∈ x.walls := by
  have map {g : Perm T.Circle} {x y : T.Circle} (hg : g ∈ T.mod) : y ∈ x.walls → g y ∈ (g x).walls := fun ⟨p, hp, eq⟩ =>
    ⟨_, conj_mem_pi hg hp, by simpa [rev_apply hg]⟩
  exact ⟨fun h => by simpa using map (inv_mem hg) h, map hg⟩

/-- Between any two points there is a third. -/
theorem exists_ccw (ne : u ≠ v) : ∃ z, Ccw u z v := by
  by_cases left : Ccw u v u.rev
  · exact ⟨_, ccw_push left⟩
  obtain ⟨z, (side : Ccw u z u.rev)⟩ := u.side_nonempty
  exact ⟨z, by by_picture [side, left, ne]⟩

/-- Every interval contains a wall of any given curve. -/
theorem exists_apply_inside (x : T.Circle) (ne : u ≠ v) : ∃ p ∈ T.pi, Ccw u (p x) v ∧ Ccw u (p x.rev) v := by
  obtain ⟨z, inside, ne₁, ne₂⟩ : ∃ z, Ccw u z v ∧ x.rev ≠ z ∧ x ≠ z := by
    obtain ⟨z₁, h₁⟩ := exists_ccw ne
    obtain ⟨z₂, h₂⟩ := exists_ccw h₁.ne₁₂
    obtain ⟨z₃, h₃⟩ := exists_ccw h₂.ne₁₂
    by_contra none
    rw [not_exists] at none
    by_picture [h₁, h₂, h₃, none z₁, none z₂, none z₃]
  obtain ⟨n, both⟩ := ((eventually_ccw_pow_push inside (mt rev_eq_iff.2 ne₁)).and
    (eventually_ccw_pow_push inside (mt rev_inj.1 ne₂))).exists
  exact ⟨_, pow_mem z.push_mem_pi n, both⟩

end Circle

theorem walls_wall (a : Chord) : (T.wall a).walls = (T.point a).walls :=
  Circle.walls_eq (Circle.apply_mem_walls (push_mem_pi (T.position_mem _)) (Circle.self_mem_walls _))

/-- The walls of a curve are those of the lifts of an arc that closes up to it. -/
theorem IsArc.mem_walls_wall (ha : T.IsArc a) : y ∈ (T.wall a).walls ↔ ∃ b ∈ T.arcs {a}, T.wall b = y := by
  constructor
  · rintro ⟨p, hp, eq⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_pi_iff.1 hp
    rw [← ha.wall_swap, ← wall_deck_smul hγ, ← wall_deck_smul hγ] at eq
    rcases eq with rfl | rfl
    exacts [⟨_, ⟨a, rfl, .inl (sameArc_smul hγ _)⟩, rfl⟩, ⟨_, ⟨a, rfl, .inr (sameArc_smul hγ _)⟩, rfl⟩]
  · rintro ⟨b, ⟨_, rfl, same | same⟩, rfl⟩ <;> obtain ⟨γ, hγ, rfl⟩ := sameArc_iff.1 same <;>
      exact ⟨_, push_mem_pi hγ, by simp only [wall_deck_smul hγ, ha.wall_swap, true_or, or_true]⟩

end Triangulation

end MappingClasses
