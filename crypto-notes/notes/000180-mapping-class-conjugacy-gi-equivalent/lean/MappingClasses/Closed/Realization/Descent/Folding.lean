import Shared.Algebra.Groups.ReducedWords
import MappingClasses.Closed.Periodic.Branched.HalfTwists
import MappingClasses.Curves.Orbits

/-!
# A class that is trivial on an orbifold has finite order

Replace some punctures by cone points of order `p ≥ 2`. We show that a class has finite order if it acts trivially on
the fundamental group of this orbifold. This is the heart of the uniqueness half of the theorem of Birman and Hilden
(`Faithful`).

Let these punctures lie inside self-folded triangles, so that the loop around each crosses just one edge. A simple curve
never crosses the same edge twice in a row, so its word in the edges stays reduced even if every edge is given order
`p`. The images of a curve under the class therefore have bounded length, and every curve has a finite orbit.

In place of normal forms in a free product of cyclic groups, we use an action of that product. Crossing an edge turns a
dial with `p` positions, and writes the old and the new position, labelled with the edge, in front of a word in a free
group. What `p` crossings of one edge write cancels, and what different edges write does not.
-/

noncomputable section

namespace MappingClasses

namespace Orbifold.Descent

open Equiv Triangulation Branched

variable {Q : Triangulation} {p : ℕ} {γ δ Φ : Perm Cusp} {x y : Cusp} {E : Cusp × Cusp}

/-- A non-trivial loop around a cusp on the left of an axis cannot map the right side into itself, since the axis
crosses only finitely many edges at the cusp. -/
private theorem eq_one_of_subset (hγ : Q.IsCurve γ) (hδ : δ ∈ Q.deck) (fixed : δ x = x) (edge : Farey x y)
    (hx : x ∈ leftOf γ) (hy : y ∉ leftOf γ) (sub : ∀ z, δ z ∈ leftOf γ → z ∈ leftOf γ) : δ = 1 := by
  have axis := hγ.isHyperbolic
  have right (k : ℕ) : (δ ^ k) y ∉ leftOf γ := by
    induction k with
    | zero => exact hy
    | succ k ih => rw [pow_succ']; exact mt (sub _) ih
  obtain ⟨i, j, lt, same⟩ := (finite_farey_linked (γ⁻¹ x) (γ x)).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => (x, (δ ^ k) y)) fun k => by
      have one := axis.ccw_left hx (right k)
      have two : Ccw ((δ ^ k) y) x (γ⁻¹ x) := by simpa using axis.ccw_left (axis.inv_apply_mem_leftOf.2 hx) (right k)
      refine ⟨?_, show Linked (γ⁻¹ x) (γ x) x ((δ ^ k) y) by by_picture [one, two]⟩
      simpa only [Perm.pow_apply_eq_self_of_apply_eq_self fixed] using edge.map (deck_le_modular (pow_mem hδ k))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt lt
  refine eq_one_of_mem_deck hδ edge.ne fixed (apply_eq_of_pow_apply_eq hδ k.succ_pos ((δ ^ i).injective ?_))
  rw [← Perm.mul_apply, ← pow_add]
  exact (congrArg Prod.snd same).symm

/-- A simple curve does not go all the way around a puncture. -/
private theorem eq_one_of_cuts_off (hγ : Q.IsCurve γ) (hδ : δ ∈ Q.deck) (fixed : δ x = x) (edge : Farey x y)
    (hx : x ∈ leftOf γ) (hy : y ∉ leftOf γ) (hy' : δ y ∉ leftOf γ) : δ = 1 := by
  have moved {z : Cusp} := apply_mem_leftOf_conj (γ := γ) (x := z) (preservesOrder_of_mem hδ)
  obtain sub | sub := hγ.isHyperbolic.subset_total (hγ.conj (.of_mem hδ)).isHyperbolic (hγ.simple δ hδ) hx
    (fixed ▸ moved.2 hx) hy' (mt moved.1 hy)
  · exact eq_one_of_subset hγ hδ fixed edge hx hy fun z h => moved.1 (sub h)
  · exact inv_eq_one.1 (eq_one_of_subset hγ (inv_mem hδ) (Perm.inv_eq_iff_eq.2 fixed.symm) edge hx hy fun z h =>
      sub (by simpa using moved.2 h))

/-- An edge without its orientation. -/
private def name (Q : Triangulation) (e : Fin Q.size) : Fin Q.size := min e (Q.rev e)

private theorem name_rev (e : Fin Q.size) : name Q (Q.rev e) = name Q e := by rw [name, Q.rev_rev, min_comm, name]

/-- A simple curve never crosses the same edge twice in a row. -/
private theorem name_turnEdge_ne (hγ : Q.IsCurve γ) (edge : Farey x y) (hx : x ∈ leftOf γ) (hy : y ∉ leftOf γ)
    (t : Bool) (left : (turnEdge (x, y) t).1 ∈ leftOf γ) (right : (turnEdge (x, y) t).2 ∉ leftOf γ) :
    name Q (Q.under (turnEdge (x, y) t).1 (turnEdge (x, y) t).2) ≠ name Q (Q.under x y) := fun same => by
  have cases {e e' : Fin Q.size} (h : name Q e = name Q e') : e = e' ∨ Q.rev e = e' := by
    have := Q.rev_rev e
    have := Q.rev_rev e'
    simp only [name, _root_.min_def] at h
    grind
  have next := farey_turnEdge (E := (x, y)) edge t
  have triangle := edge.triangle
  obtain same | same := cases same
  · obtain ⟨δ, hδ, first, last⟩ := (Q.over_under edge).exists_deck (same ▸ Q.over_under next)
    have flip {z : Cusp} := hγ.isHyperbolic.mem_leftOf_inv (x := z)
    cases t
    · obtain rfl := eq_one_of_cuts_off hγ.inv hδ last edge.symm (flip.2 hy) (flip.1 · hx) (flip.1 · (first ▸ left))
      exact triangle.2.2.1.ne first.symm
    · obtain rfl := eq_one_of_cuts_off hγ hδ first edge hx hy (last ▸ right)
      exact triangle.2.1.ne last
  · rw [← under_rev next] at same
    cases t
    · exact Q.next_ne _ ((under_next triangle).symm.trans same)
    · exact Q.next_ne _ ((under_next triangle.rotate.rotate).symm.trans same.symm)

/-- A word, and a dial with `p` positions. -/
private abbrev Tape (Q : Triangulation) (p : ℕ) : Type := FreeGroup (Fin Q.size × ZMod p) × ZMod p

/-- Turn the dial by `a`, and write down its old and its new position. -/
private def write (e : Fin Q.size) (a : ZMod p) : Perm (Tape Q p) where
  toFun v := (.of (e, v.2 + a) * (FreeGroup.of (e, v.2))⁻¹ * v.1, v.2 + a)
  invFun v := (.of (e, v.2 + -a) * (FreeGroup.of (e, v.2))⁻¹ * v.1, v.2 + -a)
  left_inv v := by simp [mul_assoc]
  right_inv v := by simp [mul_assoc]

private theorem write_pow (e : Fin Q.size) (a : ZMod p) (n : ℕ) : write e a ^ n = write e ((n : ZMod p) * a) := by
  induction n with
  | zero => exact Equiv.ext fun v => by simp [write]
  | succ n ih => rw [pow_succ', ih]; exact Equiv.ext fun v => by simp [write, mul_assoc, add_mul, add_assoc]

/-- Crossing an edge turns the dial by one step, forwards or backwards according to the direction. -/
private def cross (Q : Triangulation) (p : ℕ) (e : Fin Q.size) : Perm (Tape Q p) :=
  write (name Q e) (if e < Q.rev e then 1 else -1)

private theorem isCocycle_cross : Q.IsCocycle (cross Q p) := fun e => by
  have inv (a : ZMod p) : (write (name Q e) a)⁻¹ = write (name Q e) (-a) := Equiv.ext fun _ => rfl
  rw [cross, cross, name_rev, Q.rev_rev, inv]
  obtain lt | lt := lt_or_gt_of_ne (Q.rev_ne e) <;> simp [lt, lt.not_gt]

/-- Along a simple curve, nothing that is written cancels. -/
private theorem exists_isReduced (two : 2 ≤ p) (hγ : Q.IsCurve γ) (w : List Bool) (edge : Farey E.1 E.2)
    (hx : E.1 ∈ leftOf γ) (hy : E.2 ∉ leftOf γ)
    (left : (walkEdge E w).1 ∈ leftOf γ) (right : (walkEdge E w).2 ∉ leftOf γ) :
    ∃ l s, ((Q.develop (cross Q p) E.1 E.2)⁻¹ * Q.develop (cross Q p) (walkEdge E w).1 (walkEdge E w).2) (1, 0) =
        (.mk l, s) ∧
      FreeGroup.IsReduced l ∧ w.length ≤ l.length ∧ ∀ a ∈ l.head?, a.1.1 ≠ name Q (Q.under E.1 E.2) := by
  induction w generalizing E with
  | nil => exact ⟨[], 0, by simp [FreeGroup.one_eq_mk], .nil, le_rfl, by simp⟩
  | cons t w ih =>
    obtain ⟨x, y⟩ := E
    have next := farey_turnEdge edge t
    have triangle : FareyTriangle x y (apex x y) := edge.triangle
    rw [walkEdge_cons] at left right ⊢
    obtain ⟨hx', hy'⟩ : (turnEdge (x, y) t).1 ∈ leftOf γ ∧ (turnEdge (x, y) t).2 ∉ leftOf γ := by
      have beyond := beyond_walkEdge next w
      have ne {a b : Cusp} (ha : a ∈ leftOf γ) (hb : b ∉ leftOf γ) : a ≠ b := fun eq => hb (eq ▸ ha)
      generalize walkEdge (turnEdge (x, y) t) w = F at left right beyond
      have ccw := triangle.2.2.2
      cases t <;> simp only [turnEdge] at beyond hx hy ⊢
      · exact ⟨by_contra fun hz => by
          by_picture [ccw, beyond, ne left hz, hγ.isHyperbolic.not_linked hx left hy hz], hy⟩
      · exact ⟨hx, fun hz => by by_picture [ccw, beyond, ne hz right, hγ.isHyperbolic.not_linked hx hz hy right]⟩
    obtain ⟨l, s, eq, reduced, long, head⟩ := ih next hx' hy' left right
    have ne := name_turnEdge_ne hγ edge hx hy t hx' hy'
    have D := (isCocycle_cross (Q := Q) (p := p)).develops
    have step := D.rev (Q.over_under next.symm)
    rw [show Q.develop (cross Q p) (turnEdge (x, y) t).2 (turnEdge (x, y) t).1 = Q.develop (cross Q p) x y by
      cases t; exacts [D.next triangle, (D.next triangle.rotate.rotate).symm], under_rev next] at step
    generalize turnEdge (x, y) t = F at *
    obtain ⟨a, unit, ha⟩ : ∃ a : ZMod p, a ≠ 0 ∧
        cross Q p (Q.rev (Q.under F.1 F.2)) = write (name Q (Q.under F.1 F.2)) a := by
      have : Fact (1 < p) := ⟨two⟩
      exact ⟨_, by split_ifs <;> simp, congrArg (write · _) (name_rev _)⟩
    refine ⟨((name Q (Q.under F.1 F.2), s + a), true) :: ((name Q (Q.under F.1 F.2), s), false) :: l, s + a, ?_,
      FreeGroup.isReduced_cons_cons.2 ⟨by simp [unit], ?_⟩, by simp; omega, by simpa using ne⟩
    · rw [eq_mul_inv_of_mul_eq step.symm, mul_inv_rev, inv_inv, mul_assoc, Perm.mul_apply, eq, ha, FreeGroup.mk_cons,
        FreeGroup.mk_cons]
      simp [write, mul_assoc]
    · cases l with
      | nil => exact .singleton
      | cons b l =>
        exact FreeGroup.isReduced_cons_cons.2 ⟨fun h => (head b rfl (congrArg Prod.fst h).symm).elim, reduced⟩

/-- The permutations that change the length of a word by a bounded amount. -/
private def bounded (Q : Triangulation) (p : ℕ) : Subgroup (Perm (Tape Q p)) where
  carrier := {g | ∃ k, ∀ v, (g v).1.norm ≤ v.1.norm + k ∧ v.1.norm ≤ (g v).1.norm + k}
  one_mem' := ⟨0, fun _ => ⟨le_rfl, le_rfl⟩⟩
  mul_mem' {g g'} := fun ⟨k, h⟩ ⟨l, h'⟩ => ⟨k + l, fun v => by
    have := h (g' v)
    have := h' v
    rw [Perm.mul_apply]
    omega⟩
  inv_mem' {g} := fun ⟨k, h⟩ => ⟨k, fun v => by simpa using (h (g⁻¹ v)).symm⟩

private theorem cross_mem (e : Fin Q.size) : cross Q p e ∈ bounded Q p := by
  have le (e : Fin Q.size) (v : Tape Q p) : (cross Q p e v).1.norm ≤ v.1.norm + 2 :=
    ((FreeGroup.norm_mul_le ..).trans (Nat.add_le_add_right (FreeGroup.norm_mul_le ..) _)).trans
      (by rw [FreeGroup.norm_inv_eq, FreeGroup.norm_of, FreeGroup.norm_of, add_comm])
  exact ⟨2, fun v => ⟨le e v, by simpa [isCocycle_cross e] using le (Q.rev e) (cross Q p e v)⟩⟩

/-- If a curve lengthens words by at most `k` letters, then it crosses at most `k` edges. -/
private theorem exists_walkEdge_short (two : 2 ≤ p) (hγ : Q.IsCurve γ) {k : ℕ}
    (slow : ∀ v, (Q.holonomy (cross Q p) γ v).1.norm ≤ v.1.norm + k) :
    ∃ (E : Cusp × Cusp) (w : List Bool), Farey E.1 E.2 ∧ walkEdge E w = (γ E.1, γ E.2) ∧ w.length ≤ k := by
  have axis := hγ.isHyperbolic
  obtain ⟨x, y, edge, hx, hy⟩ := axis.exists_farey
  obtain ⟨w, walk⟩ := exists_walkEdge (E := (x, y)) (F := (γ x, γ y)) edge (edge.map axis.mem_modular)
    ⟨.inr (axis.ccw_right (axis.apply_mem_leftOf.2 hx) hy).rotate, .inr (axis.ccw_left hx hy)⟩
  refine ⟨(x, y), w, edge, walk, ?_⟩
  have periods (n : ℕ) : (∃ u, walkEdge (x, y) u = ((γ ^ n) x, (γ ^ n) y) ∧ u.length = n * w.length) ∧
      ∀ v, (Q.holonomy (cross Q p) (γ ^ n) v).1.norm ≤ v.1.norm + n * k := by
    induction n with
    | zero => exact ⟨⟨[], rfl, by simp⟩, by simp [isCocycle_cross.holonomy_one]⟩
    | succ n ih =>
      obtain ⟨⟨u, eq, length⟩, le⟩ := ih
      rw [pow_succ', Nat.succ_mul, Nat.succ_mul, isCocycle_cross.holonomy_mul hγ.mem (pow_mem hγ.mem n)]
      refine ⟨⟨w ++ u, ?_, by simp [length, add_comm]⟩, fun v => (slow _).trans (by have := le v; simp; omega)⟩
      rw [walkEdge_append, walk, walkEdge_map (E := (x, y)) axis.mem_modular edge, eq]
      rfl
  -- Go around so often that the path from the base point no longer matters.
  obtain ⟨c, ends⟩ := isCocycle_cross.develop_mem (cross_mem (Q := Q) (p := p)) edge
  obtain ⟨⟨u, eq, length⟩, le⟩ := periods (2 * c + 1)
  obtain ⟨l, s, written, reduced, long, -⟩ := exists_isReduced (E := (x, y)) two hγ u edge hx hy
    (by rwa [eq, axis.pow_apply_mem_leftOf]) (by rwa [eq, axis.pow_apply_mem_leftOf])
  rw [eq, isCocycle_cross.develop_apply (pow_mem hγ.mem _) edge, Perm.mul_apply, Perm.inv_eq_iff_eq,
    Perm.mul_apply] at written
  have first := (ends (1, 0)).1
  have middle := written ▸ le (Q.develop (cross Q p) x y (1, 0))
  have last := (ends (.mk l, s)).2
  have norm : (FreeGroup.mk l).norm = l.length := by rw [FreeGroup.norm, FreeGroup.toWord_mk, reduced.reduce_eq]
  simp only [FreeGroup.norm_one] at first middle last
  refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 2 * c + 1) ?_)
  rw [Nat.mul_succ]
  omega

/-- There is a homomorphism on the deck group that kills the `p`-th powers of the loops inside self-folded triangles,
and that only periodic classes can preserve. -/
theorem exists_hom_isPeriodic (Q : Triangulation) (two : 2 ≤ p) : ∃ (W : Type) (_ : Group W) (χ : Q.deck →* W),
    (∀ x y e, Q.Over x y e → Q.next (Q.rev e) = e → χ (around Q x) ^ p = 1) ∧
      ∀ Φ (hΦ : IsLift Q Q Φ), (∀ γ, χ (hΦ.deckEquiv γ) = χ γ) → Q.IsPeriodic Φ := by
  refine ⟨Perm (Tape Q p), inferInstance, isCocycle_cross.hom, fun x y e lies folded => ?_, fun Φ hΦ trivial => ?_⟩
  · have order : cross Q p e ^ p = 1 := by rw [cross, write_pow]; exact Equiv.ext fun v => by simp [write]
    rw [IsCocycle.hom_apply, around, isCocycle_cross.holonomy_loop lies (MulAction.period_eq_one_iff.2 folded)]
    simp [readAround, conj_pow, order]
  refine isPeriodic_of_forall_hasFiniteOrbit hΦ fun γ hγ => ⟨hγ, ?_⟩
  have same (n : ℕ) : Q.holonomy (cross Q p) (Φ ^ n * γ * (Φ ^ n)⁻¹) = Q.holonomy (cross Q p) γ := by
    induction n with
    | zero => simp
    | succ n ih =>
      simpa [← ih, IsCocycle.hom_apply, pow_succ', mul_assoc] using trivial ⟨_, (hΦ.pow n).conj_mem hγ.mem⟩
  -- All images of the curve have length at most `k`, so two of them are equal.
  obtain ⟨k, slow⟩ := isCocycle_cross.holonomy_mem (cross_mem (p := p)) hγ.mem
  choose E w edge walk short using fun n : ℕ =>
    exists_walkEdge_short two (hγ.conj (hΦ.pow n)) (k := k) fun v => same n ▸ (slow v).1
  obtain ⟨i, j, lt, eq⟩ :=
    ((Set.finite_univ (α := Fin Q.size)).prod (List.finite_length_le Bool k)).exists_lt_map_eq_of_forall_mem
      (f := fun n : ℕ => (Q.under (E n).1 (E n).2, w n)) fun n => And.intro (Set.mem_univ _) (short n)
  obtain ⟨under, turns⟩ := Prod.ext_iff.1 eq
  dsimp only at under turns
  obtain ⟨δ, hδ, first, last⟩ := (Q.over_under (edge i)).exists_deck (under ▸ Q.over_under (edge j))
  have ends := walkEdge_map (deck_le_modular hδ) (edge i) (w i)
  rw [first, last, walk, turns, walk, ← first, ← last] at ends
  have conj := deck_ext (mul_mem ((hΦ.pow j).conj_mem hγ.mem) hδ) (mul_mem hδ ((hΦ.pow i).conj_mem hγ.mem)) (edge i).ne
    (congrArg Prod.fst ends) (congrArg Prod.snd ends)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  refine ⟨n, by omega, _, (hΦ.pow i).inv_conj_mem hδ, ?_⟩
  simpa [pow_add, mul_assoc] using congrArg ((Φ ^ i)⁻¹ * · * δ⁻¹ * Φ ^ i) conj.symm

end Orbifold.Descent

end MappingClasses
