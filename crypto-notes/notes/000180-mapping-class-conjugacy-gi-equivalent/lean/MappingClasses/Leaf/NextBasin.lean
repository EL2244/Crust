import MappingClasses.Leaf.Axis
import MappingClasses.Cover.Norm
import MappingClasses.Arcs.Crossings

/-!
# Stepping over the attracting leaf

A basin can be so narrow that no short arc starts in it. To find them all we go from one to the next. Take the arc of
the lasting return of `Axis`, and the first of its lifts that the attracting leaf crosses. This lift has one end on each
side of the leaf. The end on the far side is a simple arc in the next basin, unless it is fixed. That is the case of a
return that moves up. In the other case it is enough to take the reverse of the return.
-/

noncomputable section

namespace MappingClasses.Leaf

open Equiv

variable {T : Triangulation} {p a b n r s x y : Cusp} {g u v : Perm Cusp} {i j : ℤ}

/-- Only finitely many short chords cross a given one. -/
theorem finite_linked_weight_le (T : Triangulation) (p x : Cusp) (N : ℕ) :
    {c : Chord | Linked p x c.1 c.2 ∧ weight c.1 c.2 ≤ N}.Finite := by
  obtain ⟨S, finite, all⟩ := T.exists_finite_weight_le N
  refine (finite.biUnion fun d _ => (T.finite_crossers (p, x) d).image fun γ => (γ d.1, γ d.2)).subset fun c hc => ?_
  obtain ⟨γ, hγ, mem⟩ := all c.1 c.2 hc.1.ne_right hc.2
  exact Set.mem_biUnion mem ⟨γ⁻¹, ⟨inv_mem hγ, by simpa using hc.1⟩, by simp⟩

/-- An end of a chord that crosses `r` is reached by following `r` and then the chord. -/
theorem weight_le_of_linked (h : Linked p r x y) : weight p x ≤ weight p r + weight x y :=
  (Nat.le_add_right ..).trans h.weight_add_le

open Classical in
/-- The upper of the two ends of a chord, as seen from `p`. -/
def farEnd (p x y : Cusp) : Cusp := if Ccw p x y then y else x

theorem isArc_farEnd (h : T.IsFirst p r s v) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) :
    T.IsArc (p, farEnd p (v p) (v s)) := by
  unfold farEnd
  split_ifs
  exacts [h.isArc_far hr hs, (h.mem_returns hr hs).2]

theorem weight_farEnd_le (h : v ∈ T.meets p r s) : weight p (farEnd p (v p) (v s)) ≤ weight p r + weight p s := by
  rw [← modular.weight_apply (T.deck_le_modular h.1) p s, farEnd]
  split_ifs
  exacts [weight_comm (v s) (v p) ▸ weight_le_of_linked h.2.swap_right, weight_le_of_linked h.2]

theorem weight_le_of_mem_meets (h : v ∈ T.meets p r s) : weight p (v p) ≤ weight p r + weight p s :=
  modular.weight_apply (T.deck_le_modular h.1) p s ▸ weight_le_of_linked h.2

namespace Lasting

variable (h : Lasting T p g a i j u)
include h

/-- The reverse of a return that does not move up is fixed, or lies in the next basin. -/
theorem adjacent_inv (down : ¬ Ccw p (u p) (g (u p))) : g (u⁻¹ p) = u⁻¹ p ∨ Adjacent p g a (u⁻¹ p) := by
  have hg := h.fixes
  refine or_iff_not_imp_left.2 fun moved => ⟨h.above_inv down, fun x hx => ?_⟩
  by_contra! never
  obtain ⟨y, hy, lt⟩ := hg.exists_above_below h.isArc h.up hx
  refine moved (hg.fixed_of_shift_mem (r := y) (s := (g ^ i) a) fun t => ?_)
  obtain ⟨mem, linked⟩ := ((h.onAxis_inv down).shift hg t (t + j) i le_rfl (by omega)).1
  have far := never t
  rw [← hg.shift_base] at far
  exact ⟨mem, by by_picture [hy (t + j), lt, far, linked]⟩

/-- Let a lift of the arc of `u` have one end `n` in the basin, after `u`, and the other end `b` above the basin. If the
iterates of `b` do not come down to the leaf, then they have bounded weight, and so `b` is fixed. -/
theorem adjacent_of_chord (up : Ccw p (u p) (g (u p))) (after : ¬ Ccw p n (u p)) (near : Ccw p n ((g ^ (i + 3)) a))
    (above : Above p g a b) (same : ∀ t : ℤ, weight ((g ^ t) n) ((g ^ t) b) = weight p ((g ^ t) (u p))) :
    g b = b ∨ Adjacent p g a b := by
  have hg := h.fixes
  refine or_iff_not_imp_left.2 fun moved => ⟨above, fun z hz => ?_⟩
  by_contra! never
  obtain ⟨y, hy, yz⟩ := hg.exists_above_below h.isArc h.up hz
  obtain ⟨x, hx, xy⟩ := hg.exists_above_below h.isArc h.up hy
  refine moved (hg.fixed_of_finite
    ((finite_linked_weight_le T p y (weight p x + weight p ((g ^ j) a))).image Prod.snd) fun t => ⟨(x, _), ?_, rfl⟩)
  have yb : Ccw p y ((g ^ (t : ℤ)) b) := by by_picture [yz, never t, (hg.above_zpow above t).ccw.ne₁₃]
  rw [← (hg.zpow t).ccw_iff] at after near
  rw [zpow_apply_zpow] at near
  have nx := near.trans (hx _)
  have ptolemy := (by by_picture [nx, xy.trans yb] : Linked p x ((g ^ (t : ℤ)) n) ((g ^ (t : ℤ)) b)).weight_add_le
  -- The chord is hardly longer than the arc to its near end, since that arc passes the return.
  have short : weight p ((g ^ (t : ℤ)) (u p)) ≤ weight p ((g ^ (t : ℤ)) n) + weight p ((g ^ j) a) := by
    obtain ⟨mem, linked⟩ := ((h.onAxis up).shift hg t (t + (i + 3)) j (by omega) (by omega)).1
    rw [← hg.shift_base] at after ⊢
    by_cases e : shift g t u p = (g ^ (t : ℤ)) n
    · exact e ▸ Nat.le_add_right ..
    · exact weight_le_of_mem_meets ⟨mem, by by_picture [near, after, e, linked]⟩
  have := same t
  exact ⟨by dsimp only; by_picture [xy, yb], by dsimp only; omega⟩

theorem shift_mem_meets (up : Ccw p (u p) (g (u p))) : shift g 1 u ∈ T.meets p ((g ^ (i + 3)) a) (u⁻¹ p) :=
  Rises.mem ⟨(h.rises_shift 1 (i + 3) (j + 3)).1, h.above_far_end up _⟩ (h.fixes.shift_mem h.wide.mem 1)

/-- For a return that moves up, the far end of the first lift that is crossed is fixed, or lies in the next basin. -/
theorem adjacent_farEnd (up : Ccw p (u p) (g (u p))) (first : T.IsFirst p ((g ^ (i + 3)) a) (u⁻¹ p) v)
    (hb : b = farEnd p (v p) (v (u⁻¹ p))) : g b = b ∨ Adjacent p g a b := by
  have hg := h.fixes
  have lift : T.SameArc (p, u p) (v (u⁻¹ p), v p) := ⟨v * u⁻¹, mul_mem first.mem.1 (inv_mem h.wide.mem), rfl, by simp⟩
  have apart : ¬ Linked p (u p) (v (u⁻¹ p)) (v p) := (h.wide.isArc.apart.congr (.refl _) lift).not_linked
  have same (t : ℤ) : weight ((g ^ t) (v (u⁻¹ p))) ((g ^ t) (v p)) = weight p ((g ^ t) (u p)) := by
    simpa only [smul_chord, (hg.zpow t).apply_eq] using (lift.map (hg.zpow t).isLift).weight_eq.symm
  have linked := first.mem.2
  have below := (h.rises (i + 3) j).1
  have encloses := (first.before (h.shift_mem_meets up)).2
  have above := h.above_far_end up
  unfold farEnd at hb
  split_ifs at hb with order <;> subst hb
  · exact h.adjacent_of_chord (n := v p) up (by by_picture [order, linked, below, apart])
      (by by_picture [order, linked])
      (fun k => by by_picture [order, encloses, above k]) fun t => (weight_comm ..).trans (same t)
  · exact h.adjacent_of_chord up (by by_picture [order, linked, below, apart]) (by by_picture [order, linked])
      (fun k => by by_picture [order, linked, encloses, above k]) same

end Lasting

/-- **The next basin.** Just beyond the attracting leaf there is a simple arc, unless some simple arc is fixed. -/
theorem Fixes.exists_adjacent (hg : Fixes T p g) (ha : T.IsArc (p, a)) (up : Ccw p a (g a))
    (slow : Ccw p ((g ^ (iterations T.size : ℤ)) a) (T.loop p a)) :
    ∃ b, T.IsArc (p, b) ∧ (g b = b ∨ Adjacent p g a b) := by
  obtain ⟨i, -, j, -, u, h⟩ := hg.exists_lasting ha up slow
  have simple := h.wide.isArc.inv h.wide.mem
  by_cases rises : Ccw p (u p) (g (u p))
  · obtain ⟨v, first⟩ := exists_isFirst simple (h.shift_mem_meets rises)
    exact ⟨_, isArc_farEnd first (h.isArc_zpow _) simple, h.adjacent_farEnd rises first rfl⟩
  · exact ⟨_, simple, h.adjacent_inv rises⟩

end MappingClasses.Leaf
