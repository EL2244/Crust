import MappingClasses.Leaf.Stretches

/-!
# The attracting leaf crosses the repelling leaf early

The closest returns of the attracting leaf to the repelling leaf form a chain of simple arcs, which `g` shifts along
itself. In this folder we call that chain the *axis*, by analogy with the axis of a hyperbolic matrix in the Farey
graph.

We show that a number of iterations that depends only on the surface reveals a return on the axis, however slowly the
iterates converge. Apply `exists_wide` to every third iterate of an arc. This gives a return that lasts for three
iterations of both arcs, and such a return, or its reverse, lasts for ever. There are two cases, according to whether
`g` moves the arc of the return up.

The bound is quadratic, like that of Gadre and Tsai (Fact 8.1(c)), which we do not use. It does the work of
Sections 10 to 12 of note 000179 on braids.
-/

noncomputable section

namespace MappingClasses.Leaf

open Equiv

variable {T : Triangulation} {p a b r s : Cusp} {g u : Perm Cusp} {i j i' j' : ℤ}

/-- `u` is on the axis: it is a closest return of every iterate of `a` from the `i`-th on to every iterate up to the
`j`-th, and so of the attracting leaf to the repelling one. -/
def OnAxis (T : Triangulation) (p : Cusp) (g : Perm Cusp) (a : Cusp) (i j : ℤ) (u : Perm Cusp) : Prop :=
  ∀ i' j' : ℤ, i ≤ i' → j' ≤ j → u ∈ T.returns p ((g ^ i') a) ((g ^ j') a)

theorem OnAxis.mono (h : OnAxis T p g a i j u) (hi : i ≤ i') (hj : j' ≤ j) : OnAxis T p g a i' j' u :=
  fun _ _ h₁ h₂ => h _ _ (hi.trans h₁) (h₂.trans hj)

protected theorem OnAxis.shift (h : OnAxis T p g a i j u) (hg : Fixes T p g) (t : ℤ) :
    OnAxis T p g a (t + i) (t + j) (shift g t u) := fun i' j' hi hj => by
  simpa only [zpow_apply_zpow, add_sub_cancel] using hg.shift_mem_returns (h (i' - t) (j' - t) (by omega) (by omega)) t

/-- A return on the axis is a return of every late arc of the basin to every early one. -/
theorem OnAxis.mem_returns (h : OnAxis T p g a i j u) (hg : Fixes T p g) (up : Ccw p a (g a)) (hr : r ∈ basin p g a)
    (hs : s ∈ basin p g a) (late : ¬ Ccw p r ((g ^ i) a)) (early : ¬ Ccw p ((g ^ j) a) s) : u ∈ T.returns p r s := by
  obtain ⟨-, i', -, hr⟩ := hr
  obtain ⟨j', -, hs, -⟩ := hs
  have hi : i < i' := (hg.ccw_zpow_iff up).1 (by by_picture [hr, late, (hg.zpow i).apply_ne up.ne₁₂.symm])
  have hj : j' < j := (hg.ccw_zpow_iff up).1 (by by_picture [hs, early, (hg.zpow j).apply_ne up.ne₁₂.symm])
  have key (k : ℤ) (hk : k ≤ j) := inv_mem_meets.2
    (mem_meets_of_between (h i k le_rfl hk).1 (h i' k hi.le hk).1 hr.ne₁₂.symm late hr.asymm)
  exact ⟨inv_mem_meets.1 (mem_meets_of_between (key j' hj.le) (key j le_rfl) hs.ne₁₃.symm hs.asymm early),
    (h i j le_rfl le_rfl).2⟩

/-- The simple arc `a` moves up, and the return `u` of its `i`-th iterate to its `j`-th outlasts three iterations of
each. -/
structure Lasting (T : Triangulation) (p : Cusp) (g : Perm Cusp) (a : Cusp) (i j : ℤ) (u : Perm Cusp) : Prop where
  fixes : Fixes T p g
  isArc : T.IsArc (p, a)
  up : Ccw p a (g a)
  wide : Wide T p ((g ^ i) a) ((g ^ (i + 3)) a) ((g ^ j) a) ((g ^ (j + 3)) a) u

namespace Lasting

variable (h : Lasting T p g a i j u)
include h

theorem isArc_zpow (k : ℤ) : T.IsArc (p, (g ^ k) a) := (h.fixes.zpow k).isArc h.isArc

theorem rises (i' j' : ℤ) (window : i ≤ i' ∧ i' ≤ i + 3 ∧ j ≤ j' ∧ j' ≤ j + 3 := by omega) :
    Rises p ((g ^ i') a) ((g ^ j') a) u :=
  have le {i j : ℤ} := h.fixes.not_ccw_zpow (i := i) (j := j) h.up
  h.wide.rises (h.isArc_zpow _).ne.symm (h.isArc_zpow _).ne.symm (le window.1) (le window.2.1) (le window.2.2.1)
    (le window.2.2.2)

theorem rises_shift (k i' j' : ℤ) (window : i + k ≤ i' ∧ i' ≤ i + k + 3 ∧ j + k ≤ j' ∧ j' ≤ j + k + 3 := by omega) :
    Rises p ((g ^ i') a) ((g ^ j') a) (shift g k u) := by
  simpa only [zpow_apply_zpow, add_sub_cancel] using h.fixes.rises_shift (h.rises (i' - k) (j' - k)) k

/-! ## A return that does not move up -/

/-- The reverse of such a return lies above the basin. -/
theorem above_inv (down : ¬ Ccw p (u p) (g (u p))) : Above p g a (u⁻¹ p) := by
  have hg := h.fixes
  have du := h.wide.mem
  have l₀ := h.rises (i + 1) (j + 1)
  have l₁ := h.rises_shift 1 (i + 1) (j + 1)
  refine (hg.ccw_zpow_of_not_up h.up ?_).1 h.wide.back
  rw [← zpow_one g, ← hg.shift_base] at down
  rw [← zpow_one g, ← hg.shift_inv_base]
  obtain e | lt := (ccw_trichotomy l₀.1.ne₁₂.symm l₁.1.ne₁₂.symm).resolve_left down
  · rw [← eq_of_mem_meets (h.isArc_zpow _) (l₀.mem du) (l₁.mem (hg.shift_mem du 1)) e]
    exact not_ccw_self_right
  · exact (l₁.ccw_inv l₀ (hg.shift_mem du 1) du (h.isArc_zpow _) h.wide.isArc lt).asymm

/-- So the reverse is on the axis. -/
theorem onAxis_inv (down : ¬ Ccw p (u p) (g (u p))) : OnAxis T p g a j i u⁻¹ := fun j' i' hj hi =>
  inv_mem_returns ⟨((h.rises i j).mono h.wide.mem ((h.fixes.ccw_zpow_of_not_up h.up down).2 h.wide.near i')
    (h.fixes.not_ccw_zpow h.up hi) (h.fixes.not_ccw_zpow h.up hj) (h.above_inv down j')).mem h.wide.mem, h.wide.isArc⟩

/-! ## A return that moves up -/

variable (up : Ccw p (u p) (g (u p)))
include up

/-- Its reverse moves up as well. -/
theorem up_inv : Ccw p (u⁻¹ p) (g (u⁻¹ p)) := by
  simpa only [h.fixes.shift_inv_base, zpow_one] using (h.rises (i + 1) (j + 1)).ccw_inv
    (h.rises_shift 1 (i + 1) (j + 1)) h.wide.mem (h.fixes.shift_mem h.wide.mem 1) (h.isArc_zpow _)
    (h.fixes.shift_base ▸ (h.fixes.zpow 1).isArc h.wide.isArc) (by rwa [h.fixes.shift_base, zpow_one])

/-- Every late iterate crosses the reverse of the arc of `u` at the image of `u`. -/
theorem above_far_end : Above p g a (shift g 1 u (u⁻¹ p)) := by
  have hg := h.fixes
  have l := h.rises_shift 1 (i + 3) (j + 3)
  exact (hg.ccw_zpow_of_not_up h.up (far_end_not_up hg (h.isArc_zpow _) (h.isArc_zpow _) h.wide.mem h.wide.isArc
      (by rw [apply_zpow, hg.ccw_zpow_iff h.up]; omega) up fun k _ _ => h.rises_shift k (i + 3) (j + 3))).1
    (l.mono (hg.shift_mem h.wide.mem 1) l.1 not_ccw_self_right h.wide.back.asymm
      (by simpa only [hg.shift_inv_base, zpow_one] using h.up_inv up)).2

/-- The reverse lies in the basin. Otherwise all earlier images of `u` would be crossings of the same two iterates. -/
theorem exists_inv_le : ∃ k : ℤ, ¬ Ccw p ((g ^ j) a) ((g ^ k) (u⁻¹ p)) := by
  have hg := h.fixes
  have du := h.wide.mem
  by_contra! never
  suffices ∀ n : ℕ, shift g (-n) u ∈ T.meets p ((g ^ i) a) ((g ^ j) a) from
    up.ne₂₃ (inv_fixed_iff.1 (hg.inv.fixed_of_shift_mem fun n => by simpa only [shift, inv_zpow'] using this n)).symm
  have link : Rises p (g (u p)) ((g ^ j) a) u := ⟨up, Ccw.trans
    (by simpa only [hg.shift_base, zpow_one] using (h.rises_shift 1 (i + 1) (j + 1)).1) (h.rises (i + 1) j).2⟩
  intro n
  induction n with
  | zero => simpa using (h.rises i j).mem du
  | succ n ih =>
    have l := hg.rises_shift link (-(n + 1 : ℕ))
    rw [zpow_apply, zpow_apply_zpow, show (-(n + 1 : ℕ) + 1 : ℤ) = -n by omega, ← hg.shift_base] at l
    refine inv_mem_meets.1 (meets_inv_subset (h.isArc_zpow j) (inv_mem_meets.2 ih) (inv_mem_meets.2 ?_))
    exact (l.mono (hg.shift_mem du _) l.1 not_ccw_self_right (hg.not_ccw_zpow h.up (by omega))
      (hg.shift_inv_base ▸ never _)).mem (hg.shift_mem du _)

/-- A return that moves up is on the axis. Indeed, a late iterate crosses the reverse of each earlier image of `u` at
the next image. So it crosses all these reverses at `u`, and they go down to the repelling leaf. -/
theorem onAxis : OnAxis T p g a i j u := by
  intro i' j' hi hj
  have hg := h.fixes
  have du := h.wide.mem
  have lt : Ccw p (u p) ((g ^ i') a) := by by_picture [h.wide.near, hg.not_ccw_zpow h.up hi, (h.isArc_zpow i').ne]
  have link (k : ℤ) (hk : k < 0) : shift g (k + 1) u ∈ T.meets p ((g ^ i') a) ((shift g k u)⁻¹ p) := by
    refine Rises.mem ⟨?_, ?_⟩ (hg.shift_mem du _)
    · rw [hg.shift_base]
      have := hg.not_ccw_zpow up (show k + 1 ≤ 0 by omega)
      rw [zpow_zero, Perm.one_apply] at this
      by_picture [lt, this, (hg.zpow (k + 1)).apply_ne up.ne₁₂.symm]
    · rw [hg.shift_inv_base, ← shift_shift, shift_apply]
      exact hg.above_zpow (h.above_far_end up) k i'
  have chain (m : ℕ) : u ∈ T.meets p ((g ^ i') a) ((shift g (-m - 1) u)⁻¹ p) := by
    induction m with
    | zero => simpa using link (-1) (by omega)
    | succ m ih =>
      exact meets_inv_subset (h.isArc_zpow _) (link _ (by omega))
        (by rwa [show (-(m + 1 : ℕ) - 1 + 1 : ℤ) = -m - 1 by omega])
  obtain ⟨k, hk⟩ := h.exists_inv_le up
  rw [← (hg.zpow (j' - j)).ccw_iff, zpow_apply_zpow, zpow_apply_zpow, sub_add_cancel] at hk
  refine ⟨((rises_of_mem_meets (chain (j' - j + k).natAbs) lt).mono du lt not_ccw_self_right ?_
    (((hg.ccw_zpow_iff h.up).2 (by omega)).trans h.wide.back)).mem du, h.wide.isArc⟩
  rw [hg.shift_inv_base]
  exact fun early => hk (early.trans ((hg.ccw_zpow_iff (h.up_inv up)).2 (by omega)))

end Lasting

/-! ## A few iterations reveal the axis -/

/-- The number of iterations after which a return on the axis has appeared. -/
def iterations (D : ℕ) : ℕ := 3 * wedges D

theorem iterations_pos (D : ℕ) : 0 < iterations D := by
  unfold iterations wedges
  positivity

namespace Fixes

variable (hg : Fixes T p g) (ha : T.IsArc (p, a)) (up : Ccw p a (g a))
  (slow : Ccw p ((g ^ (iterations T.size : ℤ)) a) (T.loop p a))
include hg ha up slow

/-- If the first iterates stay within one turn, then some return lasts for three iterations. -/
theorem exists_lasting :
    ∃ i < wedges T.size, ∃ j < wedges T.size, ∃ u, Lasting T p g a (3 * (i : ℤ)) (3 * (j : ℤ)) u := by
  obtain ⟨i, hi, j, hj, u, wide⟩ := exists_wide (fun i => (g ^ (3 * i : ℤ)) a) (fun _ _ => (hg.zpow _).isArc ha)
    (fun i _ => (hg.ccw_zpow_iff up).2 (by omega)) (by simpa [iterations] using slow)
  simp only [Nat.cast_succ, mul_add_one] at wide
  exact ⟨i, hi, j, hj, u, hg, ha, up, wide⟩

/-- **A few iterations reveal the axis.** -/
theorem exists_onAxis : ∃ u, OnAxis T p g a (iterations T.size) 0 u := by
  obtain ⟨i, hi, j, hj, u, h⟩ := hg.exists_lasting ha up slow
  unfold iterations
  by_cases rises : Ccw p (u p) (g (u p))
  · exact ⟨_, ((h.onAxis rises).shift hg (-(3 * j))).mono (by omega) (by omega)⟩
  · exact ⟨_, ((h.onAxis_inv rises).shift hg (-(3 * i))).mono (by omega) (by omega)⟩

end Fixes

end MappingClasses.Leaf
