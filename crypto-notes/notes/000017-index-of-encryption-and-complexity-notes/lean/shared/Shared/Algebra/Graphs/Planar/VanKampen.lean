import Mathlib

/-! # Five points in the plane cannot be joined without a crossing

Van Kampen's theorem: if every two of five points are joined by a continuous path, then two paths with no common end meet.

The proof counts, modulo 2, how often a path crosses the ray that goes to the right from a point. A continuous path can do
so infinitely often, so we sample it at `N` equally spaced times, and take `N` large. -/

noncomputable section

open Finset Filter

namespace VanKampen

/-! ## Short steps and the ray from the origin -/

/-- Which half of the plane a point lies in: `1` on the positive horizontal axis and above the axis, and otherwise `0`. -/
def side (z : ℝ × ℝ) : ZMod 2 := if 0 < z.2 ∨ z.2 = 0 ∧ 0 < z.1 then 1 else 0

/-- Whether a short step from `z` to `w` crosses the positive horizontal axis. -/
def cross (z w : ℝ × ℝ) : ZMod 2 := if 0 < z.1 then side w - side z else 0

/-- The step from `z` to `w` is short compared with the distance from the origin. -/
def Near (z w : ℝ × ℝ) : Prop := ‖z - w‖ < ‖z‖

variable {a b c d : ℝ × ℝ}

theorem side_neg (h : a ≠ 0) : side (-a) = 1 - side a := by
  have : ¬(a.1 = 0 ∧ a.2 = 0) := fun e => h (Prod.ext e.1 e.2)
  simp only [side, Prod.fst_neg, Prod.snd_neg]
  split_ifs <;> first | rfl | (exfalso; grind)

/-- All the points near `a` lie with it in one of the four open half planes. -/
theorem Near.halfPlane (h : Near a b) :
    (0 < a.1 ∧ ∀ w, Near a w → 0 < w.1) ∨ (a.1 < 0 ∧ ∀ w, Near a w → w.1 < 0) ∨
    (0 < a.2 ∧ ∀ w, Near a w → 0 < w.2) ∨ (a.2 < 0 ∧ ∀ w, Near a w → w.2 < 0) := by
  have pos : 0 < ‖a‖ := (norm_nonneg _).trans_lt h
  have first (w) (h : Near a w) := abs_lt.1 ((le_max_left _ _).trans_lt h : |a.1 - w.1| < ‖a‖)
  have second (w) (h : Near a w) := abs_lt.1 ((le_max_right _ _).trans_lt h : |a.2 - w.2| < ‖a‖)
  obtain (e : ‖a‖ = |a.1|) | (e : ‖a‖ = |a.2|) := max_choice |a.1| |a.2|
  · obtain e' | e' := abs_choice a.1
    · exact .inl ⟨by linarith, fun w h => by linarith [(first w h).2]⟩
    · exact .inr (.inl ⟨by linarith, fun w h => by linarith [(first w h).1]⟩)
  · obtain e' | e' := abs_choice a.2
    · exact .inr (.inr (.inl ⟨by linarith, fun w h => by linarith [(second w h).2]⟩))
    · exact .inr (.inr (.inr ⟨by linarith, fun w h => by linarith [(second w h).1]⟩))

/-- A small quadrilateral crosses the ray an even number of times. -/
theorem cross_quadrilateral (hb : Near a b) (hc : Near a c) (hd : Near a d) :
    cross c d - cross a b = cross b d - cross a c := by
  obtain ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ := hb.halfPlane
  · simp only [cross, ha, h b hb, h c hc, ite_true]; ring
  · simp [cross, ha.not_gt, (h b hb).not_gt, (h c hc).not_gt]
  · simp [cross, side, ha, h b hb, h c hc, h d hd]
  · have below {z : ℝ × ℝ} (hz : z.2 < 0) : side z = 0 := by simp [side, hz.not_gt, hz.ne]
    simp [cross, below ha, below (h b hb), below (h c hc), below (h d hd)]

/-- A short step that changes sides crosses either the positive or the negative axis. -/
theorem cross_add_cross_neg (hb : Near a b) : cross a b + cross (-a) (-b) = side b - side a := by
  obtain ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ := hb.halfPlane <;> replace h := h b hb
  · simp [cross, ha, ha.not_gt]
  · have flip {z : ℝ × ℝ} (hz : z.1 < 0) := side_neg (a := z) fun e => hz.ne (congrArg Prod.fst e)
    simp only [cross, ha.not_gt, Prod.fst_neg, neg_pos, ha, ite_true, ite_false, flip ha, flip h]
    generalize side a = x, side b = y; revert x y; decide
  · simp [cross, side, ha, h, ha.not_gt, h.not_gt, ha.ne', h.ne']
  · simp [cross, side, ha, h, ha.not_gt, h.not_gt, ha.ne, h.ne]

/-! ## Paths -/

/-- How often the polygon `z 0, …, z N` crosses the ray, modulo 2. -/
def crossings (N : ℕ) (z : ℕ → ℝ × ℝ) : ZMod 2 := ∑ i ∈ range N, cross (z i) (z (i + 1))

theorem crossings_add_crossings_neg {N : ℕ} {z : ℕ → ℝ × ℝ} (h : ∀ i < N, Near (z i) (z (i + 1))) :
    crossings N z + crossings N (fun i => -z i) = side (z N) - side (z 0) := by
  rw [crossings, crossings, ← sum_add_distrib, ← sum_range_sub fun i => side (z i)]
  exact sum_congr rfl fun i hi => cross_add_cross_neg (h i (mem_range.1 hi))

/-- The cells of the grid of points `z i j`, for `i, j ≤ N`, are small. -/
def IsFine (N : ℕ) (z : ℕ → ℕ → ℝ × ℝ) : Prop :=
  ∀ i j, ∀ k ≤ 1, ∀ l ≤ 1, i + k ≤ N → j + l ≤ N → Near (z i j) (z (i + k) (j + l))

/-- The boundary of a fine grid crosses the ray an even number of times, because each cell does. -/
theorem IsFine.crossings_boundary {N : ℕ} {z : ℕ → ℕ → ℝ × ℝ} (h : IsFine N z) :
    crossings N (z · N) - crossings N (z · 0) = crossings N (z N) - crossings N (z 0) := by
  simp only [crossings, ← sum_sub_distrib]
  rw [sum_congr rfl fun i _ => (sum_range_sub (fun j => cross (z i j) (z (i + 1) j)) N).symm,
    sum_congr rfl fun j _ => (sum_range_sub (fun i => cross (z i j) (z i (j + 1))) N).symm, sum_comm]
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi hj
  exact cross_quadrilateral (h i j 1 le_rfl 0 zero_le_one hi hj.le) (h i j 0 zero_le_one 1 le_rfl hi.le hj)
    (h i j 1 le_rfl 1 le_rfl hi hj)

/-- A continuous map of the square that misses the origin gives a fine grid, when it is sampled often enough. -/
theorem eventually_isFine {F : ℝ × ℝ → ℝ × ℝ} (hF : Continuous F) (ne : ∀ x, F x ≠ 0) :
    ∀ᶠ N : ℕ in atTop, IsFine N fun i j => F (i / N, j / N) := by
  have square := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨ε, hε, far⟩ := square.exists_forall_le' hF.norm.continuousOn fun x _ => norm_pos_iff.2 (ne x)
  obtain ⟨δ, hδ, close⟩ := Metric.uniformContinuousOn_iff.1 (square.uniformContinuousOn_of_continuous hF.continuousOn) ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop M] with N hN i j k hk l hl hi hj
  have large : 1 / δ < N := hM.trans_le (by exact_mod_cast hN)
  have pos : (0 : ℝ) < N := lt_trans (by positivity) large
  have mem {i : ℕ} (hi : i ≤ N) : (i / N : ℝ) ∈ Set.Icc 0 1 := ⟨by positivity, (div_le_one pos).2 (by exact_mod_cast hi)⟩
  have step (i : ℕ) {k : ℕ} (hk : k ≤ 1) : dist (i / N : ℝ) ((i + k : ℕ) / N) < δ := by
    rw [dist_comm, Real.dist_eq, Nat.cast_add, add_div, add_sub_cancel_left, abs_of_nonneg (by positivity), div_lt_iff₀ pos]
    have : (k : ℝ) ≤ 1 := by exact_mod_cast hk
    linarith [(div_lt_iff₀ hδ).1 large]
  have corner : ((i / N, j / N) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := ⟨mem (by omega), mem (by omega)⟩
  rw [Near, ← dist_eq_norm]
  exact (close _ corner (_, _) ⟨mem hi, mem hj⟩ (max_lt (step i hk) (step j hl))).trans_le (far _ corner)

/-- How often the path `γ`, sampled `N` times, crosses the ray from `p`, modulo 2. -/
def rayCrossings (N : ℕ) (p : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : ZMod 2 := crossings N fun i => γ (i / N) - p

/-- For two disjoint paths, count the crossings of each with the rays from the ends of the other. Modulo 2, the total
depends only on the four ends. To see this, follow `α s - β t` around the boundary of the square. -/
theorem rayCrossings_of_disjoint {α β : ℝ → ℝ × ℝ} (hα : Continuous α) (hβ : Continuous β) (h : ∀ s t, α s ≠ β t) :
    ∀ᶠ N in atTop, rayCrossings N (α 0) β + rayCrossings N (α 1) β + rayCrossings N (β 0) α + rayCrossings N (β 1) α =
      side (α 0 - β 0) + side (α 0 - β 1) + side (α 1 - β 0) + side (α 1 - β 1) := by
  filter_upwards [eventually_ge_atTop 1, eventually_isFine (F := fun x => α x.1 - β x.2)
    ((hα.comp continuous_fst).sub (hβ.comp continuous_snd)) fun x => sub_ne_zero.2 (h _ _)] with N pos fine
  have boundary := fine.crossings_boundary
  have flip (i) (hi : i ≤ N) := crossings_add_crossings_neg (z := fun j => α (i / N) - β (j / N))
    fun j hj => fine i j 0 zero_le_one 1 le_rfl hi hj
  have first := flip 0 N.zero_le
  have last := flip N le_rfl
  have one : (N / N : ℝ) = 1 := div_self (by positivity)
  simp only [one, Nat.cast_zero, zero_div, neg_sub] at boundary first last
  simp only [rayCrossings]
  grind

/-- **Van Kampen's theorem.** Of the paths that join five distinct points of the plane, two with no common end meet. -/
theorem exists_crossing {p : Fin 5 → ℝ × ℝ} (hp : p.Injective) (γ : Fin 5 → Fin 5 → ℝ → ℝ × ℝ)
    (hγ : ∀ i j, Continuous (γ i j)) (start : ∀ i j, γ i j 0 = p i) (stop : ∀ i j, γ i j 1 = p j) :
    ∃ i j k l, [i, j, k, l].Nodup ∧ ∃ s t, γ i j s = γ k l t := by
  by_contra! disjoint
  have parity (i j k l) (h) := rayCrossings_of_disjoint (hγ i j) (hγ k l) (disjoint i j k l h)
  obtain ⟨N, parity⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
    eventually_all.2 fun l => eventually_all.2 (parity i j k l)).exists
  simp only [start, stop] at parity
  -- Whether the point `i` is inside the triangle `j k l`.
  let inside (i j k l : Fin 5) := rayCrossings N (p i) (γ j k) + rayCrossings N (p i) (γ j l) + rayCrossings N (p i) (γ k l)
  -- Of any four points, an odd number are inside the triangle of the other three.
  have odd (i j k l) (h : [i, j, k, l].Nodup) : inside i j k l + inside j i k l + inside k i j l + inside l i j k = 1 := by
    have flip (i j) (h : i ≠ j) : side (p j - p i) = 1 - side (p i - p j) := by
      rw [← side_neg (sub_ne_zero.2 (hp.ne h)), neg_sub]
    have := parity i j k l h
    have := parity i k j l (by clear * - h; grind)
    have := parity i l j k (by clear * - h; grind)
    have := flip j k (by clear * - h; grind)
    have := flip j l (by clear * - h; grind)
    have := flip k l (by clear * - h; grind)
    clear parity flip disjoint h
    simp only [inside]
    grind
  -- The total over the five sets of four points is odd, but it counts every crossing twice.
  have two : (2 : ZMod 2) = 0 := rfl
  refine absurd (?_ : (0 : ZMod 2) = 5) (by decide)
  linear_combination (norm := (simp only [inside]; ring_nf; simp [two])) odd 0 1 2 3 (by decide) +
    odd 0 1 2 4 (by decide) + odd 0 1 3 4 (by decide) + odd 0 2 3 4 (by decide) + odd 1 2 3 4 (by decide)

end VanKampen
