import ThresholdCircuits.Geometry.EightPoint
import ThresholdCircuits.Geometry.Stable

/-!
# The parallelogram law

A seminorm that satisfies the eight-point inequality is Euclidean. Let two very long wires cross in the directions
`x + z` and `x - z`, and redraw them once along `x` and once along `z`. Together the two drawings save a step `x + z` on
the first wire and a step `x - z` on the second.
-/

namespace ThresholdCircuits.Geometry

open Filter Topology

variable {G : Type} [AddCommGroup G] {ν N : G → ℝ}

/-- Far out in the direction `x + z`, the two steps `x` and `z` together save almost the length of `x + z`. -/
theorem IsGauge.exists_saving (gauge : IsGauge N) (hom : ∀ (n : ℕ) g, N (n • g) = n * N g) (x z : G) {c : ℝ}
    (lt : c < N (x + z)) : ∃ A, c < 2 * N A - N (A - x) - N (A - z) := by
  by_contra! no
  -- The Busemann function of the direction `x + z`.
  have busemann (g : G) : ∃ h, Tendsto (fun R : ℕ => N (R • (x + z) + g) - R * N (x + z)) atTop (𝓝 h) := by
    refine ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun R => ?_) ⟨-N (-g), Set.forall_mem_range.2 fun R => ?_⟩⟩
    · rw [succ_nsmul, add_right_comm, Nat.cast_succ]
      linarith [gauge.add_le (R • (x + z) + g) (x + z)]
    · have := gauge.add_le (R • (x + z) + g) (-g)
      rw [add_neg_cancel_right, hom] at this
      linarith
  choose h lim using busemann
  have step (g : G) : h g - h (g - x) ≤ N x :=
    le_of_tendsto' ((lim g).sub (lim (g - x))) fun R => by
      have := gauge.add_le (R • (x + z) + (g - x)) x
      rw [add_assoc, sub_add_cancel] at this
      linarith
  have convex (g : G) : 2 * h g - h (g - x) - h (g + x) ≤ c - N (x + z) :=
    le_of_tendsto' (((((lim g).const_mul 2).sub (lim (g - x))).comp (tendsto_add_atTop_nat 1)).sub (lim (g + x)))
      fun R => by
      have := no ((R + 1) • (x + z) + g)
      rw [show (R + 1) • (x + z) + g - z = R • (x + z) + (g + x) by rw [succ_nsmul]; abel, add_sub_assoc] at this
      simp only [Function.comp, Nat.cast_succ]
      linarith
  -- Its steps along `x` are bounded, yet each exceeds the previous one by a constant.
  have grows (k : ℕ) : ∃ g, h 0 - h (0 - x) + k * (N (x + z) - c) ≤ h g - h (g - x) := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨g, hg⟩ := ih
      exact ⟨g + x, by rw [add_sub_cancel_right, Nat.cast_succ]; linarith [convex g]⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((N x - (h 0 - h (0 - x))) / (N (x + z) - c))
  obtain ⟨g, hg⟩ := grows k
  linarith [(div_lt_iff₀ (sub_pos.2 lt)).1 hk, step g]

/-- The invariant distance given by `ν` satisfies the eight-point inequality. -/
def IsEightPointNorm (ν : G → ℝ) : Prop := IsEightPoint fun g g' => ν (g' - g)

namespace IsEightPointNorm

theorem isGauge (h : IsEightPointNorm ν) : IsGauge ν :=
  ⟨by simpa using h.1.self 0, fun g => by simpa using h.1.nonneg 0 g,
    fun g g' => by simpa using h.1.triangle 0 g (g + g')⟩

theorem stableLimit (h : IsEightPointNorm ν) (lim : IsStableLimit ν N) : IsEightPointNorm N :=
  IsEightPoint.of_tendsto (f := fun (n : ℕ) g g' => (n : ℝ)⁻¹ * ν (n • g' - n • g))
    ((eventually_gt_atTop 0).mono fun n hn => (IsEightPoint.comp h (n • ·)).const_mul (inv_pos.2 (Nat.cast_pos.2 hn)))
    fun g g' => (lim (g' - g)).congr fun n => by rw [nsmul_sub, div_eq_inv_mul]

/-- **The parallelogram law.** The other direction is the case of `x + z` and `x - z`. -/
theorem parallelogram (h : IsEightPointNorm N) (hom : ∀ (n : ℕ) g, N (n • g) = n * N g) (x z : G) :
    N (x + z) ^ 2 + N (x - z) ^ 2 ≤ 2 * N x ^ 2 + 2 * N z ^ 2 := by
  have symm (g g' : G) : N (g' - g) = N (g - g') := h.1.symm g g'
  have double (g : G) : N (-g - g) = 2 * N g := by rw [symm, sub_neg_eq_add, ← two_nsmul, hom]; rfl
  have saves (A z : G) :
      saving (fun g g' => N (g' - g)) A (-A) x (-x) z (-z) = 2 * (2 * N A - N (A - x) - N (A - z)) := by
    simp only [saving, double, neg_sub_neg, symm A x, symm A z]
    ring
  refine le_of_not_gt fun gt => ?_
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (sub_pos.2 gt) (2 * (N (x + z) + N (x - z)))
  obtain ⟨A, hA⟩ := h.isGauge.exists_saving hom x z (sub_lt_self _ pos)
  obtain ⟨B, hB⟩ := h.isGauge.exists_saving hom x (-z) (sub_lt_self _ pos)
  have eight := h.2 A B (-A) (-B) x (-x) z (-z) _ _ (h.isGauge.nonneg (x + z)) (h.isGauge.nonneg (x - z))
  have savesB := saves B (-z)
  rw [neg_neg] at savesB
  rw [← sub_eq_add_neg] at hB
  simp only [saves, savesB, double] at eight
  linarith [mul_le_mul_of_nonneg_left hA.le (h.isGauge.nonneg (x + z)),
    mul_le_mul_of_nonneg_left hB.le (h.isGauge.nonneg (x - z))]

/-- The law of cosines. The hypotheses say that `a` is the inner product with `v`, and that `b` has norm at most 1. -/
theorem cosines (h : IsEightPointNorm ν) (a b : G →+ ℝ) {W : ℝ} (ha : ∀ g, a g ≤ W * ν g) (hb : ∀ g, b g ≤ ν g)
    {v : G} (short : ν v ≤ W) (tight : W ^ 2 ≤ a v) (w : G) : b w ^ 2 ≤ ν (w - v) ^ 2 + 2 * a w := by
  obtain ⟨N, lim⟩ := h.isGauge.exists_stableLimit
  have hN := h.stableLimit lim
  have symm (g g' : G) : N (g' - g) = N (g - g') := hN.1.symm g g'
  have stable (a : G →+ ℝ) (W : ℝ) (ha : ∀ g, a g ≤ W * ν g) (g : G) : a g ≤ W * N g :=
    ge_of_tendsto ((lim g).const_mul W) ((eventually_gt_atTop 0).mono fun n hn => by
      rw [← mul_div_assoc, le_div_iff₀' (Nat.cast_pos.2 hn), ← nsmul_eq_mul, ← map_nsmul]
      exact ha _)
  have below (g : G) : N g ^ 2 ≤ ν g ^ 2 := pow_le_pow_left₀ (hN.isGauge.nonneg g) (lim.le h.isGauge g) 2
  have hw : b w ^ 2 ≤ N w ^ 2 := by
    have le := stable b 1 (by simpa using hb)
    exact sq_le_sq' (by have := le (0 - w); rw [symm] at this; simp at this; linarith) (by simpa using le w)
  -- The sequence `d` is concave and stays above a line, so its first step is at least the slope of that line.
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, ∀ k, d k = N (w - k • v) ^ 2 - k ^ 2 * W ^ 2 := ⟨_, fun _ => rfl⟩
  have steps (k : ℕ) : d (k + 1) - d k ≤ d 1 - d 0 ∧ d k ≤ d 0 + k * (d 1 - d 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hN.parallelogram lim.nsmul (w - (k + 1) • v) v
      rw [sub_sub, ← succ_nsmul, show w - (k + 1) • v + v = w - k • v by rw [succ_nsmul]; abel] at this
      have e₁ := hd (k + 1)
      have e₂ := hd (k + 1 + 1)
      simp only [Nat.cast_succ] at e₁ e₂ ⊢
      exact ⟨by linarith [hd k, below v, pow_le_pow_left₀ (h.isGauge.nonneg v) short 2, ih.1], by linarith [ih.1, ih.2]⟩
  have line (k : ℕ) : -2 * k * a w ≤ d k := by
    have := stable a W ha (k • v - w)
    rw [symm, map_sub, map_nsmul, nsmul_eq_mul] at this
    linarith [hd k, mul_le_mul_of_nonneg_left this (k.cast_nonneg (α := ℝ)), sq_nonneg (N (w - k • v) - k * W),
      mul_le_mul_of_nonneg_left tight (sq_nonneg (k : ℝ))]
  have slope : -2 * a w ≤ d 1 - d 0 := le_of_not_gt fun gt => by
    obtain ⟨k, hk⟩ := exists_nat_gt (d 0 / (-2 * a w - (d 1 - d 0)))
    linarith [(div_lt_iff₀ (sub_pos.2 gt)).1 hk, line k, (steps k).2]
  simp only [hd, one_nsmul, zero_nsmul, sub_zero, Nat.cast_one, Nat.cast_zero] at slope
  linarith [below (w - v), sq_nonneg W]

end IsEightPointNorm

end ThresholdCircuits.Geometry
