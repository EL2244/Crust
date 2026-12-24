import Shared.LinearAlgebra.Taylor
import TestableCodes.Stablest.Copula

/-!
# The inequality for one bit

Move `x` by `±a` and `y` by `±b`, with two random signs of correlation `ρ`. By Taylor's theorem the mean of the copula
changes by half the value at `(a, b)` of the Hessian, with its mixed term multiplied by `ρ`. So it does not increase, up
to an error that is much smaller than `a² + b²` if `a` and `b` are small.

De, Mossel and Neeman bound the error by third derivatives. We need no rate, so we use only that the second derivatives
are uniformly continuous.
-/

namespace TestableCodes.Stablest
open Filter Set

variable {ρ δ l u x y a b : ℝ}

/-! ## Differences of second order -/

/-- The points between `x - a` and `x + a`. -/
abbrev around (x a : ℝ) : Set ℝ := uIcc (x - a) (x + a)

theorem center_mem_around : x ∈ around x a := by grind [mem_uIcc]

theorem sq_sub_le_of_mem_around {t : ℝ} (ht : t ∈ around x a) : (t - x) ^ 2 ≤ a ^ 2 := by
  obtain ⟨lower, upper⟩ | ⟨lower, upper⟩ := mem_uIcc.1 ht <;>
    linarith [mul_nonneg (sub_nonneg.2 lower) (sub_nonneg.2 upper)]

/-- A bound on the second derivative bounds the second difference. -/
theorem second_difference_le {f f' f'' : ℝ → ℝ} {M : ℝ} (first : ∀ t ∈ around x a, HasDerivAt f (f' t) t)
    (second : ∀ t ∈ around x a, HasDerivAt f' (f'' t) t) (bound : ∀ t ∈ around x a, f'' t ≤ M) :
    f (x + a) + f (x - a) ≤ 2 * f x + M * a ^ 2 := by
  linarith [le_taylor_two first second bound center_mem_around left_mem_uIcc,
    le_taylor_two first second bound center_mem_around right_mem_uIcc]

/-- The mean value theorem for a rectangle: the mixed difference is the area times a value of the mixed derivative. -/
theorem exists_mixed_difference_eq {J J₁ J₁₂ : ℝ → ℝ → ℝ}
    (first : ∀ s ∈ around x a, ∀ t ∈ around y b, HasDerivAt (J · t) (J₁ s t) s)
    (second : ∀ s, ∀ t ∈ around y b, HasDerivAt (J₁ s) (J₁₂ s t) t) :
    ∃ s ∈ around x a, ∃ t ∈ around y b,
      J (x + a) (y + b) - J (x + a) (y - b) - (J (x - a) (y + b) - J (x - a) (y - b)) = 4 * a * b * J₁₂ s t := by
  obtain ⟨s, hs, across⟩ := exists_sub_eq_mul_of_hasDerivAt fun s hs =>
    (first s hs _ right_mem_uIcc).fun_sub (first s hs _ left_mem_uIcc)
  obtain ⟨t, ht, up⟩ := exists_sub_eq_mul_of_hasDerivAt (second s)
  exact ⟨s, hs, t, ht, by rw [across, up]; ring⟩

/-- Away from the edges of the unit square, a continuous function is uniformly continuous and bounded. One inequality
covers both the near points and the far ones. -/
theorem eventually_abs_sub_le {H : ℝ → ℝ → ℝ} (cont : ContinuousOn H.uncurry (Ioo 0 1 ×ˢ Ioo 0 1))
    (inside : Icc l u ⊆ Ioo 0 1) (hδ : 0 < δ) :
    ∀ᶠ C in atTop, ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, ∀ s ∈ Icc l u, ∀ t ∈ Icc l u,
      |H s t - H x y| ≤ δ + C * ((s - x) ^ 2 + (t - y) ^ 2) := by
  have compact : IsCompact (Icc l u ×ˢ Icc l u) := isCompact_Icc.prod isCompact_Icc
  replace cont := cont.mono (prod_mono inside inside)
  obtain ⟨r, hr, uniform⟩ := compact.exists_forall_dist_lt cont hδ
  obtain ⟨M, bounded⟩ := compact.exists_bound_of_continuousOn cont
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (2 * M / r ^ 2)] with C nonneg large x hx y hy s hs t ht
  obtain near | far := lt_or_ge (dist (s, t) (x, y)) r
  · exact (uniform (s, t) ⟨hs, ht⟩ (x, y) ⟨hx, hy⟩ near).le.trans (le_add_of_nonneg_right (by positivity))
  have apart : r ^ 2 ≤ (s - x) ^ 2 + (t - y) ^ 2 := by
    obtain far | far : r ≤ |s - x| ∨ r ≤ |t - y| := le_max_iff.1 far
    all_goals linarith [(pow_le_pow_left₀ hr.le far 2).trans_eq (sq_abs _), sq_nonneg (s - x), sq_nonneg (t - y)]
  have here : |H x y| ≤ M := bounded (x, y) ⟨hx, hy⟩
  have there : |H s t| ≤ M := bounded (s, t) ⟨hs, ht⟩
  linarith [abs_sub (H s t) (H x y), (div_le_iff₀ (pow_pos hr 2)).1 large, mul_le_mul_of_nonneg_left apart nonneg]

/-! ## The inequality -/

/-- The mean of `J (x ± a, y ± b)` over two uniform signs with correlation `ρ`. -/
noncomputable def twoPointMean (ρ : ℝ) (J : ℝ → ℝ → ℝ) (x a y b : ℝ) : ℝ :=
  (1 + ρ) / 4 * (J (x + a) (y + b) + J (x - a) (y - b)) + (1 - ρ) / 4 * (J (x + a) (y - b) + J (x - a) (y + b))

/-- If the second derivatives vary by at most `ω` on the rectangle, then the error is at most `ω (a² + b²)`. -/
theorem twoPointMean_copula_le {ω : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : |ρ| < 1) (hx : around x a ⊆ Ioo 0 1)
    (hy : around y b ⊆ Ioo 0 1)
    (steady : ∀ s ∈ around x a, ∀ t ∈ around y b, |copula₁₁ ρ s t - copula₁₁ ρ x y| ≤ ω ∧
      |copula₁₁ ρ t s - copula₁₁ ρ y x| ≤ ω ∧ |copula₁₂ ρ s t - copula₁₂ ρ x y| ≤ ω) :
    twoPointMean ρ (copula ρ) x a y b ≤ copula ρ x y + ω * (a ^ 2 + b ^ 2) := by
  -- The mean, less the value at the center, is a combination of three second differences and one mixed difference.
  have across (t : ℝ) (ht : t ∈ around y b) :
      copula ρ (x + a) t + copula ρ (x - a) t ≤ 2 * copula ρ x t + (copula₁₁ ρ x y + ω) * a ^ 2 :=
    second_difference_le (fun s hs => hasDerivAt_copula hρ (hx hs) (hy ht))
      (fun s hs => hasDerivAt_copula₁_left (hx hs)) fun s hs => by linarith [le_of_abs_le (steady s hs t ht).1]
  have up : copula ρ (y + b) x + copula ρ (y - b) x ≤ 2 * copula ρ y x + (copula₁₁ ρ y x + ω) * b ^ 2 :=
    second_difference_le (fun t ht => hasDerivAt_copula hρ (hy ht) (hx center_mem_around))
      (fun t ht => hasDerivAt_copula₁_left (hy ht))
      fun t ht => by linarith [le_of_abs_le (steady x center_mem_around t ht).2.1]
  obtain ⟨s, hs, t, ht, mixed⟩ := exists_mixed_difference_eq (J := copula ρ) (J₁₂ := copula₁₂ ρ)
    (fun s hs t ht => hasDerivAt_copula hρ (hx hs) (hy ht)) fun s t ht => hasDerivAt_copula₁_right (hy ht)
  have drift : |ρ * (copula₁₂ ρ s t - copula₁₂ ρ x y)| ≤ ω := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hρ.le).trans (steady s hs t ht).2.2
  have mixed_error : 2 * a * b * (ρ * (copula₁₂ ρ s t - copula₁₂ ρ x y)) ≤ ω * (a ^ 2 + b ^ 2) := by
    obtain ⟨lower, upper⟩ := abs_le.1 drift
    linarith [mul_le_mul_of_nonneg_right lower (sq_nonneg (a - b)),
      mul_le_mul_of_nonneg_right upper (sq_nonneg (a + b))]
  -- Their main terms add up to the Hessian.
  rw [copula_comm hρ.le (y + b), copula_comm hρ.le (y - b), copula_comm hρ.le y] at up
  rw [twoPointMean]
  linarith [across _ right_mem_uIcc, across _ left_mem_uIcc, congrArg (ρ * ·) mixed, hessian_nonpos hρ₀ hρ x y a b]

/-- `J` is **nearly concave** on `[l, u]` for the correlation `ρ`, with the error `δ a² + C a⁴` for a move by `±a`. -/
def NearlyConcave (ρ δ C l u : ℝ) (J : ℝ → ℝ → ℝ) : Prop :=
  ∀ x a y b, around x a ⊆ Icc l u → around y b ⊆ Icc l u →
    twoPointMean ρ J x a y b ≤ J x y + (δ * a ^ 2 + C * a ^ 4) + (δ * b ^ 2 + C * b ^ 4)

/-- **The copula is nearly concave** away from `0` and `1`, with `δ` as small as we like. -/
theorem copula_nearlyConcave (hρ₀ : 0 ≤ ρ) (hρ : |ρ| < 1) (inside : Icc l u ⊆ Ioo 0 1) (hδ : 0 < δ) :
    ∃ C > 0, NearlyConcave ρ δ C l u (copula ρ) := by
  obtain ⟨C, pos, pure, mixed⟩ := ((eventually_gt_atTop 0).and
    ((eventually_abs_sub_le (continuousOn_copula₁₁ ρ) inside hδ).and
      (eventually_abs_sub_le (continuousOn_copula₁₂ ρ) inside hδ))).exists
  refine ⟨2 * C, by linarith, fun x a y b hx hy => ?_⟩
  refine (twoPointMean_copula_le (ω := δ + C * (a ^ 2 + b ^ 2)) hρ₀ hρ (hx.trans inside) (hy.trans inside) ?_).trans
    (by linarith [mul_nonneg pos.le (sq_nonneg (a ^ 2 - b ^ 2))])
  intro s hs t ht
  have near := mul_le_mul_of_nonneg_left (add_le_add (sq_sub_le_of_mem_around hs) (sq_sub_le_of_mem_around ht)) pos.le
  refine ⟨?_, ?_, ?_⟩
  · linarith [pure x (hx center_mem_around) y (hy center_mem_around) s (hx hs) t (hy ht)]
  · linarith [pure y (hy center_mem_around) x (hx center_mem_around) t (hy ht) s (hx hs)]
  · linarith [mixed x (hx center_mem_around) y (hy center_mem_around) s (hx hs) t (hy ht)]

end TestableCodes.Stablest
