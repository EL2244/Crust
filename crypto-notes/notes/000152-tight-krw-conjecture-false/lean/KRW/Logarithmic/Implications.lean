import KRW.Formulas.Counting

/-! # How the readings of the conjecture imply one another (Proposition 11.4) -/

noncomputable section

namespace KRW

open Filter Measure

variable {ι : Type} {M : Measure} {V : Version} {c : ℝ}

theorem Version.Allows.total {g : PartialFn ι} (h : Version.total.Allows g) :
    ∃ G : BoolFn ι, G.NonConstant ∧ g = G.toPartial := by
  have defined (x : ι → Bool) : (g x).Dom := Set.eq_univ_iff_forall.1 (h.2 rfl) x
  obtain ⟨x, _, hx⟩ := h.1 true
  obtain ⟨y, _, hy⟩ := h.1 false
  exact ⟨fun x => (g x).get (defined x), ⟨x, y, by simp [hx, hy]⟩, funext fun x => (Part.some_get _).symm⟩

/-- A partial function of positive measure is not constant. -/
theorem allows_of_pos [Finite ι] {g : PartialFn ι} (h : 0 < M.ofPartial g) : Version.mayBePartial.Allows g := by
  refine ⟨fun b => by_contra fun missed => h.not_ge (ofPartial_le_iff.2 ⟨_, .const le_rfl (b = false), fun x c hc => ?_⟩), nofun⟩
  have : c ≠ b := fun e => missed ⟨x, e ▸ hc⟩
  grind

theorem Conjecture.fractions (h : Conjecture M (fun mn => c * lg mn) V) : Fractions M V :=
  ⟨1, 1, c, zero_le_one, zero_le_one, by norm_num, fun m n f g hf hg => by simpa using h m n f g hf hg⟩

/-- **Proposition 11.4(a).** -/
theorem Fractions.minimum (h : Fractions M V) : Minimum M V := by
  obtain ⟨α, β, c, hα, hβ, sum, h⟩ := h
  refine ⟨α + β - 1, by linarith, c, fun m n f g hf hg => ?_⟩
  linarith [h m n f g hf hg, mul_le_mul_of_nonneg_left (min_le_left (M.of f) (M.ofPartial g)) hα,
    mul_le_mul_of_nonneg_left (min_le_right (M.of f) (M.ofPartial g)) hβ]

/-- The case `f = g`. -/
theorem Minimum.selfComposition (h : Minimum M V) : SelfComposition M .total := by
  obtain ⟨ε, hε, c, h⟩ := h
  refine ⟨ε, hε, 2 * c, fun n g hg => ?_⟩
  obtain ⟨G, hG, rfl⟩ := hg.total
  have := h n n G _ hG (hG.allowed V)
  simp only [ofPartial_toPartial, min_self, ← sq, lg_pow, Nat.cast_ofNat] at this ⊢
  linarith

/-- **Proposition 11.4(b).** It is enough that on top of every `g`, some deep `f` adds a fraction of its measure. -/
theorem everyInner_of_deep_outer {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ) (g : PartialFn (Fin n)), V.Allows g → ∃ f : BoolFn (Fin m),
      m / 2 ≤ M.of f ∧ ε * M.of f + M.ofPartial g - c * lg (m * n) ≤ M.ofPartial (f.toPartial ⋄ₚ g)) : EveryInner M V := by
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ > 0, ε = 4 * (|c| + 1) * δ := ⟨ε / (4 * (|c| + 1)), by positivity, by field_simp⟩
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, eventually_lg_le hε (4 * |c|)] with m h small n g short hg
  obtain ⟨f, deep, adds⟩ := h n g hg
  have loss : c * lg (m * n) ≤ |c| * (lg m + δ * m) :=
    mul_le_mul (le_abs_self c) (by linarith [lg_mul_le m n]) (lg_nonneg _) (abs_nonneg c)
  exact ⟨f, by linarith [mul_le_mul_of_nonneg_left deep hε.le]⟩

/-- Among half of all functions there is a deep one. -/
theorem RandomOuter.everyInner (h : RandomOuter M V) : EveryInner M V := by
  obtain ⟨ε, hε, c, h⟩ := h
  refine everyInner_of_deep_outer (c := c) hε ?_
  filter_upwards [h, forRandom_le_of M one_half_pos, eventually_ge_atTop 2] with m half deep hm n g hg
  have rare : (1 : ℝ) / 2 ^ m ≤ 1 / 2 ^ 2 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two hm)
  obtain ⟨f, adds, deep⟩ := Law.exists_of_pr_pos _ (lt_of_lt_of_le (by linarith)
    ((sub_le_sub_right (add_le_add (half n g hg) deep) 1).trans (Law.le_pr_and _ _ _)))
  exact ⟨f, by linarith, adds⟩

/-- (Every-inner) for inner functions on at most `2^(ε m^e)` bits. The case `e < 1` covers larger losses. -/
def EveryShortInner (M : Measure) (e : ℝ) (V : Version) : Prop :=
  ∃ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ) (g : PartialFn (Fin n)), lg n ≤ ε * (m : ℝ) ^ e → V.Allows g →
    ∃ f : BoolFn (Fin m), M.ofPartial g + ε * m ≤ M.ofPartial (f.toPartial ⋄ₚ g)

theorem EveryInner.short (h : EveryInner M V) : EveryShortInner M 1 V := by
  simpa only [EveryInner, EveryShortInner, Real.rpow_one] using h

theorem Conjecture.short {a : ℝ} (h : Conjecture M (fun mn => c * lg mn ^ a) V) (ha : 1 ≤ a) : EveryShortInner M a⁻¹ V := by
  have a0 : 0 < a := by linarith
  obtain ⟨ε, hε, quarter⟩ : ∃ ε > (0 : ℝ), 4 * (|c| + 1) * ε = 1 := ⟨1 / (4 * (|c| + 1)), by positivity, by field_simp⟩
  refine ⟨ε, hε, ?_⟩
  filter_upwards [exists_le_of M one_half_pos, eventually_lg_le_rpow (inv_pos.2 a0) hε 1, eventually_gt_atTop 0]
    with m ⟨f, deep⟩ small hm n g short hg
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have loss : lg (m * n) ^ a ≤ 2 * ε * m := calc
    _ ≤ (2 * ε * (m : ℝ) ^ a⁻¹) ^ a := Real.rpow_le_rpow (lg_nonneg _) (by linarith [lg_mul_le m n]) a0.le
    _ = (2 * ε) ^ a * m := by rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow m0.le a0.ne']
    _ ≤ (2 * ε) ^ (1 : ℝ) * m := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith [mul_nonneg (abs_nonneg c) hε.le]) ha) m0.le
    _ = 2 * ε * m := by rw [Real.rpow_one]
  have adds := h m n f g (nonConstant_of_pos (M := M) (by linarith)) hg
  refine ⟨f, ?_⟩
  linarith [mul_le_mul (le_abs_self c) loss (by positivity) (abs_nonneg c), congrArg (· * (m : ℝ)) quarter, mul_pos hε m0]

end KRW
