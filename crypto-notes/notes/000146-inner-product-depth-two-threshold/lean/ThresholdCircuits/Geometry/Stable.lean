import Mathlib

/-!
# The cost per copy

For a subadditive function `p`, the ratio `p (n • σ) / n` converges, by Fekete's lemma. The limit is subadditive and
homogeneous.
-/

namespace ThresholdCircuits.Geometry

open Filter Topology

variable {M : Type} [AddCommMonoid M] {p q : M → ℝ}

/-- A nonnegative subadditive function on a monoid. -/
structure IsGauge (p : M → ℝ) : Prop where
  zero : p 0 = 0
  nonneg : ∀ σ, 0 ≤ p σ
  add_le : ∀ σ τ, p (σ + τ) ≤ p σ + p τ

/-- `q σ` is the limit of `p (n • σ) / n`. -/
def IsStableLimit (p q : M → ℝ) : Prop := ∀ σ, Tendsto (fun n : ℕ => p (n • σ) / n) atTop (𝓝 (q σ))

theorem IsGauge.nsmul_le (h : IsGauge p) (n : ℕ) (σ : M) : p (n • σ) ≤ n * p σ := by
  simpa using (Finset.range n).le_sum_of_subadditive p h.zero.le h.add_le fun _ => σ

theorem IsGauge.exists_stableLimit (h : IsGauge p) : ∃ q, IsStableLimit p q := by
  have sub (σ : M) : Subadditive fun n => p (n • σ) := fun m n => by
    simpa only [add_nsmul] using h.add_le (m • σ) (n • σ)
  refine ⟨fun σ => (sub σ).lim, fun σ => (sub σ).tendsto_lim ⟨0, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (h.nonneg _) n.cast_nonneg

namespace IsStableLimit

theorem le (lim : IsStableLimit p q) (h : IsGauge p) (σ : M) : q σ ≤ p σ :=
  le_of_tendsto (lim σ) ((eventually_gt_atTop 0).mono fun n hn => (div_le_iff₀' (Nat.cast_pos.2 hn)).2 (h.nsmul_le n σ))

theorem ge (lim : IsStableLimit p q) {σ : M} {c : ℝ} (h : ∀ n : ℕ, n * c ≤ p (n • σ)) : c ≤ q σ :=
  ge_of_tendsto (lim σ) ((eventually_gt_atTop 0).mono fun n hn => (le_div_iff₀' (Nat.cast_pos.2 hn)).2 (h n))

theorem nsmul (lim : IsStableLimit p q) (k : ℕ) (σ : M) : q (k • σ) = k * q σ := by
  refine tendsto_nhds_unique (lim _) ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using tendsto_const_div_atTop_nhds_zero_nat (p 0)
  have grows : Tendsto (fun n : ℕ => n * k) atTop atTop := tendsto_id.atTop_mul_const' hk
  refine (((lim σ).comp grows).const_mul (k : ℝ)).congr fun n => ?_
  simp only [Function.comp, mul_nsmul', Nat.cast_mul]
  rw [← div_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk.ne')]

theorem isGauge (lim : IsStableLimit p q) (h : IsGauge p) : IsGauge q where
  zero := by simpa using lim.nsmul 0 0
  nonneg σ := lim.ge fun n => by simpa using h.nonneg _
  add_le σ τ := le_of_tendsto_of_tendsto' (lim _) ((lim σ).add (lim τ)) fun n => by
    rw [← add_div, nsmul_add]
    exact div_le_div_of_nonneg_right (h.add_le _ _) n.cast_nonneg

/-- Any slope above the limit bounds `p (n • σ)` up to a constant. -/
theorem exists_line (lim : IsStableLimit p q) (h : IsGauge p) {σ : M} {c : ℝ} (lt : q σ < c) :
    ∃ C, ∀ n : ℕ, p (n • σ) ≤ n * c + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((lim σ).eventually_lt_const lt)
  refine ⟨N * p σ, fun n => ?_⟩
  rcases le_or_gt n N with hn | hn
  · have := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn : (n : ℝ) ≤ N) (h.nonneg σ)
    linarith [h.nsmul_le n σ, mul_nonneg (n.cast_nonneg (α := ℝ)) (((lim.isGauge h).nonneg σ).trans lt.le)]
  · have := (div_le_iff₀' (Nat.cast_pos.2 (by omega))).1 (hN n hn.le).le
    linarith [mul_nonneg (N.cast_nonneg (α := ℝ)) (h.nonneg σ)]

end IsStableLimit

end ThresholdCircuits.Geometry
