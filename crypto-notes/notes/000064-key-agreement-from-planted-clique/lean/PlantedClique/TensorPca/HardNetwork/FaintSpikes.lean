import PlantedClique.TensorPca.LowDegrees.Faint

/-!
# Spikes that are polynomially below the threshold are faint

This is the one use of (Odd-order) in Lemma 14.10. The paper cites Lemma 14.9 here, and we use a step of its proof,
`faint_of_tame`.

A uniform unit vector of dimension `m` is tame over any dimension `n` that is an even root of `m`, with a weight of
about `m ^ (-1/4)`. So a spike of any order, which is below its threshold by a factor `m ^ δ`, has a weight of about
`m ^ (-δ)`. We take for `n` so high a root that this is less than `1 / n²`.
-/

noncomputable section

namespace PlantedClique.Pca.HardNetwork

open CliqueToHypergraph Filter Finset Matrix

variable {E : Type} [Fintype E] {m n p : ℕ} {δ : ℝ}

/-- Spikes of order `d` and of the strengths `t e`, side by side. They all have the same uniform secret. -/
def commonSpikes (m d : ℕ) (t : E → ℝ) : Random (E × (Fin d → Fin m) → ℝ) :=
  (sphere (Fin m)).map fun v q => t q.1 * ∏ l, v (q.2 l)

/-- They are tame over the dimension `n`, if `n ^ (2 p) ≤ m`. -/
theorem tame_commonSpikes (hn : 0 < n) (root : n ^ (2 * p) ≤ m) (t : E → ℝ) (d : ℕ) :
    Tame n (d * p) (l2Norm t * (1 / √n ^ p) ^ d) (commonSpikes m d t) := by
  have product := (Tame.pure t).tensor ((Tame.sphere (I := Fin m) (j := p) (by simpa using root) hn).power d)
  rwa [zero_add, Random.pure_bind t, Random.map_map] at product

/-- Over a high enough root, spikes that are polynomially below the threshold have a small weight. -/
theorem exists_high_root (E : Type) [Fintype E] (d : ℕ) (hδ : 0 < δ) : ∃ p > 0, ∀ᶠ n : ℕ in atTop,
    ∀ (m : ℕ) (t : E → ℝ), n ^ (2 * p) ≤ m → m ≤ (n + 1) ^ (2 * p) → (∀ e, |t e| ≤ (m : ℝ) ^ (d / 4 - δ : ℝ)) →
      Tame n (d * p) (1 / (n * √n)) (commonSpikes m d t) := by
  obtain ⟨p, high⟩ := exists_nat_gt (1 / δ)
  refine ⟨p, Nat.cast_pos.1 ((one_div_pos.2 hδ).trans high), ?_⟩
  rw [div_lt_iff₀ hδ] at high
  have light (k : ℕ) : ∀ᶠ n : ℕ in atTop,
      √k * ((((n + 1) ^ (2 * p) : ℕ) : ℝ) ^ (d / 4 : ℝ) / ((n ^ (2 * p) : ℕ) : ℝ) ^ δ) * (1 / √n ^ p) ^ d
        ≤ 1 / (n * √n) := by growth
  filter_upwards [light (Fintype.card E), eventually_gt_atTop 0] with n light hn m t below above weak
  have each (e : E) : |t e| ≤ (((n + 1) ^ (2 * p) : ℕ) : ℝ) ^ (d / 4 : ℝ) / ((n ^ (2 * p) : ℕ) : ℝ) ^ δ := by
    grw [weak, Real.rpow_sub (Nat.cast_pos.2 ((Nat.pow_pos hn).trans_le below))]
    gcongr
  refine (tame_commonSpikes hn below t d).mono le_rfl ?_
  grw [l2Norm_le_sqrt_card_mul (v := t) (by positivity) each, light]

/-- What holds for all large `n` holds for the roots of all large `m`. -/
private theorem eventually_root {Q : ℕ → Prop} (pos : p ≠ 0) (h : ∀ᶠ n in atTop, Q n) :
    ∀ᶠ m in atTop, ∃ n, Q n ∧ n ^ p ≤ m ∧ m ≤ (n + 1) ^ p := by
  obtain ⟨n₀, large⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (n₀ ^ p)] with m hm
  exact ⟨p.nthRoot m, large _ ((Nat.le_nthRoot_iff pos).2 hm), Nat.pow_nthRoot_le (.inl pos),
    (Nat.lt_pow_nthRoot_add_one pos m).le⟩

/-- **Hardness at high orders gives hardness at every order `d`,** polynomially below the threshold `m ^ (d/4)`. Signs
whose means are a few such spikes, with one uniform secret, are faint. -/
theorem faint_spikes (odd : HardAtOddOrders) (E : Type) [Fintype E] (d C : ℕ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ t : E → ℝ, (∀ e, |t e| ≤ (m : ℝ) ^ (d / 4 - δ : ℝ)) → Faint (m ^ C)
      ((sphere (Fin m)).mixture fun v => signs fun q : E × (Fin d → Fin m) => t q.1 * ∏ l, v (q.2 l)) := by
  obtain ⟨p, pos, tame⟩ := exists_high_root E d hδ
  -- What is polynomial in `m` is polynomial in its root.
  obtain ⟨K, sizes⟩ : ∃ K, ∀ n m, 2 ≤ n → m ≤ (n + 1) ^ (2 * p) → Fintype.card E * m ^ d + m ^ C ≤ n ^ K := by
    apply Exists.intro
    intro n m hn above
    calc _ ≤ Fintype.card E * ((n + 1) ^ (2 * p)) ^ d + ((n + 1) ^ (2 * p)) ^ C := by gcongr
      _ ≤ _ := by poly_size
  have large := (faint_of_tame odd (d * p) K).and (tame.and (eventually_ge_atTop 2))
  filter_upwards [eventually_root (p := 2 * p) (by omega) large, eventually_gt_atTop 0]
    with m ⟨n, ⟨faint, tame, hn⟩, below, above⟩ hm t weak f test
  have sizes := sizes n m hn above
  have faint : Faint (n ^ K) ((commonSpikes m d t).mixture signs) :=
    faint _ _ (by simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; omega) (tame m t below above weak)
  have small := faint.mono (Nat.pow_pos hm) (by omega) f test
  rw [Random.ex_mixture, commonSpikes, Random.ex_map] at small
  rwa [Random.ex_mixture]

end PlantedClique.Pca.HardNetwork
