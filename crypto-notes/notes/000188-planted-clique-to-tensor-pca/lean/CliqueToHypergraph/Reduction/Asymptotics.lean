import CliqueToHypergraph.Reduction.Sizes
import Shared.LinearAlgebra.GrowthTactic

/-!
# Which cliques to reduce from

For a strength `o(n ^ (P / 4))` a small constant `α` will do, once the assumption is restated with a constant in place
of `o(1)`. For cliques of size `√(N / lg N)` we take `α = (lg n) ^ (-2/5)`.
-/

noncomputable section

namespace CliqueToHypergraph

open Filter Topology

/-- Under the assumption, the exponent that it takes to find cliques of size `ε √N` cannot stay bounded as `ε → 0`. -/
theorem PlantedCliqueAssumption.exists_constant (hard : PlantedCliqueAssumption) (C : ℕ) :
    ∃ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ κ : ℕ, 1 ≤ κ → κ ≤ ε * √N → ¬ Findable N κ withClique (N ^ C) 0.9 := by
  classical
  by_contra none
  -- Otherwise pick one easy size for each `ε = 1 / (j + 1)`, and string them together.
  have easy (j : ℕ) : ∃ N ≥ j, ∃ κ : ℕ, 1 ≤ κ ∧ κ ≤ 1 / (j + 1) * √N ∧ Findable N κ withClique (N ^ C) 0.9 := by
    by_contra! all
    exact none ⟨_, by positivity, eventually_atTop.2 ⟨j, all⟩⟩
  choose N late k one_le small findable using easy
  let κ (M : ℕ) := if h : ∃ j, N j = M then k h.choose else 1
  have little : (fun M => (κ M : ℝ)) =o[atTop] fun M => √M := Asymptotics.isLittleO_iff.2 fun ε pos => by
    obtain ⟨J, hJ⟩ := exists_nat_gt (1 / ε)
    have tiny : ∀ᶠ M : ℕ in atTop, 1 ≤ ε * √M := by growth
    filter_upwards [tiny, eventually_gt_atTop ((Finset.range J).sup N)] with M tiny beyond
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    by_cases h : ∃ j, N j = M
    · have hj : (J : ℝ) ≤ h.choose := Nat.cast_le.2 <| not_lt.1 fun lt =>
        beyond.not_ge (h.choose_spec.ge.trans (Finset.le_sup (Finset.mem_range.2 lt)))
      simp only [κ, dite_eq_left h]
      refine (small _).trans ?_
      rw [h.choose_spec]
      exact mul_le_mul_of_nonneg_right ((one_div_le (by positivity) pos).2 (by linarith)) (Real.sqrt_nonneg _)
    · simpa only [κ, dite_eq_right h, Nat.cast_one] using tiny
  obtain ⟨j, never⟩ := eventually_atTop.1 <|
    hard κ (fun M => by simp only [κ]; split_ifs; exacts [one_le _, le_rfl]) little C
  have h : ∃ i, N i = N j := ⟨j, rfl⟩
  have found := findable h.choose
  rw [h.choose_spec] at found
  exact never (N j) (late j) (by simpa only [κ, dite_eq_left h] using found)

theorem le_ceil_div {α : ℝ} (pos : 0 < α) (le_one : α ≤ 1) (n : ℕ) : n ≤ ⌈n / α⌉₊ :=
  Nat.cast_le.1 ((le_div_self n.cast_nonneg pos le_one).trans (Nat.le_ceil _))

/-- The factor `2 ^ O((lg lg n)²)` is less than every power of `n`. -/
theorem eventually_rpow_le (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ (-(K * lg (lg n) ^ 2)) := by
  have slow : ∀ᶠ n : ℕ in atTop, K * lg (lg n) ^ 2 ≤ lg n * δ := by growth
  filter_upwards [slow, eventually_gt_atTop 0] with n slow pos
  conv_lhs => rw [← Real.two_rpow_logb (Nat.cast_pos.2 pos), ← Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- Cliques of size about `√(N / lg N)` are in the range of the reduction. They leave room for a hidden set of size
`√n / ln n`, and the signal fades only by `2 ^ O((lg lg n)²)`. -/
theorem eventually_sizes {κ : ℕ → ℕ} (size : Tendsto (fun N => κ N / √(N / lg N)) atTop (𝓝 1)) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ α, ∃ N ≥ n, Sizes K α n N (κ N) ∧ √n / Real.log n ≤ α * √n ∧
      (2 : ℝ) ^ (-(K * lg (lg n) ^ 2)) ≤ fading K α := by
  obtain ⟨N₀, near⟩ : ∃ N₀ : ℕ, ∀ N ≥ N₀, √(N / lg N) / 2 ≤ κ N ∧ κ N ≤ 2 * √(N / lg N) := eventually_atTop.1 <| by
    have pos : ∀ᶠ N : ℕ in atTop, 1 ≤ √(N / lg N) := by growth
    filter_upwards [pos, size.eventually (lt_mem_nhds one_half_lt_one), size.eventually (gt_mem_nhds one_lt_two)]
      with N pos low high
    rw [lt_div_iff₀ (by linarith)] at low
    rw [div_lt_iff₀ (by linarith)] at high
    exact ⟨by linarith, high.le⟩
  have estimates : ∀ᶠ n : ℕ in atTop, N₀ + 1 ≤ n ∧ 1 ≤ lg n ∧ K + 1 ≤ lg n ^ (2 / 5 : ℝ) ∧ K * lg (lg n) ^ 2 ≤ lg n ∧
      √n / Real.log n ≤ (1 / lg n ^ (2 / 5 : ℝ)) ^ 2 * √n ∧
      8 * (1 / lg n ^ (2 / 5 : ℝ)) * √n ≤ √(⌈n / (1 / lg n ^ (2 / 5 : ℝ))⌉₊ / lg ⌈n / (1 / lg n ^ (2 / 5 : ℝ))⌉₊) ∧
      √(⌈n / (1 / lg n ^ (2 / 5 : ℝ))⌉₊ / lg ⌈n / (1 / lg n ^ (2 / 5 : ℝ))⌉₊) ≤ √n := by growth
  filter_upwards [estimates] with n ⟨hn, one, small, large, hidden, dense, sparse⟩
  have exponent : lg (1 / (1 / lg n ^ (2 / 5 : ℝ))) = 2 / 5 * lg (lg n) := by
    rw [one_div_one_div, Real.logb_rpow_eq_mul_logb_of_pos (by linarith)]
  generalize lg n ^ (2 / 5 : ℝ) = x at *
  have hx : 1 ≤ x := by linarith [K.cast_nonneg (α := ℝ)]
  have pos : 0 < 1 / x := by positivity
  have le_one : 1 / x ≤ 1 := div_le_one_of_le₀ hx (by linarith)
  have hN := le_ceil_div pos le_one n
  obtain ⟨low, high⟩ := near _ (le_trans (by omega) hN)
  have nonneg : 0 ≤ K * lg (lg n) ^ 2 := by positivity
  refine ⟨_, _, hN, sizes_ceil pos le_one ?_ (by omega) (by rw [exponent]; linarith) (by linarith) (by linarith),
    hidden, ?_⟩
  · rw [mul_one_div]; exact div_le_one_of_le₀ (by linarith) (by linarith)
  · rw [fading_sq, fading, exponent]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)

end CliqueToHypergraph
