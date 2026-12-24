import PlantedClique.Hardness.HardPattern.Counting
import PlantedClique.Hardness.HardPattern.MeanCount

/-!
# If no pattern is hard, a clique can be detected

Running the counter of a random pattern estimates the mean count, and the mean count is close to the contribution of the
clique. The size of the circuit has an exponent that does not grow with the number of nodes, while its error falls very
fast. We bound the error by Markov's inequality, where the paper uses Chebyshev's.
-/

noncomputable section

namespace PlantedClique.Pattern

open CliqueToHypergraph Complexity Filter Finset

variable {v m : ℕ}

/-- A random circuit of size `Z` tells uniform matrices from matrices with between `c √m` and `√m` clique points at each
node. In both cases it errs with probability at most `δ`. -/
structure Detects (Z : ℕ) (c δ : ℝ) (detect : ((complete v).Cell m → Bool) → Law Bool) : Prop where
  small : RandomCirc Z detect
  noise : ((unif _).bind detect).pr (· = true) ≤ δ
  clique : ∀ K : PointSets v m, (∀ u, c * √m ≤ #(K u)) → (∀ u, #(K u) ≤ √m) →
    (((complete v).matrices K).bind detect).pr (· = false) ≤ δ

/-- By Step 1, the counter of a random pattern estimates the mean count. -/
private theorem exists_mean_counter (assumption : PlantedCliqueAssumption) (hv : 1 ≤ v) (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, (∀ H : Pattern v, ¬H.IsHard C m) →
      ∃ g, Tossable (m ^ (C + 2)) g ∧ ∀ K : PointSets v m, (∀ u, #(K u) ≤ √m) →
        (((complete v).matrices K).ex fun z => |(m : ℝ) ^ (C + 3) * g z - meanCount z|) ≤ 1 / m := by
  filter_upwards [eventually_all.2 fun b => (ofCoins b).exists_counter assumption hv C] with m counters easy
  choose g small accurate using fun b => counters b (easy _)
  refine ⟨fun z => (unif _).ex fun b => g b fun q => z ((ofCoins b).toComplete q.1, q.2),
    .mix _ fun b => (small b).rewire (by fun_prop), fun K sizes => ?_⟩
  -- The error of the mean is at most the mean of the errors.
  simp only [← Law.ex_const_mul]
  refine (Law.ex_mono _ fun z => Law.abs_ex_sub_le _ fun _ => le_rfl).trans ?_
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun b => ?_
  simpa only [countError, ← matrices_map_toComplete (ofCoins b), Law.ex_map] using accurate b K sizes

/-- By Step 2 it estimates the contribution of the clique, to within about the standard deviation `σ` of the mean
count. -/
private theorem exists_clique_estimator (assumption : PlantedCliqueAssumption) (hv : 1 ≤ v) (C : ℕ) {σ : ℝ}
    (pos : 0 < σ) (variance : (1 / 2) ^ v.choose 2 ≤ σ ^ 2) : ∀ᶠ m : ℕ in atTop, (∀ H : Pattern v, ¬H.IsHard C m) →
      ∃ g, Tossable (m ^ (C + 2)) g ∧ ∀ K : PointSets v m, (∀ u, #(K u) ≤ √m) →
        (((complete v).matrices K).ex fun z => |(m : ℝ) ^ (C + 3) * g z - plantedCount K|) ≤ 2 * σ := by
  have estimates : ∀ᶠ m : ℕ in atTop, 0 < m ∧ 1 / m ≤ σ / 2 ∧ (v + 1) * (√m * (2 * m) ^ v) / m ^ (v + 1) ≤ σ ^ 2 := by
    growth
  filter_upwards [exists_mean_counter assumption hv C, estimates] with m counter ⟨hm, negligible, few⟩ easy
  obtain ⟨g, test, counted⟩ := counter easy
  refine ⟨g, test, fun K sizes => ?_⟩
  have measured : (((complete v).matrices K).ex fun z => |meanCount z - plantedCount K|) ≤ 3 / 2 * σ := by
    refine (Law.ex_abs_le_sqrt_ex_sq _ _).trans ((Real.sqrt_le_left (by positivity)).2 ?_)
    linarith only [ex_meanCount_sub_sq_le K hv hm sizes, variance, few, sq_nonneg σ]
  refine (Law.ex_mono _ fun z => abs_sub_le _ (meanCount z) _).trans ?_
  rw [Law.ex_add]
  linarith only [counted K sizes, measured, negligible]

/-- Suppose that `B` times a test estimates a number `a`, with a mean error that is much smaller than `h`. Then a random
circuit tells `a = 0` from `a ≥ h`. -/
private theorem exists_decision : ∃ d : ℕ, ∀ (X : Type) [Bits X] (Z : ℕ) (g : X → ℝ) (B h δ : ℝ), 2 ≤ Z →
    Tossable Z g → 0 < B → 0 < h → 1 / Z ≤ δ / 2 → 1 / Z ≤ h / 4 / B → ∃ above : X → Law Bool,
    RandomCirc (Z ^ d) above ∧ ∀ (μ : Law X) (a : ℝ), (μ.ex fun z => |B * g z - a|) ≤ δ * h / 8 →
      (a = 0 → (μ.bind above).pr (· = true) ≤ δ) ∧ (h ≤ a → (μ.bind above).pr (· = false) ≤ δ) := by
  obtain ⟨d, distinguish⟩ := exists_distinguisher
  refine ⟨d, fun X _ Z g B h δ hZ test hB pos sure fine => ?_⟩
  obtain ⟨above, small, correct⟩ := distinguish X Z g (h / 4 / B) (3 * (h / 4) / B) hZ test
    (by rw [mul_div_assoc]; linarith only [fine])
  refine ⟨above, small, fun μ a accurate => ?_⟩
  -- By Markov's inequality the estimate is mostly within `h / 4` of `a`.
  have far : (μ.pr fun z => h / 4 < |B * g z - a|) ≤ δ / 2 :=
    (μ.pr_gt_le (fun _ => abs_nonneg _) (by positivity)).trans ((div_le_iff₀ (by positivity)).2 (by linarith))
  refine ⟨fun zero => ?_, fun large => ?_⟩
  · have high : μ.pr (h / 4 / B < g ·) ≤ μ.pr fun z => h / 4 < |B * g z - a| := μ.pr_mono fun z high => by
      linarith only [(div_lt_iff₀' hB).1 high, zero, le_abs_self (B * g z - a)]
    linarith only [(correct μ).2, high, far, sure]
  · have low : μ.pr (g · < 3 * (h / 4) / B) ≤ μ.pr fun z => h / 4 < |B * g z - a| := μ.pr_mono fun z low => by
      linarith only [(lt_div_iff₀' hB).1 low, large, neg_abs_le (B * g z - a)]
    linarith only [(correct μ).1, low, far, sure]

/-- **Steps 1 and 2 together.** Let the number of patterns be large compared with the inverse square of the least
contribution `c ^ (v + 1)` of a clique. If none of them is `C`-hard, then there is a detector, whose size has an
exponent that depends on `C` alone. -/
theorem exists_detects (assumption : PlantedCliqueAssumption) (C : ℕ) : ∃ C' : ℕ, ∀ (v : ℕ) (c δ : ℝ), 1 ≤ v → 0 < c →
    0 < δ → (1 / 2) ^ v.choose 2 ≤ (δ * c ^ (v + 1) / 16) ^ 2 → ∀ᶠ m : ℕ in atTop, (∀ H : Pattern v, ¬H.IsHard C m) →
      ∃ detect : ((complete v).Cell m → Bool) → Law Bool, Detects (m ^ C') c δ detect := by
  obtain ⟨d, decision⟩ := exists_decision
  refine ⟨(C + 4) * d, fun v c δ hv hc hδ variance => ?_⟩
  have pos : 0 < c ^ (v + 1) := pow_pos hc _
  have estimates : ∀ᶠ m : ℕ in atTop, 0 < m ∧ 2 ≤ m ^ (C + 4) ∧ m ^ (C + 2) ≤ m ^ (C + 4) ∧
      1 / (m ^ (C + 4) : ℕ) ≤ δ / 2 ∧ 1 / (m ^ (C + 4) : ℕ) ≤ c ^ (v + 1) / 4 / (m : ℝ) ^ (C + 3) := by
    generalize c ^ (v + 1) = h at pos
    growth
  filter_upwards [exists_clique_estimator assumption hv C (by positivity) variance, estimates]
    with m estimator ⟨hm, two, size, sure, fine⟩ easy
  obtain ⟨g, test, accurate⟩ := estimator easy
  obtain ⟨detect, small, decides⟩ := decision _ _ g _ _ δ two (test.mono size) (by positivity) pos sure fine
  have correct (K : PointSets v m) (sizes : ∀ u, #(K u) ≤ √m) :=
    decides ((complete v).matrices K) (plantedCount K) ((accurate K sizes).trans_eq (by ring))
  refine ⟨detect, by rwa [pow_mul], ?_, fun K large sizes => (correct K sizes).2 (le_plantedCount hm hc.le large)⟩
  -- Uniform matrices are those with an empty clique, which contributes nothing.
  rw [← matrices_empty]
  exact (correct _ (by simp)).1 (by simp [plantedCount])

end PlantedClique.Pattern
