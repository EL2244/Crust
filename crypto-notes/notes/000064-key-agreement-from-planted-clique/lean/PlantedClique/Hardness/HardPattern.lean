import PlantedClique.Hardness.HardPattern.Finding
import PlantedClique.NearThreshold

/-!
# Some pattern is hard (Theorem 10.9)

Suppose that the counts of all patterns on `v + 1` nodes are correlated with tests of size `m ^ C`. We find a planted
clique with a circuit whose size has an exponent that depends on `C` alone, while a large `v` allows any constant
fraction of `√N` as the size of the clique. This contradicts Lemma 10.7.

| Files | Step |
|-|-|
| `Matrices`, `Thinning`, `Counting` | 1. Each test gives an accurate count, even on matrices with a clique in them. |
| `MeanCount`, `Detecting` | 2. The mean of all counts detects the clique. |
| `Classifying`, `Finding` | 3. A detector finds the clique. |

The heart of the matter is Step 2. A clique with `c √m` points at each node adds `c ^ (v + 1)` to every count. That is
far below the noise in one count, but for large `v` it is far above the noise in the mean of all `2 ^ (v choose 2)`
counts.
-/

noncomputable section

namespace PlantedClique

open Filter

/-- The number of patterns outgrows the loss from dividing a clique of size `ε √m` among the nodes. -/
private theorem exists_nodes {ε δ : ℝ} (pos : 0 < ε) (le_one : ε ≤ 1) (hδ : 0 < δ) : ∃ (v : ℕ) (c : ℝ), 1 ≤ v ∧ 0 < c ∧
    c ≤ 1 ∧ 16 * (v + 2) * c = ε / 2 ∧ (1 / 2 : ℝ) ^ v.choose 2 ≤ (δ * c ^ 4 * c ^ (v + 1) / 16) ^ 2 := by
  let c (v : ℕ) : ℝ := ε / (32 * (v + 2))
  obtain ⟨v, hv, many⟩ : ∃ v, 1 ≤ v ∧ (1 / 2 : ℝ) ^ v.choose 2 ≤ (δ * c v ^ 4 * c v ^ (v + 1) / 16) ^ 2 :=
    Eventually.exists (f := atTop) (by simp only [c, Nat.choose_two_right]; growth)
  have hc : 0 < c v := by positivity
  have share : 16 * (v + 2) * c v = ε / 2 := by simp only [c]; field_simp; norm_num
  exact ⟨v, c v, hv, hc, by linarith [mul_nonneg v.cast_nonneg hc.le], share, many⟩

/-- **The three steps together.** However small `ε` is, there is a number of nodes at which patterns that are all easy
give a circuit for cliques of size `ε √m`. Its exponent does not depend on `ε`. The assumption is used here only through
Lemma 10.4. -/
theorem findable_of_no_hard_pattern (assumption : PlantedCliqueAssumption) (C : ℕ) :
    ∃ C' : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ v ≥ 1, ∀ᶠ m : ℕ in atTop, (∀ H : Pattern v, ¬H.IsHard C m) →
      Findable (withClique (2 * (v + 2) * m)) ⌊ε * √m⌋₊ (m ^ C') 0.9 := by
  obtain ⟨C₁, detector⟩ := Pattern.exists_detects assumption C
  obtain ⟨C₂, δ, hδ, finder⟩ := Pattern.findable_of_detects C₁
  refine ⟨C₂, fun ε pos le_one => ?_⟩
  obtain ⟨v, c, hv, hc, small, share, many⟩ := exists_nodes pos le_one hδ
  have large : ∀ᶠ m : ℕ in atTop, ε / 2 * √m ≤ ⌊ε * √m⌋₊ := by growth
  refine ⟨v, hv, ?_⟩
  filter_upwards [detector v c _ hv hc (by positivity) many, finder v c hc small, large]
    with m detector finder large easy
  obtain ⟨detect, detects⟩ := detector easy
  exact finder detect detects _ (share ▸ large)
    ((Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) le_one))

/-- **Theorem 10.9.** -/
theorem some_pattern_is_hard : SomePatternIsHard := by
  intro assumption C
  obtain ⟨C', reduction⟩ := findable_of_no_hard_pattern assumption C
  -- By Lemma 10.7 some `ε` defeats the exponent `C'`, and this `ε` determines the number of nodes.
  obtain ⟨ε, pos, le_one, hard⟩ := assumption_iff_near_threshold.1 assumption C'
  obtain ⟨v, hv, found⟩ := reduction ε pos le_one
  have more (m : ℕ) : m ≤ 2 * (v + 2) * m := Nat.le_mul_of_pos_left m (by omega)
  have nonempty : ∀ᶠ m : ℕ in atTop, 1 ≤ ⌊ε * √m⌋₊ := by growth
  refine ⟨v, hv, ?_⟩
  filter_upwards [(tendsto_atTop_mono more tendsto_id).eventually hard, found, nonempty] with m hard found nonempty
  have small : ⌊ε * √m⌋₊ ≤ ε * √(2 * (v + 2) * m : ℕ) := (Nat.floor_le (by positivity)).trans (by gcongr; exact more m)
  by_contra! easy
  exact hard _ nonempty small ((found easy).mono (Nat.pow_le_pow_left (more m) _))

end PlantedClique
