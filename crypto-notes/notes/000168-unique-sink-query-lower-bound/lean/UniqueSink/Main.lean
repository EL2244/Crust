import UniqueSink.LowerBounds

/-!
# The theorems

Each theorem is proved in the same way. Choose parameters `c` (`eventually_parameters`). The cubes with these parameters
resist every algorithm for `c.steps` rounds (`c.cubes_resist`, or `c.objectives_resist`). Then read off the bound
(`Resists.needsQueries` and its relatives).
-/

namespace UniqueSink
open Filter Real

/-! ## The three bounds, for any problem that has the hard distributions -/

private theorem le_of_twice_rpow_le {n : ℕ} {a T : ℝ} (long : 2 * (n : ℝ) ^ a ≤ T) : (n : ℝ) ^ a ≤ T := by
  linarith [rpow_nonneg n.cast_nonneg a]

private theorem eventually_one_div_le_half : ∀ᶠ n : ℕ in atTop, (1 / n : ℝ) ≤ 1 / 2 :=
  (eventually_ge_atTop 2).mono fun _ large => one_div_le_one_div_of_le two_pos (by exact_mod_cast large)

section Bounds
variable {problem : ∀ n, Problem n} (hard : ∀ n (c : Parameters n), ∃ μ : Law (problem n).Input, Resists μ c.steps c.error)
include hard

theorem explicitBound_of_resists : ExplicitBound problem := fun P h L n hP hh fits =>
  (hard n ⟨P, h, L, hP, hh, fits⟩).imp fun _ resists => ⟨fun _ _ _ => resists.randomizedInRounds, resists.quantumInRounds⟩

theorem queryBound_of_resists : QueryBound problem := by
  refine exists_littleO (Claim := fun n η => ∃ μ : Law (problem n).Input, NeedsQueries μ (n ^ ((1 / 16 - η) * logb 2 n)))
    fun η pos => ?_
  filter_upwards [eventually_parameters_sequential pos] with n ⟨c, _, long, small⟩
  exact (hard n c).imp fun _ resists => resists.needsQueries small (le_of_twice_rpow_le long)

theorem roundBound_of_resists : RoundBound problem := fun γ γ_pos γ_lt => by
  refine exists_littleO
    (Claim := fun n η => ∃ μ : Law (problem n).Input, NeedsRounds μ _ (n ^ (((1 - γ) ^ 2 / 16 - η) * logb 2 n))) fun η pos => ?_
  filter_upwards [eventually_parameters γ_pos γ_lt pos] with n ⟨c, _, long, _, small⟩
  exact (hard n c).imp fun _ resists => resists.needsRounds (small _ (Nat.floor_le (by positivity))) (le_of_twice_rpow_le long)

end Bounds

/-! ## The numbered theorems -/

/-- **Theorem 6.1.** -/
theorem explicit_bounds : ExplicitBounds :=
  ⟨explicitBound_of_resists fun _ c => ⟨_, c.cubes_resist⟩, explicitBound_of_resists fun _ c => ⟨_, c.objectives_resist⟩⟩

/-- **Theorem 1.1.** -/
theorem sink_needs_queries : SinkNeedsQueries := queryBound_of_resists fun _ c => ⟨_, c.cubes_resist⟩

/-- **Theorem 1.2.** -/
theorem sink_needs_rounds : SinkNeedsRounds := roundBound_of_resists fun _ c => ⟨_, c.cubes_resist⟩

/-- **Theorem 1.3.** -/
theorem values_do_not_help : ValuesDoNotHelp :=
  ⟨queryBound_of_resists fun _ c => ⟨_, c.objectives_resist⟩, roundBound_of_resists fun _ c => ⟨_, c.objectives_resist⟩⟩

/-- **Section 7.** -/
theorem hard_cubes_yield_to_jumping : HardCubesYieldToJumping := by
  refine exists_littleO (Claim := fun n η => ∃ μ : Law (findSink n).Input, NeedsQueries μ (n ^ ((1 / 16 - η) * logb 2 n)) ∧
    ∀ s ∈ μ.support, ∀ v, ∃ k : ℕ, k ≤ (n : ℝ) ^ (logb 2 n / 8 + 1) ∧ s.1 ((jump s.1)^[k] v) = ∅) fun η pos => ?_
  filter_upwards [eventually_parameters_sequential pos, eventually_ge_atTop 1] with n ⟨c, levels, long, small⟩ hn
  refine ⟨law c.cube, c.cubes_resist.needsQueries small (le_of_twice_rpow_le long), fun s possible v => ?_⟩
  obtain ⟨I, rfl⟩ := mem_support_law.1 possible
  obtain ⟨k, few, done⟩ := c.cube_yields I v
  refine ⟨k, ?_, done⟩
  calc (k : ℝ) ≤ (n : ℝ) ^ ((c.L + 1 : ℕ) : ℝ) := by rw [rpow_natCast]; exact_mod_cast few
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by push_cast; linarith)

/-! ## Other forms of Theorem 1.1 -/

theorem sink_needs_queries_in_worst_case : SinkNeedsQueriesInWorstCase := by
  filter_upwards [eventually_parameters_sequential (η := 1 / 16 - 1 / 17) (by norm_num), eventually_one_div_le_half]
    with n ⟨c, _, long, small⟩ half
  intro p B
  have needs : NeedsQueries (law c.cube) B :=
    c.cubes_resist.needsQueries small ((le_of_twice_rpow_le long).trans_eq' (congrArg _ (by ring)))
  have average {f : p.Input → ℝ} (each : ∀ s, 2 / 3 ≤ f s) : 1 / n < (law c.cube).ex f := by
    linarith [(law c.cube).const_le_ex each]
  refine ⟨fun tree correct => ?_, fun A Q budget wins => needs.randomized A Q budget (average wins),
    fun A wins => needs.quantum A (average wins)⟩
  have : Finite p.Input := Subtype.finite
  have : Nonempty p.Input := (law c.cube).nonempty
  obtain ⟨s, worst⟩ := Finite.exists_max fun s : p.Input => (tree.asked (p.answer s)).length
  exact ⟨s, needs.randomized (.pure tree) _ (by simpa [Randomized.AtMost] using worst)
    (average fun s => by rw [Law.pr_eq_one_iff.2 (by simpa using correct s)]; norm_num)⟩

theorem sink_needs_expected_queries : SinkNeedsExpectedQueries := by
  refine exists_littleO (Claim := fun n η => ∃ μ : Law (findSink n).Input, ∀ A : Randomized (findSink n),
    A.success μ = 1 → n ^ ((1 / 16 - η) * logb 2 n) ≤ A.expectedQueries μ) fun η pos => ?_
  filter_upwards [eventually_parameters_sequential pos, eventually_one_div_le_half] with n ⟨c, _, long, small⟩ half
  exact ⟨law c.cube, fun A always => by
    linarith [c.cubes_resist.le_expectedQueries (small.trans half) (Nat.pow_pos c.P_pos) always]⟩

theorem pivot_rules_are_slow : PivotRulesAreSlow := fun w d => by
  filter_upwards [eventually_parameters_sequential (η := 1 / 32) (by norm_num), eventually_one_div_le_half, eventually_gt_atTop 1,
    ((tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (32 * (d + w : ℕ) : ℝ)]
    with n ⟨c, _, long, small⟩ half hn (large : _ < logb 2 n) A always narrow
  have budget : 2 * n ^ d * n ^ w < c.steps := by
    have : (n : ℝ) ^ ((d + w : ℕ) : ℝ) < (n : ℝ) ^ ((1 / 16 - 1 / 32) * logb 2 n) :=
      rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hn) (by linarith)
    rw [rpow_natCast, pow_add] at this
    exact_mod_cast (by linarith : (2 * n ^ d * n ^ w : ℝ) < c.steps)
  have slow := c.cubes_resist.le_expected_rounds (small.trans half) ((Law.ex_congr _ always).trans (Law.ex_const _ 1)) narrow
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))).trans_lt budget) budget.le
  exact ((law c.cube).exists_ex_le _).imp fun s worst => le_trans (by push_cast; linarith) (slow.trans worst)

/-- The same for a rule that chooses its looks one after another. However its runs are cut into steps of at most `n ^ c` looks,
it takes `n ^ d` steps in expectation on some cube. -/
theorem pivot_rules_with_adaptive_looks (c d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (A : Randomized (findSink n))
    (steps : (findSink n).Input → Cryptography.QueryAlg (Vertex n) (findSink n).Answer (Vertex n) → ℕ),
    (∀ s, A.success (.pure s) = 1) →
    (∀ s, ∀ tree ∈ A.support, (tree.asked ((findSink n).answer s)).length ≤ n ^ c * steps s tree) →
      ∃ s, n ^ d ≤ A.ex fun tree => steps s tree := by
  filter_upwards [pivot_rules_are_slow 0 (c + d), eventually_gt_atTop 0] with n slow pos A steps always looks
  obtain ⟨s, many⟩ := slow (A.map oneByOne)
    (fun s => by simpa [RandomizedInRounds.success, Randomized.success, run_oneByOne] using always s)
    (fun s _ possible => by obtain ⟨tree, -, rfl⟩ := Law.mem_support_map.1 possible; simp [asked_oneByOne])
  refine ⟨s, le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < n ^ c)⟩
  simp only [Law.ex_map, asked_oneByOne, List.length_map] at many
  rw [← pow_add, ← Law.ex_const_mul]
  exact many.trans (A.ex_mono_support fun tree possible => by exact_mod_cast looks s tree possible)

end UniqueSink
