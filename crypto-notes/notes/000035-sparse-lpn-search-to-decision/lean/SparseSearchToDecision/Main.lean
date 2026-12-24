import SparseSearchToDecision.Parameters.FewSamples
import SparseSearchToDecision.Parameters.QuasiPolynomial
import SparseSearchToDecision.Parameters.Subexponential
import SparseSearchToDecision.Threshold
import SparseSearchToDecision.Tightness

/-!
# One-way means pseudorandom for sparse LPN and Goldreich's function

A distinguisher gives a predictor with a tiny edge. Amplifying that edge with fresh samples would take too many of them.
So each input of the predictor gets a short list of samples, and the reduction runs the predictor on many combinations.

* `Estimator` (Section 5) shows that these lists always suffice to measure *some* Efron–Stein component of the
  predictor, if the reduction writes a few of the samples itself.
* `Lpn` (Section 6) turns this measurement into the key of sparse LPN. It proves Theorem 6.1, `lpn_reduction`.
* For a general predicate, `Statistic` (Section 7) cleans the predictor so that the measurement depends on the key, and
  `Recovery` (Section 8) reads the key from it. Together they prove Theorem 7.1, `predicate_reduction`, in `Predicates`.
* `Parameters` (Section 9) concludes. If search is hard, then by these two theorems a distinguisher has almost no
  advantage once it rejects the small covers (`reduces_sparseLpn`, `reduces_localFunction`). Small covers are rare,
  which bounds the advantage of every distinguisher (`looksRandom_of_hard`).

`Tightness` shows that the bounds are attained, and `Threshold` that search and decision have the same threshold.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter

/-! ## The three theorems -/

/-- **Theorem 3.2**, for circuits. -/
theorem sparse_lpn_theorem : SparseLpnTheorem := by
  intro k σ γ one_le below γ_pos
  have three := three_le_of_exponent one_le below
  obtain ⟨C, looksRandom⟩ := looksRandom_of_hard one_le below γ_pos (boundsOverlap_distinct k (by omega) σ)
  exact ⟨C, fun η rate hard => looksRandom (reduces_sparseLpn .distinct three one_le γ_pos rate) hard⟩

/-- **Theorem 3.2**, for probabilistic polynomial time. -/
theorem sparse_lpn_uniform : SparseLpnUniform := by
  intro k σ γ one_le below γ_pos
  have three := three_le_of_exponent one_le below
  exact uniformlyLooksRandom_of_hard one_le below γ_pos (boundsOverlap_distinct k (by omega) σ)

/-- **Theorem 3.3.** -/
theorem local_functions_theorem : LocalFunctionsTheorem := by
  intro k t σ γ one_le below γ_pos
  have three := three_le_of_exponent one_le below
  obtain ⟨C, looksRandom⟩ := looksRandom_of_hard one_le below γ_pos (boundsOverlap_distinct k (by omega) σ)
  exact ⟨C, fun P resilient oneWay => looksRandom (reduces_localFunction .distinct three resilient one_le γ_pos) oneWay⟩

/-- **Theorem 3.4**, for sparse LPN. -/
theorem sparse_lpn_subexponential : SparseLpnSubexponential := by
  intro model k σ γ α one_le below γ_pos α_pos
  have three := three_le_of_exponent one_le below
  obtain ⟨δ₀, pos, looksRandom⟩ := looksRandomSubexponentially_of_hard model k one_le below γ_pos α_pos
  exact ⟨δ₀, pos, fun η rate hard => looksRandom (reduces_sparseLpn model three one_le γ_pos rate) hard⟩

/-- **Theorem 3.4**, for random local functions. -/
theorem local_functions_subexponential : LocalFunctionsSubexponential := by
  intro model k t σ γ α one_le below γ_pos α_pos
  have three := three_le_of_exponent one_le below
  obtain ⟨δ₀, pos, looksRandom⟩ := looksRandomSubexponentially_of_hard model k one_le below γ_pos α_pos
  exact ⟨δ₀, pos, fun P resilient oneWay =>
    looksRandom (reduces_localFunction model three resilient one_le γ_pos) oneWay⟩

/-- The example is the case `k = 3`, `σ = 1.4` and `γ = 0.01`. -/
theorem three_bit_example : ThreeBitExample := by
  obtain ⟨C, looksRandom⟩ := sparse_lpn_theorem 3 1.4 0.01 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, fun η nonneg lt_half hard => ?_⟩
  rw [show (1.41 : ℝ) = 1.4 + 0.01 by norm_num] at hard
  rw [show (-0.2 : ℝ) = 2 * 1.4 - (3 : ℕ) by norm_num]
  exact (looksRandom _ (noiseRate_const (by norm_num) nonneg lt_half) hard).1

theorem girth_is_large : GirthIsLarge := by
  intro model k t σ w one_le below bound ε pos
  have three := three_le_of_exponent one_le below
  obtain ⟨δ, small, short⟩ := bound.exists_exponent three
  filter_upwards [coverRate_le_const k (by omega) short small pos, eventually_ge_atTop (2 * k ^ 2)] with n rare large _
  exact (sub_le_sub_left rare 1).trans (le_pr_girthAbove model (by omega) large (w n))

/-! ## The bound in the abstract

Below the exponent `t / 2` this is part (a) of the theorems. From there on an overlap has constant probability, and an
advantage is at most 1. -/

theorem AdvantageOfOrder.of_const {k : ℕ} {P : ℕ → Predicate k} {σ : ℝ} {p : ℕ+ → ℝ}
    (h : (fun _ => (1 : ℝ)) =O[atTop] p) : AdvantageOfOrder P σ p :=
  ⟨fun _ => 1, h, fun _ => .of_forall fun _ _ => pseudorandomGiven_planted_iff.2 fun _ _ => labelAdvantage_le_one _⟩

theorem only_repeats_help : OnlyRepeatsHelp := by
  intro k σ γ η three one_le γ_pos rate hard
  obtain beyond | below := le_or_gt (k / 2 : ℝ) σ
  · exact .of_const (Tightness.one_isBigO_repeatProb (by omega) beyond)
  obtain ⟨C, looksRandom⟩ := sparse_lpn_theorem k σ γ one_le below γ_pos
  exact ⟨fun n => C * n ^ (2 * σ - k), (chance_of_repeat k σ one_le below).isBigO_symm.const_mul_left C,
    (looksRandom η rate hard).1⟩

theorem only_overlaps_help : OnlyOverlapsHelp := by
  intro k t P σ γ resilient correlated one_le γ_pos oneWay
  have pos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; exact correlated resilient)
  have t_le : t ≤ k := by have := resilient.lt_arity; omega
  obtain beyond | below := le_or_gt (t / 2 : ℝ) σ
  · exact .of_const (Tightness.one_isBigO_overlapProb pos t_le beyond)
  obtain ⟨C, looksRandom⟩ := local_functions_theorem k t σ γ one_le below γ_pos
  exact ⟨fun n => C * n ^ (2 * σ - t), (chance_of_overlap k t σ t_le one_le below).isBigO_symm.const_mul_left C,
    (looksRandom P resilient oneWay).1⟩

/-! ## A constant girth (Section 3.2) -/

/-- The next two theorems also condition on an event whose probability tends to 1. -/
theorem girth_above_constant (model : Positions) (k w : ℕ) {t : ℕ} {σ ε : ℝ} (one_le : 1 ≤ σ) (below : σ < t / 2)
    (pos : 0 < ε) : ∀ᶠ n in atTop, ∀ [NeZero n], 1 - ε ≤ (hypergraphs k σ model n).pr (GirthAbove t w) := by
  have three := three_le_of_exponent one_le below
  filter_upwards [coverRate_le_const (t := t) (σ := σ) k (by omega) (.const w) (by linarith) pos,
    eventually_ge_atTop (2 * k ^ 2)] with n rare large _
  exact (sub_le_sub_left rare 1).trans (le_pr_girthAbove model (by omega) large w)

theorem sparse_lpn_constant_girth : SparseLpnConstantGirth := by
  intro model k c σ γ one_le below γ_pos
  have three := three_le_of_exponent one_le below
  obtain ⟨w, looksRandom⟩ := looksRandom_given_constant_girth model k c one_le below γ_pos
  exact ⟨w, fun η rate hard => looksRandom (reduces_sparseLpn model three one_le γ_pos rate) hard⟩

theorem local_functions_constant_girth : LocalFunctionsConstantGirth := by
  intro model k t c σ γ one_le below γ_pos
  have three := three_le_of_exponent one_le below
  obtain ⟨w, looksRandom⟩ := looksRandom_given_constant_girth model k c one_le below γ_pos
  exact ⟨w, fun P resilient oneWay => looksRandom (reduces_localFunction model three resilient one_le γ_pos) oneWay⟩

/-! ## Positions that may repeat (Remark 9.4) -/

theorem sparse_lpn_with_repetitions : SparseLpnWithRepetitions := by
  intro k σ γ one_le below γ_pos
  have three := three_le_of_exponent one_le below
  obtain ⟨C, looksRandom⟩ := looksRandom_of_hard one_le below γ_pos (boundsOverlap_parity (by omega) σ)
  exact ⟨C, fun η rate hard => looksRandom (reduces_sparseLpn .repetitions three one_le γ_pos rate) hard⟩

theorem sparse_lpn_uniform_with_repetitions : SparseLpnUniformWithRepetitions := by
  intro k σ γ one_le below γ_pos
  have three := three_le_of_exponent one_le below
  exact uniformlyLooksRandom_of_hard one_le below γ_pos (boundsOverlap_parity (by omega) σ)

theorem local_functions_with_repetitions : LocalFunctionsWithRepetitions := by
  intro k t σ γ one_le below γ_pos
  have three := three_le_of_exponent one_le below
  obtain ⟨C, looksRandom⟩ := looksRandom_of_hard one_le below γ_pos (boundsOverlap_repetitions k (by omega) σ)
  exact ⟨C, fun P resilient oneWay =>
    looksRandom (reduces_localFunction .repetitions three resilient one_le γ_pos) oneWay⟩

end SparseSearchToDecision
