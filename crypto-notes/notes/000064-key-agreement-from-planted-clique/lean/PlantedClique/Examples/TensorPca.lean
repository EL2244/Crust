import PlantedClique.Gaussians.RareEvents
import PlantedClique.TensorPca.Solvers
import Shared.LinearAlgebra.GrowthTactic

/-!
# Tests of the definition of tensor PCA

The success of a circuit is the probability of a measurable event. Without a signal no circuit succeeds, so there the
assumption holds outright. A very strong signal is found, so the circuits are able to solve such problems. That they
read a number correctly is shown by `value_digits`, in `TensorPca/Numerals.lean`.
-/

noncomputable section

namespace PlantedClique.Examples

open Complexity Filter Finset Matrix MeasureTheory Pca

variable {P n S : ℕ}

/-- The success of a circuit is a measurable event of a probability space. -/
theorem success_is_a_probability (σ : ℝ) {f : Tensor P n → Fin n → ℝ} (h : HasRealCirc f S) :
    IsProbabilityMeasure ((uniformSphere (Fin n)).prod (stdGaussian (Fin P → Fin n))) ∧
      MeasurableSet {p : (Fin n → ℝ) × Tensor P n | Aligned p.1 (f (spiked σ p.1 p.2))} :=
  have measurable := h.measurable
  ⟨inferInstance, by measurable_set⟩

/-! ## No signal -/

/-- The inner product of `y` with a uniform unit vector has the mean square `|y|² / n`. -/
private theorem overlap_mean_square (y : Fin n → ℝ) :
    (sphere (Fin n)).MeanLE (fun x => (y ⬝ᵥ x) * (y ⬝ᵥ x)) (l2Norm y ^ 2 / n) := by
  have bounded : (sphere (Fin n)).MeanLE (fun x => (y ⬝ᵥ x) * (y ⬝ᵥ x)) (l2Norm y * l2Norm y) := by
    refine .of_bounded (ae_sphere_le_one.mono fun x short => ?_)
    have schwarz : |y ⬝ᵥ x| ≤ l2Norm y := by grw [abs_dotProduct_le, short, mul_one]
    rw [abs_mul]
    gcongr
  refine { bounded with le := ?_ }
  simp only [abs_mul_self]
  rw [ex_sphere_dotProduct_mul, dotProduct_self_eq_l2Norm_sq, Fintype.card_fin]

/-- So, by Markov's inequality, a fixed answer is mostly wrong. -/
theorem fixed_answer_fails (large : 3 ≤ n) (y : Fin n → ℝ) : (sphere (Fin n)).pr (Aligned · y) ≤ 1 / 2 := by
  obtain rfl | nonzero := eq_or_ne y 0
  · simp [Aligned, Random.pr]
  have pos : 0 < (0.9 * l2Norm y) ^ 2 := by positivity [l2Norm_pos.2 nonzero]
  have overlap (x) (aligned : Aligned x y) : (0.9 * l2Norm y) ^ 2 ≤ (y ⬝ᵥ x) * (y ⬝ᵥ x) := by
    grw [l2Norm_eq_norm_toLp, aligned.2, sq_abs, dotProduct_comm, sq]
  calc _ ≤ l2Norm y ^ 2 / n / (0.9 * l2Norm y) ^ 2 := (overlap_mean_square y).markov pos overlap
    _ ≤ l2Norm y ^ 2 / 3 / (0.9 * l2Norm y) ^ 2 := by gcongr; exact_mod_cast large
    _ ≤ 1 / 2 := (div_le_iff₀ pos).2 (by linarith)

/-- The assumption is true at σ = 0, even for circuits of unbounded size. -/
theorem no_signal_is_unsolvable (large : 3 ≤ n) : ¬PcaSolvable P n 0 S := by
  rintro ⟨f, circ, often⟩
  have measurable := circ.measurable
  have noise (x) (G : Tensor P n) : spiked 0 x G = G := funext fun I => by simp [spiked]
  -- By Fubini's theorem we may draw the noise first, and then the answer is fixed.
  have seldom : pcaSuccess 0 f ≤ 1 / 2 := Random.pr_prod_le_symm (μ := sphere _) (ν := gaussian _) fun G => by
    simpa only [noise] using fixed_answer_fails large (f G)
  linarith

/-! ## A strong signal -/

/-- The sum of a tensor over its last two legs, set equal. It turns the spike into the secret. -/
def partialTrace (T : Tensor 3 n) (i : Fin n) : ℝ := ∑ j, T ![i, j, j]

/-- If the spike is far larger than all errors, then the partial trace is a good answer. -/
theorem wellAligned_partialTrace {x : Fin n → ℝ} {T : Tensor 3 n} {σ E : ℝ} (unit : l2Norm x = 1)
    (near : ∀ I, |T I - σ * ∏ l, x (I l)| ≤ E) (strong : 100 * (n * (n * E)) + 2 ≤ σ) (range : 2 * σ ≤ 2 ^ S) :
    WellAligned S x (partialTrace T) := by
  -- The partial trace is near `σ x`.
  have entry (i : Fin n) : (partialTrace T - σ • x) i = ∑ j, (T ![i, j, j] - σ * ∏ l, x (![i, j, j] l)) := by
    simp [partialTrace, Fin.prod_univ_three, mul_assoc, ← mul_sum, ← sq, ← l2Norm_sq_real, unit]
  have error : l2Norm (partialTrace T - σ • x) ≤ n * (n * E) :=
    calc _ ≤ ∑ i, |∑ j, (T ![i, j, j] - σ * ∏ l, x (![i, j, j] l))| := by
          simpa only [entry, Real.norm_eq_abs] using l2Norm_le_sum_norm (partialTrace T - σ • x)
      _ ≤ _ := by grw [abs_sum_le_sum_abs, near]; simp
  -- So both its length and its inner product with `x` are about `σ`.
  have nonneg := (l2Norm_nonneg _).trans error
  obtain ⟨shorter, longer⟩ := abs_le.1 ((abs_l2Norm_sub_l2Norm_le _ _).trans error)
  have overlap := (abs_le.1 (abs_dotProduct_le x (partialTrace T - σ • x))).1
  rw [l2Norm_smul_of_nonneg (by linarith), unit] at shorter longer
  rw [dotProduct_sub, dotProduct_smul, dotProduct_self_eq_l2Norm_sq, unit, smul_eq_mul] at overlap
  exact ⟨by linarith, by linarith, by linarith [le_abs_self (x ⬝ᵥ partialTrace T)]⟩

/-- At the ratio `n⁴`, and for every secret, the partial trace of what a circuit reads is nearly always a good
answer. -/
theorem partialTrace_succeeds : ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, l2Norm x = 1 →
    0.95 ≤ (gaussian _).pr fun G => WellAligned (n ^ 5) x (partialTrace (asRead (n ^ 5) (spiked (n ^ 4) x G))) := by
  have estimates : ∀ᶠ n : ℕ in atTop, n ^ 3 ≤ n ^ 5 ∧ (n : ℝ) ^ 4 ≤ (n ^ 5 : ℕ) ∧ 4 ≤ n ^ 5 ∧ 1 / (n : ℝ) ^ 5 ≤ 1 ∧
      100 * (n * (n * (1 + n))) + 2 ≤ (n : ℝ) ^ 4 ∧ 2 * (n : ℝ) ^ 4 ≤ 2 ^ n ^ 5 ∧
      2 / (n : ℝ) ^ 5 + n ^ 3 * Real.exp (-(n : ℝ) ^ 2 / 2) ≤ 1 / 20 := by growth
  filter_upwards [estimates] with n ⟨size, ratio, large, precise, strong, range, rare⟩ x unit
  -- Nearly always the instance is read accurately, and every entry of the noise is below `n`.
  have misread := pr_misread_le (σ := n ^ 4) size (by rwa [abs_of_nonneg (by positivity)]) large unit.le
  have fails := ((gaussian _).pr_or_le _ _).trans (add_le_add misread (stdGaussian_exists_abs_ge_le n.cast_nonneg))
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at fails
  refine le_trans (by norm_num) (Random.one_sub_le_pr (fails.trans rare) fun G ok => ?_)
  push Not at ok
  obtain ⟨accurate, quiet⟩ := ok
  -- Then each entry that is read is within `1 + n` of the spike.
  refine wellAligned_partialTrace unit (fun I => ?_) strong range
  have read := (abs_apply_le_l2Norm _ I).trans (accurate.trans precise)
  exact (abs_sub_le _ _ _).trans (add_le_add read (by simpa [spiked] using (quiet I).le))

/-- So a circuit of polynomial size finds a signal of that strength. -/
theorem strong_signal_is_solvable : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, PcaSolvable 3 n (n ^ 4) (n ^ C) := by
  obtain ⟨K, solvable⟩ := pcaSolvable_of_easy
  have sizes : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 2 ≤ n ^ 7 ∧ n ≤ n ^ 5 ∧ n ^ 5 ≤ n ^ 7 ∧ n * (2 * n ^ 5 + 1) ≤ n ^ 7 := by
    growth
  refine ⟨7 * K, ?_⟩
  filter_upwards [partialTrace_succeeds, sizes] with n succeeds ⟨pos, two, side, places, size⟩
  let out (w : (Fin 3 → Fin n) → Numeral (n ^ 5)) : Fin n → ℝ := partialTrace fun I => value (w I)
  have easy (i : Fin n) : CliqueToHypergraph.EasyReal (n ^ 7) (out · i) :=
    .mono (.sum univ fun j => easyReal_value (CliqueToHypergraph.localCirc_wires (.apply ![i, j, j])))
      (by simpa using size)
  have often : 0.95 ≤ successOnDigits (n ^ 4) out := le_successOnDigits_of_forall pos succeeds
  exact solvable 3 n (n ^ 5) (n ^ 7) _ out two side places easy often _ (pow_mul n 7 K).ge

end PlantedClique.Examples
