import PlantedClique.Contiguity.Tests
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Concentration.Jensen

/-!
# Estimating the value of a test

A test only gives a random sign of mean `f x`, but a circuit can toss many such signs and average them. So it can
compare `f x` with a threshold, and can nearly toss a sign whose mean is the excess of `|f x|` over a threshold.

These two facts take the place of Lemma 13.8, which is not stated as such. An inverse polynomial error is all that is
needed, so we use Chebyshev's inequality where the paper uses Hoeffding's.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Finset

/-! ## Averages of signs -/

/-- The average of `N` signs. -/
def sampleMean {N : ℕ} (y : Fin N → Bool) : ℝ := (∑ j, sgn (y j)) / N

theorem abs_sampleMean_le {N : ℕ} (y : Fin N → Bool) : |sampleMean y| ≤ 1 := by
  rw [sampleMean, abs_div, Nat.abs_cast]
  exact div_le_one_of_le₀ ((abs_sum_le_sum_abs _ _).trans (by simp)) N.cast_nonneg

theorem ex_sampleMean {N : ℕ} (pos : 0 < N) {μ : ℝ} (hμ : |μ| ≤ 1) : (signs fun _ : Fin N => μ).ex sampleMean = μ := by
  unfold sampleMean
  simp [Law.ex_div_const, Law.ex_sum, ex_signs_sgn, clip_of_abs_le hμ, pos.ne']

/-- The average of `N` independent signs has variance at most `1 / N`. -/
theorem variance_sampleMean_le {N : ℕ} (μ : Fin N → ℝ) : (signs μ).variance sampleMean ≤ 1 / N := by
  unfold sampleMean signs
  grw [Law.variance_div_const, Law.variance_pi_sum _ _ fun _ => sgn, Law.variance_le_ex_sq]
  simp [sq (N : ℝ)]

/-- The same, for signs that all have the mean `μ`. -/
theorem ex_sampleMean_sub_sq_le {N : ℕ} (pos : 0 < N) {μ : ℝ} (hμ : |μ| ≤ 1) :
    ((signs fun _ : Fin N => μ).ex fun y => (sampleMean y - μ) ^ 2) ≤ 1 / N := by
  simpa only [Law.variance, ex_sampleMean pos hμ] using variance_sampleMean_le fun _ : Fin N => μ

/-- By Chebyshev's inequality, the average of `Z³` signs is rarely as far as `1 / Z` from their mean. -/
theorem pr_sampleMean_far_le {Z : ℕ} (pos : 0 < Z) {μ : ℝ} (hμ : |μ| ≤ 1) :
    ((signs fun _ : Fin (Z ^ 3) => μ).pr fun y => 1 / Z ≤ |sampleMean y - μ|) ≤ 1 / Z :=
  calc _ ≤ (signs fun _ : Fin (Z ^ 3) => μ).variance sampleMean / (1 / Z) ^ 2 := by
        grw [← Law.chebyshev _ _ (by positivity), ex_sampleMean (by positivity) hμ]
    _ ≤ 1 / (Z ^ 3 : ℕ) / (1 / Z) ^ 2 := by grw [variance_sampleMean_le]
    _ = 1 / Z := by push_cast; field_simp

/-! ## Thresholds -/

/-- A random circuit tells on which side of `t` the value of a test lies, unless it is very close to `t`. -/
theorem exists_comparison : ∃ K : ℕ, ∀ (X : Type) [Bits X] (Z : ℕ) (f : X → ℝ) (t : ℝ), 2 ≤ Z → Tossable Z f →
    ∃ above : X → Law Bool, RandomCirc (Z ^ K) above ∧ ∀ x,
      (t + 1 / Z ≤ f x → (above x).pr (· = false) ≤ 1 / Z) ∧ (f x ≤ t - 1 / Z → (above x).pr (· = true) ≤ 1 / Z) := by
  apply Exists.intro
  intro X _ Z f t hZ test
  refine ⟨fun x => (signs fun _ : Fin (Z ^ 3) => f x).map fun y => t < sampleMean y, ?_, fun x => ?_⟩
  · unfold sampleMean
    easy [test.toss]
  -- The answer is wrong only if the average is far from `f x`.
  have far := pr_sampleMean_far_le (Z := Z) (by omega) (test.bounded x)
  simp only [Law.pr_map]
  constructor
  · refine fun high => le_trans (Law.pr_mono _ fun y wrong => ?_) far
    linarith [neg_abs_le (sampleMean y - f x), not_lt.1 (of_decide_eq_false wrong)]
  · refine fun low => le_trans (Law.pr_mono _ fun y wrong => ?_) far
    linarith [le_abs_self (sampleMean y - f x), of_decide_eq_true wrong]

/-- So it tells the laws under which a test is mostly at least `high` from those under which it is mostly at most
`low`. -/
theorem exists_distinguisher : ∃ K : ℕ, ∀ (X : Type) [Bits X] (Z : ℕ) (f : X → ℝ) (low high : ℝ), 2 ≤ Z →
    Tossable Z f → low + 2 * (1 / Z) ≤ high → ∃ above : X → Law Bool, RandomCirc (Z ^ K) above ∧ ∀ μ : Law X,
      (μ.bind above).pr (· = false) ≤ 1 / Z + μ.pr (f · < high) ∧
      (μ.bind above).pr (· = true) ≤ 1 / Z + μ.pr (low < f ·) := by
  obtain ⟨K, compare⟩ := exists_comparison
  refine ⟨K, fun X _ Z f low high hZ test gap => ?_⟩
  obtain ⟨above, small, correct⟩ := compare X Z f (low + 1 / Z) hZ test
  refine ⟨above, small, fun μ => ⟨?_, ?_⟩⟩
  · exact μ.ex_le_add_pr (by positivity) (fun _ => Law.pr_le_one _ _) fun x usual => (correct x).1 (by linarith)
  · exact μ.ex_le_add_pr (by positivity) (fun _ => Law.pr_le_one _ _) fun x usual => (correct x).2 (by linarith)

/-- The amount by which `|f|` exceeds `t` is close to a nonnegative test. -/
theorem exists_excess : ∃ K : ℕ, ∀ (X : Type) [Bits X] (Z : ℕ) (f : X → ℝ) (t : ℝ), 2 ≤ Z → Tossable Z f → 0 ≤ t →
    ∃ g : X → ℝ, Tossable (Z ^ K) g ∧ (∀ x, 0 ≤ g x) ∧ ∀ x, |g x - max (|f x| - t) 0| ≤ 1 / Z := by
  apply Exists.intro
  intro X _ Z f t hZ test ht
  -- Put the average of `Z²` samples in place of `f x`.
  refine ⟨fun x => (signs fun _ : Fin (Z ^ 2) => f x).ex fun y => max (|sampleMean y| - t) 0, ?_,
    fun x => Law.ex_nonneg _ _ fun _ => le_max_right _ _, fun x => ?_⟩
  · apply Tossable.mono
    · apply Tossable.ex (.signs fun _ => test.toss)
      apply EasyReal.tossable
      · simp only [sampleMean]
        easy_rules
      · intro z
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [abs_sampleMean_le z.2]) zero_le_one
    · poly_size
  -- The excess changes by no more than its argument does.
  rw [← Law.ex_const (signs fun _ : Fin (Z ^ 2) => f x) (max (|f x| - t) 0)]
  calc _ ≤ (signs fun _ : Fin (Z ^ 2) => f x).ex fun y => |sampleMean y - f x| := Law.abs_ex_sub_le _ fun y =>
        (abs_max_sub_max_le_abs _ _ _).trans (by simpa using abs_abs_sub_abs_le_abs_sub _ _)
    _ ≤ √((signs fun _ : Fin (Z ^ 2) => f x).ex fun y => (sampleMean y - f x) ^ 2) := Law.ex_abs_le_sqrt_ex_sq _ _
    _ ≤ 1 / Z := by
        rw [Real.sqrt_le_left (by positivity), one_div_pow, ← Nat.cast_pow]
        exact ex_sampleMean_sub_sq_le (Nat.pow_pos (by omega)) (test.bounded x)

end PlantedClique
