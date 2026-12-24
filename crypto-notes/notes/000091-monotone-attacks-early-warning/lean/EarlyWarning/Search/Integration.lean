import Shared.Probability.PMF
import Shared.LinearAlgebra.Numerical

/-!
# From a tail bound to a bound on a root mean square

In the proof of Lemma 9.3, equation (9.1) bounds the tail of the gain `γ`. The mean of `γ²` is the integral of its tail.
-/

noncomputable section
namespace EarlyWarning.Search
open Real intervalIntegral
open MeasureTheory (Integrable volume)

variable {Ω : Type} {μ : Law Ω} {Y : Ω → ℝ} {z : ℝ}

theorem ex_eq_integral_tail (bounded : ∀ ω, Y ω ∈ Set.Icc 0 1) : μ.ex Y = ∫ u in 0..1, μ.pr (u ≤ Y ·) := by
  let _ : MeasurableSpace Ω := ⊤
  have integrable : Integrable Y μ.toPMF.toMeasure := .of_mem_Icc 0 1 .of_discrete (.of_forall bounded)
  rw [← μ.integral_toPMF, integral_of_le zero_le_one,
    integrable.integral_eq_integral_Ioc_meas_le (.of_forall fun ω => (bounded ω).1) (.of_forall fun ω => (bounded ω).2)]
  simp only [Law.toPMF_toMeasure_real, Set.mem_ofPred_eq]

/-- Bound the tail by 1 for `u ≤ z`, and by `z / u` from there on. -/
theorem ex_le_of_tail (bounded : ∀ ω, Y ω ∈ Set.Icc 0 1) (pos : 0 < z) (small : z ≤ 1)
    (tail : ∀ u ∈ Set.Icc z 1, μ.pr (u ≤ Y ·) ≤ z / u) : μ.ex Y ≤ z * (1 + log (1 / z)) :=
  have integrable (a b : ℝ) : IntervalIntegrable (fun u => μ.pr (u ≤ Y ·)) volume a b :=
    Antitone.intervalIntegrable fun _ _ h => μ.pr_mono fun _ => h.trans
  have hyperbola : IntervalIntegrable (z / ·) volume z 1 :=
    (continuousOn_const.div₀ continuousOn_id fun _ hu => (pos.trans_le hu.1).ne').intervalIntegrable_of_Icc small
  calc μ.ex Y = (∫ u in 0..z, μ.pr (u ≤ Y ·)) + ∫ u in z..1, μ.pr (u ≤ Y ·) := by
        rw [integral_add_adjacent_intervals (integrable _ _) (integrable _ _), ex_eq_integral_tail bounded]
    _ ≤ (∫ _ in 0..z, 1) + ∫ u in z..1, z / u :=
      add_le_add (integral_mono pos.le (integrable _ _) intervalIntegrable_const fun _ => μ.pr_le_one _)
        (integral_mono_on small (integrable _ _) hyperbola tail)
    _ = z * (1 + log (1 / z)) := by
      simp only [div_eq_mul_inv z, integral_const_mul, integral_inv_of_pos pos one_pos, integral_one]
      ring

/-- `E γ² ≤ z (1 + ln (1 / z)) ≤ 77 z`. -/
theorem ex_sq_le_of_tail {γ : Ω → ℝ} (nonneg : ∀ ω, 0 ≤ γ ω) (le_one : ∀ ω, γ ω ≤ 1) (hz : 1 / 2 ^ 109 ≤ z)
    (tail : ∀ θ, 0 < θ → z ≤ θ ^ 2 → θ ≤ 1 → μ.pr (θ ≤ γ ·) ≤ z / θ ^ 2) : (μ.ex fun ω => γ ω ^ 2) ≤ 77 * z := by
  have pos : 0 < z := lt_of_lt_of_le (by positivity) hz
  have bounded (ω) : γ ω ^ 2 ∈ Set.Icc 0 1 := ⟨sq_nonneg _, pow_le_one₀ (nonneg ω) (le_one ω)⟩
  rcases le_total 1 z with large | small
  · exact μ.ex_le_const fun ω => (bounded ω).2.trans (by linarith)
  have squares (u) (hu : u ∈ Set.Icc z 1) : (μ.pr fun ω => u ≤ γ ω ^ 2) ≤ z / u := by
    have hu₀ := pos.trans_le hu.1
    simpa only [sqrt_le_left (nonneg _), sq_sqrt hu₀.le] using
      tail √u (sqrt_pos.2 hu₀) ((sq_sqrt hu₀.le).symm ▸ hu.1) (sqrt_le_one.2 hu.2)
  calc _ ≤ z * (1 + log (1 / z)) := ex_le_of_tail bounded pos small squares
    _ ≤ z * (1 + log (1 / (1 / 2 ^ 109))) := by gcongr
    _ ≤ 77 * z := by rw [mul_comm]; gcongr; numerical

/-- The triangle inequality in `L²`. -/
theorem sqrt_ex_le_add {α γ : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ ω, √(α ω) ≤ a + γ ω) :
    √(μ.ex α) ≤ a + √(μ.ex fun ω => γ ω ^ 2) := by
  have mean : μ.ex γ ≤ √(μ.ex fun ω => γ ω ^ 2) := le_sqrt_of_sq_le (μ.ex_sq_le γ)
  refine (sqrt_le_left (add_nonneg ha (sqrt_nonneg _))).2
    ((μ.ex_mono fun ω => (sqrt_le_left ((sqrt_nonneg _).trans (h ω))).1 (h ω)).trans ?_)
  simp only [add_sq, Law.ex_add, Law.ex_const, Law.ex_const_mul, sq_sqrt (μ.ex_nonneg _ fun ω => sq_nonneg (γ ω))]
  linarith [mul_le_mul_of_nonneg_left mean ha]

end EarlyWarning.Search
