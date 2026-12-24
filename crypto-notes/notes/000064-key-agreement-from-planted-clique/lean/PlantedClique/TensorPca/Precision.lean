import PlantedClique.Security.Definitions
import PlantedClique.TensorPca.Correctness
import PlantedClique.TensorPca.Precision.Attackers

/-!
# Section 14.9. Finite precision

The parties round each message at random, to a grid that is much coarser than that of the message before. It is then
very rare for earlier rounding errors to change a later message. So the transcript is nearly always the rounding of an
exact one, and the outputs are the same. Eve could do that rounding herself, so the run in finite precision inherits the
security of the exact run as well as its correctness. From here on all experiments are finite.

| Files | Step |
|-|-|
| `Rounding`, `Sampler`, `Run` | The run in finite precision, `Rounded.run`. |
| `Errors`, `Messages` | Errors grow from one message to the next, and the coarser grid wipes them out. |
| `Coupling`, `Draws` | The coins of the two runs can be made nearly the same. |
| `Stability` | The exact run nearly always avoids the places where errors would blow up. |
| `Turns`, `Node`, `AllNodes` | So the two runs agree, message after message. |
| `Attackers` | A test on the rounded transcript gives a test on the exact one. |
| `Steps`, `Feasibility` | Two machines can carry out the run. |

This is the paper's argument, but the numerical methods of Construction 14.15 are replaced. We round up or down at
random and do not shift the grids, we sample Gaussians by rejection, we find polar factors by a power series, and we
keep far more digits. So a run takes time `m ^ O(1)`, and the paper's count of its bit operations is not checked.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Rounded

variable {k : ℕ}

/-- **Lemma 14.16,** in terms of statistical distance. No function of the transcript and the two outputs tells a run in
finite precision from the rounding of an exact run. The error is negligible here, and `exp (-n ^ Ω(1))` in the paper. -/
theorem run_is_rounding (hk : 1 ≤ k) (C : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (H : Network k) (F : View k n → ℝ → ℝ → ℝ),
    (∀ v A B, |F v (sgn A) (sgn B)| ≤ 1) →
      |(runMean H n fun o a b => (roundView o).ex fun v =>
          F v (a * productOfSigns fun u => (o u).α) (b * productOfSigns fun u => (o u).β))
        - (run H n).ex fun o => F o.1 (sgn o.2.1) (sgn o.2.2)| ≤ 2 / (n : ℝ) ^ C := by
  filter_upwards [eventually_close_exchange hk C, eventually_gt_atTop 0] with n close pos H F bounded
  -- Both runs use the same filter and the same signs.
  refine ((aliceFilter k n).abs_ex_sub_le fun _ => le_rfl).trans <| Law.ex_le_const_support _ fun (r, τ) drawn =>
    Law.abs_ex_sub_le_const (unif _) fun a => Law.abs_ex_sub_le_const (unif _) fun b => ?_
  -- Given these the two laws are close, and so are their means of `F`.
  have laws := (close H r a b (abs_aliceStrength_le pos drawn)).map (conclude τ a b)
  have means := laws.abs_ex_sub_le_mul (fun o => (abs_le.1 (bounded o.1 o.2.1 o.2.2)).1)
    fun o => (abs_le.1 (bounded o.1 o.2.1 o.2.2)).2
  rw [ex_idealExchange hk] at means
  exact means.trans_eq (by ring)

/-- The lower bound of **Proposition 14.13,** in finite precision: the outputs have a correlation of `Ω(κ)`. -/
theorem run_correlates (hk : 4 ≤ k) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ H : Network k,
    c * kappa k n ≤ (run H n).ex fun o => sgn o.2.1 * sgn o.2.2 := by
  obtain ⟨c, pos, correlate⟩ := outputs_correlate hk
  have small : ∀ᶠ n : ℕ in atTop, 4 / (n : ℝ) ≤ c := by growth
  refine ⟨c / 2, half_pos pos, ?_⟩
  filter_upwards [correlate, run_is_rounding (k := k) (by omega) (4 * k * (k + 1) + 1), small]
    with n correlate rounding small H
  -- The exact run has a correlation of `c κ`, of which rounding loses at most `2 κ / n`.
  have loss := le_of_abs_le (rounding H (fun _ A B => A * B) (by simp [abs_mul]))
  have error : 2 / (n : ℝ) ^ (4 * k * (k + 1) + 1) = 4 / n * kappa k n / 2 := by rw [kappa]; ring
  simp only [Law.ex_const, error] at loss
  linarith [(correlate H).1, mul_le_mul_of_nonneg_right small (by rw [kappa]; positivity : 0 ≤ kappa k n)]

/-- A test on the exact run may see Alice's last numbers, so it can remove their signs from her output. -/
private theorem RunTest.productOfSigns_mul {n C : ℕ} {f : Outcomes k n → ℝ} (test : RunTest C f) :
    RunTest (C + 1) fun o => (productOfSigns fun u => (o u).α) * f o where
  measurable := .mul (by unfold productOfSigns sgn; fun_prop) test.measurable
  efficient Us α β := (test.efficient Us α β).const_mul (c := productOfSigns α) (by simp [productOfSigns, abs_prod])

/-- **Proposition 14.14,** in finite precision: with a suitable network, the transcript hides Alice's output. -/
theorem run_hides (odd : HardAtOddOrders) (near : HardNearThreshold) (C : ℕ) :
    ∃ k ≥ 4, ∀ᶠ n : ℕ in atTop, ∃ H : Network k,
      SignIsHidden (side k n ^ C) (3 * (kappa k n ^ 2 / (n : ℝ) ^ 6)) ((run H n).map fun o => (o.1, o.2.1)) := by
  obtain ⟨C', eve⟩ := runTest_roundView C
  obtain ⟨k, hk, -, secure⟩ := sign_is_hidden odd near (C' + 1)
  refine ⟨k, hk, ?_⟩
  filter_upwards [secure, run_is_rounding (k := k) (by omega) (4 * k * (k + 1) * 2 + 6)] with n ⟨H, secure⟩ rounding
  refine ⟨H, fun f test => ?_⟩
  -- On the rounding of an exact run, Eve's correlation with Alice's output is at most `κ² / n⁶`.
  have ideal := secure _ (eve k n f test).productOfSigns_mul
  -- In finite precision it changes by at most twice as much.
  have change := rounding H (fun v A _ => A * f v) fun v _ _ => by simpa [abs_mul] using test.bounded v
  have error : 2 / (n : ℝ) ^ (4 * k * (k + 1) * 2 + 6) = 2 * (kappa k n ^ 2 / n ^ 6) := by rw [kappa]; ring
  simp only [Law.ex_const_mul, mul_assoc _ (productOfSigns _), error, abs_sub_comm (runMean _ _ _)] at change
  rw [Law.ex_map]
  linarith [(abs_sub_abs_le_abs_sub _ _).trans change]

end PlantedClique.Pca
