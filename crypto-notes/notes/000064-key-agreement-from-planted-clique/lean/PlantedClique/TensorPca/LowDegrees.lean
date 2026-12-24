import PlantedClique.TensorPca.LowDegrees.Extrapolation

/-!
# Section 14.5. Only low degrees matter

Add a signal `r S` to Gaussian noise. The mean of any test is then a power series in `r`. In general its terms decrease
only if `r |S|` is below 1. Lemma 14.9 says that for an efficient test (see `Tests`) and a tame `S` (see `Tame`), it is
the weight of `S` that matters and not its length. For if the remainder of the series were large, then a circuit that
estimates it would detect a spike below the threshold, and with one more leg it would find the secret.

The paper stays with Gaussians throughout. We prove the lemma on signs, where the hypercontractive inequalities and the
remainder of Part II serve a second time, and then carry it back. The files of the folder are best read in this order.

| Files | What they show | Paper |
|-|-|-|
| `Moments` | In each direction a tame vector is short. | Step 1 |
| `Ratios`, `FixedSample`, `Recovery` | A detector of spikes finds the secret at the next order. | Step 4 |
| `Maps`, `Tossing` | A reduction turns an instance of tensor PCA into signs with tame means. | |
| `Detection` | A test that sometimes accepts these signs notices nearly every instance. | Step 3 |
| `RareEvents`, `Faint` | So by (Odd-order) rare events stay rare, and the signs are faint. | |
| `Series` | The remainder is small on noise, so it is small on these signs. | Step 2 |
| `Smoothing` | A test on Gaussians is a test on signs, by the central limit theorem. | |
| `Extrapolation` | The polynomial that this gives is close to the Taylor polynomial. | |
-/

noncomputable section

namespace PlantedClique.Pca

open Filter Matrix

/-- **Lemma 14.9, in the form in which it is used.** Add a tame `S` of weight `O(n)`, at the strength `r`, to Gaussian
noise. On average over `S`, and up to a negligible error, the power series of a test in `r` then decreases as if `S` had
length `n²`, however long it really is.

This one bound, for every degree `D`, stands for both parts of the printed lemma. It is weaker than they are in two
ways: it has `n²` where part (i) has `O(n)`, and unlike part (ii) it averages over the noise before it takes the
absolute value. -/
theorem low_degrees (odd : HardAtOddOrders) (j c C : ℕ) {D : ℕ} (hD : 1 ≤ D) : ∀ᶠ n : ℕ in atTop,
    ∀ (I : Type) [Fintype I] (μ : Random (I → ℝ)) (F : (I → ℝ) → ℝ), Fintype.card I ≤ n ^ C → Tame n j (c * n) μ →
      RealTest n C F → ∀ r : ℝ, 0 ≤ r → r ≤ 1 / n ^ 4 →
        (μ.ex fun S => |taylorRemainder F D r S|) ≤ (n ^ 2 * r) ^ D + 1 / n ^ C := by
  obtain ⟨E, taylor⟩ := taylor_approximates j C hD
  filter_upwards [exists_approximation odd j c C E hD, eventually_tame_short j c, taylor]
    with n approximation short taylor I _ μ F few tame test r nonneg weak
  -- By way of signs, some polynomial approximates the mean of the test very precisely. So Taylor's does too.
  obtain ⟨a, close⟩ := approximation I μ F few tame test
  exact (taylor I μ F a test (short I μ tame) close r nonneg weak).le

end PlantedClique.Pca
