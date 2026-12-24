import PlantedClique.TensorPca.Security.BobSign
import PlantedClique.TensorPca.HardNetwork

/-!
# Section 14.8. Security of one run

Let `f` be Eve's test of a run, `a` and `b` the signs of Alice and Bob, and `w = √M α β` at each node. We start from the
comparison with a null run in `OneRun.lean`, and follow `E[a f]` through the paper's three steps.

1. Alice's filter leaves one term, which is `ω` times a correlation of `f` with a contraction in a null run.
2. The contraction is hard, except for the part that Bob has put in. That part gives `θ ^ k E[b f ∏ w]`.
3. As a power series in Bob's strength, this mean starts at the degree `k`. That term is a correlation with the hard
   contraction again, so Eve is left with the degree `k + 2`.

The first two steps cost Eve the factor `ω θ ^ k ≤ κ`, as they do the parties. The third costs her even more, because
Bob's strength is far below Alice's.

| Files in `Security` | Step |
|-|-|
| `Eavesdropper` | Eve's tests, and what it means that a network is hard for them. |
| `HiddenSpikes` | What a test makes of spikes with hidden directions. This serves Steps 1 and 3. |
| `Redrawing`, `HighTerms`, `AliceSign` | 1. From Alice's sign to the contraction. |
| `LastLine`, `Separation` | 2. Separating Bob's signal from the noise. |
| `ReplyLast`, `BobSign` | 3. Bob's sign. |
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix MeasureTheory

variable {k n : ℕ}

/-- **Steps 1 and 2.** Eve's correlation with Alice's sign is nearly `ω θ ^ k` times one with Bob's sign in a null
run. -/
theorem from_alice_to_bob (odd : HardAtOddOrders) (k C : ℕ) [NeZero k] : ∀ᶠ n : ℕ in atTop,
    ∀ {H : Network k} {f : Outcomes k n → ℝ}, HardForTests H (side k n) C → RunTest C f →
      |(runMean H n fun o a _ => a * f o) - aliceGain k n * bobGain k n ^ k * bobCorrelation H f|
        ≤ 2 / (side k n : ℝ) ^ 5 + n ^ (2 * k) / √(side k n) := by
  filter_upwards [from_alice_to_contraction odd k C, from_contraction_to_bob k C, eventually_neZero]
    with n first second _ H f hard test
  have hf := test.measurable
  -- Join the two steps for each of Bob's signals. The gain of the filter is at most 1.
  have given (b ψ) (bob : IsSignal H b ψ) :
      |1 * aliceCorrelation H ψ f - aliceGain k n * bobGain k n ^ k * (b * nullMean f ψ)|
        ≤ 2 / (side k n : ℝ) ^ 5 + n ^ (2 * k) / √(side k n) := by
    rw [one_mul]
    refine (abs_sub_le _ _ _).trans (add_le_add (first test bob) ?_)
    grw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos (aliceGain_pos k n), aliceGain_le_one, one_mul, second hard test bob]
  -- Then average over his signal.
  rw [bobCorrelation, ← bobMean_const_mul]
  simpa only [one_mul] using runMean_near H hf test.bounded (fun _ => 1) given

/-- The three steps leave four powers of `n`, each of which is at most `κ² / n⁷`. -/
private theorem total_le (hk : 16 ≤ k) (hn : 7 ≤ n) : 2 / (side k n : ℝ) ^ 5 + n ^ (2 * k) / √(side k n)
    + kappa k n * ((n ^ 3 * bobStrength k n) ^ (k + 2) + 3 / side k n) ≤ kappa k n ^ 2 / (n : ℝ) ^ 6 := by
  have seven : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have compare {x : ℝ} (a b : ℕ) (power : x = (n : ℝ) ^ a / n ^ b) (exponents : a + (8 * k * (k + 1) + 7) ≤ b) :
      x ≤ kappa k n ^ 2 / n ^ 7 :=
    calc x ≤ (n : ℝ) ^ a / n ^ (a + (8 * k * (k + 1) + 7)) :=
          power ▸ div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith) exponents)
      _ = _ := by rw [kappa]; field_simp; ring
  have high_for_alice : 1 / (side k n : ℝ) ^ 5 ≤ kappa k n ^ 2 / n ^ 7 :=
    compare 0 (150 * k ^ 2) (by rw [cast_side]; ring) (by nlinarith only [hk])
  have cuts : n ^ (2 * k) / √(side k n) ≤ kappa k n ^ 2 / n ^ 7 :=
    compare (2 * k) (15 * k ^ 2) (by rw [sqrt_side]) (by nlinarith only [hk])
  have high_for_bob : kappa k n * (n ^ 3 * bobStrength k n) ^ (k + 2) ≤ kappa k n ^ 2 / n ^ 7 :=
    compare (3 * (k + 2)) (4 * k * (2 * k + 3)) (by rw [kappa, bobStrength]; ring) (by nlinarith only [hk])
  have hardness : kappa k n / side k n ≤ kappa k n ^ 2 / n ^ 7 :=
    compare 0 (4 * k * (k + 1) + 30 * k ^ 2) (by rw [kappa, cast_side]; ring) (by nlinarith only [hk])
  calc _ = 2 * (1 / (side k n : ℝ) ^ 5) + n ^ (2 * k) / √(side k n) + kappa k n * (n ^ 3 * bobStrength k n) ^ (k + 2)
          + 3 * (kappa k n / side k n) := by ring
    _ ≤ 7 * (kappa k n ^ 2 / n ^ 7) := by linarith only [high_for_alice, cuts, high_for_bob, hardness]
    _ ≤ n * (kappa k n ^ 2 / n ^ 7) := by gcongr
    _ = _ := by field_simp

/-- **Proposition 14.14,** for a hard network with at least 16 nodes, and with `RunTest` in place of the robust tests.
Eve's correlation with Alice's sign is much smaller than `κ²`. -/
theorem hard_network_hides_sign (odd : HardAtOddOrders) (hk : 16 ≤ k) (C : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ {H : Network k} {f : Outcomes k n → ℝ}, HardForTests H (side k n) C → RunTest C f →
      |runMean H n fun o a _ => a * f o| ≤ kappa k n ^ 2 / (n : ℝ) ^ 6 := by
  have : NeZero k := ⟨by omega⟩
  filter_upwards [from_alice_to_bob odd k C, bob_sign_is_hidden odd k C (by omega), reply_tilts k,
    eventually_ge_atTop 7] with n alice bob tilts hn H f hard test
  have : NeZero n := ⟨by omega⟩
  have nonneg := tilts.nonneg
  have gains : |aliceGain k n * bobGain k n ^ k| ≤ kappa k n := by
    grw [abs_of_nonneg (by positivity), tilts.high, gains_le_kappa]
  have through_bob : |aliceGain k n * bobGain k n ^ k * bobCorrelation H f|
      ≤ kappa k n * ((n ^ 3 * bobStrength k n) ^ (k + 2) + 3 / side k n) := by
    grw [abs_mul, gains, bob hard test]
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans (alice hard test), through_bob, total_le hk hn]

/-- **Proposition 14.14,** with the network that Lemma 14.10 provides. -/
theorem sign_is_hidden (odd : HardAtOddOrders) (near : HardNearThreshold) (C : ℕ) :
    ∃ k ≥ 4, Even k ∧ ∀ᶠ n : ℕ in atTop, ∃ H : Network k, ∀ f : Outcomes k n → ℝ, RunTest C f →
      |runMean H n fun o a _ => a * f o| ≤ kappa k n ^ 2 / (n : ℝ) ^ 6 := by
  obtain ⟨k, hk, even, hard⟩ := exists_network_hard_for_tests odd near C
  have grows : Tendsto (side k) atTop atTop := tendsto_pow_atTop (by positivity)
  refine ⟨k, by omega, even, ?_⟩
  filter_upwards [grows.eventually hard, hard_network_hides_sign odd hk C] with n ⟨H, hard⟩ hidden
  exact ⟨H, fun f test => hidden hard test⟩

end PlantedClique.Pca
