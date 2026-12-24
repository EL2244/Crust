import PlantedClique.Security.BobsReply
import PlantedClique.Security.LinearForms
import PlantedClique.Contiguity.Filtering

/-!
# A null run hides Bob's sign (Section 11.4)

This is where Eve is shown to have no choice but to count. The steps are the paper's.

* **Steps 1 and 2.** All that she sees can be written by a small circuit from signs with the means r b_e μ. Here μ is a
  spike with Bob's signal, b_e is his random sign on the edge `e`, and the pair (r, τ) comes from his filter. What she
  wants to know is τ ∏ b_e.
* **Step 3.** Expand the correlation of her test with this sign (`filtered`) in powers of `r`. The signs b_e remove the
  terms that miss an edge, the sign τ removes the next terms, and the rest are small because spikes are faint. One term
  is left, which is linear in the spike on every edge (`linearPart`).
* **Step 4.** On average over Bob's signal, that term is the correlation of the test with a signed count. If the pattern
  is hard, this is small too.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Complexity Filter Finset Matrix

variable {L : Params} {H : Pattern L.v} {t S : ℕ}

/-! ## Steps 1 and 2. Eve sees a spike -/

/-- A null run in which simulators write the transcripts of the edges. Each is given Bob's signal at his signed
strength. -/
def simulatedRun (sim : H.edges → L.Simulator L.View L.R S) : Law ((H.edges → L.View) × Bool) :=
  (L.bobsChoices H).bind fun bob => (simulate sim fun e => bob.strength e • bob.signal e).map (·, bob.sign)

/-- A null run is nearly a mixture of such runs. `BobsReply.lean` has done the work, one edge at a time. -/
theorem null_run_is_simulated : ∃ c : ℕ, ∀ (L : Params) (H : Pattern L.v),
    ∃ prior : Law (H.edges → L.Simulator L.View L.R (L.m ^ c)),
      Close (1 / L.m ^ 40) (withBobsSign (L.run H false)) (prior.bind simulatedRun) := by
  obtain ⟨c, simulable⟩ := detached_simulable
  refine ⟨c, fun L H => ?_⟩
  obtain ⟨prior, simulated⟩ := Simulable.pi fun _ : H.edges => simulable L
  refine ⟨prior, ?_⟩
  -- The simulators do not depend on Bob's choices, so we may fix those first.
  unfold simulatedRun
  simp only [withBobsSign_run, prior.bind_comm, ← Law.bind_map]
  refine .bind_support _ fun bob chosen => .map ?_ _
  let sent (e : H.edges) := bob.strength e • bob.signal e
  have typical := typical_null chosen
  have bounded (e q) : |sent e q| ≤ 1 :=
    (abs_mul _ _).trans_le (mul_le_one₀ (typical e).strength (abs_nonneg _) ((typical e).bob q))
  have detached : Close (1 / L.m ^ 50) (bob.transcripts 0) (Law.pi fun e => L.detachedTranscript (sent e)) :=
    close_on_all_edges fun e => L.null_close_detached (typical e)
  exact (detached.trans (simulated sent bounded)).mono (by crude)

/-- In a simulated run, a test on the transcript is a test on the signs of a spike. Its correlation with Bob's sign is
what the filter leaves of that test. -/
theorem ex_simulatedRun (sim : H.edges → L.Simulator L.View L.R S) (f : (H.edges → L.View) → ℝ) :
    ((simulatedRun sim).ex fun o => sgn o.2 * f o.1)
      = (spikeOf sim).means.ex (filtered L.ℓ (1 / L.n) fun y => (writeAll sim y).ex f) := by
  -- Scaling the signal on an edge scales the means on that edge.
  have scaled (d : H.edges → L.Dim L.R → ℝ) (ψ : H.edges → L.Cell → ℝ) (θ : H.edges → ℝ) :
      (L.spikeMeans d fun e => θ e • ψ e) = fun q => θ q.1 * L.spikeMeans d ψ q :=
    funext fun q => by simp only [spikeMeans, Pi.smul_apply, smul_eq_mul]; ring
  -- Apart from this, the two sides differ only in the order of the draws.
  simp only [simulatedRun, bobsChoices, simulate_eq, Spike.means, filtered, scaled, Law.ex_bind, Law.ex_map, sgn_beq,
    sgn_signProduct, Fintype.card_coe, (Law.pi (spikeOf sim).secret).ex_comm, Law.ex_const_mul]

/-! ## Step 3. Only the linear part remains -/

/-- What the filter leaves of a test, other than its linear part. -/
def higherTerms (f : (H.edges × L.Slot t → Bool) → ℝ) (μ : H.edges × L.Slot t → ℝ) : ℝ :=
  filtered L.ℓ (1 / L.n) f μ - filterGain (Fintype.card H.edges) L.ℓ (1 / L.n) * linearPart f μ

/-- These terms are small. The filter removes those of degree up to 30 p, and the others come with a factor below
r ^ (30 p) ≤ m⁻³⁰, which they cannot make up for because spikes are faint. -/
theorem higherTerms_small (assumption : PlantedCliqueAssumption) (v C : ℕ) : ∀ᶠ L in large, L.v = v →
    ∀ (H : Pattern L.v) (spike : L.Spike H L.R) f, Tossable (L.m ^ C) f →
      (spike.means.ex fun μ => |higherTerms f μ|) ≤ 1 / (L.m : ℝ) ^ 25 := by
  obtain ⟨p, hp⟩ := exists_p v
  obtain ⟨K, expansion⟩ := faint_filtered (p * 30)
  filter_upwards [spikes_faint assumption v ((C + 206) * K)] with L faint nodes H spike f test
  obtain rfl := hp L nodes
  -- One number `Z` bounds both the size of the test and the number of signs that it reads.
  let Z := L.m ^ (C + 206)
  have le_Z {e : ℕ} (le : e ≤ C + 206) : L.m ^ e ≤ Z := Nat.pow_le_pow_right L.m_pos le
  have test : Tossable Z f := test.mono (le_Z (by omega))
  have few : Fintype.card (H.edges × L.Slot L.R) ≤ Z := (L.card_slots_le H L.R.le_succ).trans (le_Z (by omega))
  have faint : Faint (Z ^ K) (spike.means.bind signs) := pow_mul L.m _ K ▸ faint nodes _ L.R.le_succ H spike
  have bounded (μ) (mem : μ ∈ spike.means.support) (q) : |μ q| ≤ 1 :=
    (spike.abs_means_le mem q).trans (L.one_div_n_pow_le_one 5)
  -- The degree 30 p is at least the number of edges, and within the reach of the filter.
  have low : Fintype.card H.edges ≤ L.p * 30 := by rw [Fintype.card_coe]; linarith [L.card_edges_le H]
  have high : L.p * 30 ≤ Fintype.card H.edges + L.ℓ := le_add_left L.degree_le_ℓ
  calc (spike.means.ex fun μ => |higherTerms f μ|)
    _ ≤ 3 * (1 / (L.n : ℝ)) ^ (L.p * 30 + 1) + 1 / Z :=
        expansion _ _ _ Z spike.means id f (L.two_le_m_pow (by omega)) few bounded faint test L.ℓ (1 / L.n) low high
          (by positivity) L.one_div_n_le_one
    _ ≤ 3 * (1 / (L.m : ℝ) ^ 30) + 1 / L.m ^ 30 := by grw [L.remainder_le, L.one_div_size_le (e := 30) (by omega)]
    _ ≤ _ := by crude

/-- **Step 3.** The filter leaves little of a test but its linear part. -/
theorem filtered_le_linearPart (assumption : PlantedCliqueAssumption) (v C : ℕ) : ∀ᶠ L in large, L.v = v →
    ∀ (H : Pattern L.v) (spike : L.Spike H L.R) f, Tossable (L.m ^ C) f →
      |spike.means.ex (filtered L.ℓ (1 / L.n) f)| ≤ |spike.means.ex (linearPart f)| + 1 / (L.m : ℝ) ^ 25 := by
  filter_upwards [higherTerms_small assumption v C] with L higher nodes H spike f test
  -- The linear part passes the filter with a gain of at most 1.
  let passed := filterGain (Fintype.card H.edges) L.ℓ (1 / L.n) * spike.means.ex (linearPart f)
  have weakened : |passed| ≤ |spike.means.ex (linearPart f)| := by grw [abs_mul, L.abs_filterGain_le, one_mul]
  calc |spike.means.ex (filtered L.ℓ (1 / L.n) f)|
    _ = |passed + spike.means.ex fun μ => higherTerms f μ| := by
        simp only [passed, higherTerms, Law.ex_sub, Law.ex_const_mul, add_sub_cancel]
    _ ≤ |passed| + spike.means.ex fun μ => |higherTerms f μ| := by grw [abs_add_le, Law.abs_ex_le]
    _ ≤ _ := add_le_add weakened (higher nodes H spike f test)

/-! ## Step 4. The linear part is a signed count -/

/-- The linear part of a test is its correlation with a product of linear forms, one for each edge. The average of this
product over a spike is a signed count. -/
theorem Spike.ex_prod_forms (spike : L.Spike H t) (y : H.edges × L.Slot t → Bool) :
    (spike.means.ex fun μ => ∏ e, ∑ q, μ (e, q) * sgn (y (e, q)))
      = (L.s / √L.m) ^ (L.v + 1) * H.count (H.cellForms (fun e => L.meanColumn (spike.secret e)) y) := by
  -- The form of an edge is the inner product of the signal with a matrix `z`, which depends on Bob's vector `d`.
  let z (e : H.edges) (d : L.Dim t → ℝ) (i j : Fin L.m) := ∑ q, L.column d q * sgn (y (e, (q.1, i, j), q.2))
  have by_cells (d ψ e) : ∑ q, L.spikeMeans d ψ (e, q) * sgn (y (e, q)) = ψ e ⬝ᵥ fun x => z e (d e) x.1 x.2 := by
    simp only [dotProduct, z, spikeMeans, column, Fintype.sum_prod_type (α₂ := Fin L.K),
      Fintype.sum_prod_type_right (α₂ := L.Cell), mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  let vectors := Law.pi spike.secret
  calc (spike.means.ex fun μ => ∏ e, ∑ q, μ (e, q) * sgn (y (e, q)))
    _ = vectors.ex fun d => (H.signal L.m L.s).ex fun ψ => ∏ e, ψ e ⬝ᵥ fun x => z e (d e) x.1 x.2 := by
        simp only [vectors, Spike.means, Law.ex_bind, Law.ex_map, by_cells]
    -- By Lemma 7.3(a), the average over the signal is the count of these matrices.
    _ = (L.s / √L.m) ^ (L.v + 1) * vectors.ex fun d => H.count fun e => z e (d e) := by
        simp only [Pattern.ex_signal_prod L.nodes L.s_le_m, Law.ex_const_mul]
    -- The count is linear in every edge, so each of Bob's vectors may be replaced by its mean.
    _ = _ := by
        rw [Pattern.ex_count spike.secret z]
        unfold Pattern.cellForms
        simp only [z, meanColumn, Law.ex_sum, Law.ex_mul_const]

/-- **Step 4.** If the pattern is hard, then the linear part of a test is small on average. -/
theorem linearPart_small (assumption : PlantedCliqueAssumption) (v C : ℕ) : ∀ᶠ L in large, L.v = v →
    ∀ H : Pattern L.v, H.IsHard (C + 30) L.m → ∀ (spike : L.Spike H L.R) f, Tossable (L.m ^ C) f →
      |spike.means.ex (linearPart f)| ≤ 1 / (L.m : ℝ) ^ 25 := by
  filter_upwards [meanColumn_short assumption v, Pattern.hard_on_short_forms v C]
    with L short stays_hard nodes H hard spike f test
  -- The coefficients in the cells come from the means of Bob's vectors, and these are short.
  let w (e : H.edges) := L.meanColumn (spike.secret e)
  have short (e) : l2Norm (w e) ≤ (L.ℓ : ℝ)⁻¹ := (short nodes _ L.R.le_succ _ (spike.tame e)).trans L.four_div_n_sq_le
  calc |spike.means.ex (linearPart f)|
    _ = |(unif _).ex fun y => f y * spike.means.ex fun μ => ∏ e, ∑ q, μ (e, q) * sgn (y (e, q))| := by
        unfold linearPart
        simp only [spike.means.ex_comm, Law.ex_const_mul]
    _ = |(L.s / √L.m) ^ (L.v + 1)| * |(unif _).ex fun y => f y * H.count (H.cellForms w y)| := by
        simp only [w, spike.ex_prod_forms, mul_left_comm (f _), Law.ex_const_mul, abs_mul]
    _ ≤ |(unif _).ex fun y => f y * H.count (H.cellForms w y)| := by grw [L.abs_signal_factor_le, one_mul]
    _ ≤ _ := stays_hard nodes H hard w short f test

/-! ## The steps together -/

/-- If the pattern is hard, then a simulated run hides Bob's sign. -/
theorem simulatedRun_hides (assumption : PlantedCliqueAssumption) (v c C : ℕ) : ∀ᶠ L in large, L.v = v →
    ∀ H : Pattern L.v, H.IsHard (C + c + 33) L.m → ∀ sim : H.edges → L.Simulator L.View L.R (L.m ^ c),
      SignIsHidden (L.m ^ C) (2 / (L.m : ℝ) ^ 25) (simulatedRun sim) := by
  filter_upwards [filtered_le_linearPart assumption v (C + c + 3), linearPart_small assumption v (C + c + 3)]
    with L step_3 step_4 nodes H hard sim f test
  -- Eve's test, run after the simulators.
  let g (y : H.edges × L.Slot L.R → Bool) := (writeAll sim y).ex f
  have test : Tossable (L.m ^ (C + c + 3)) g := tossable_writeAll sim test
  calc |(simulatedRun sim).ex fun o => sgn o.2 * f o.1|
    _ = |(spikeOf sim).means.ex (filtered L.ℓ (1 / L.n) g)| := by rw [ex_simulatedRun]
    _ ≤ |(spikeOf sim).means.ex (linearPart g)| + 1 / L.m ^ 25 := step_3 nodes H (spikeOf sim) g test
    _ ≤ 1 / L.m ^ 25 + 1 / L.m ^ 25 := add_le_add (step_4 nodes H hard (spikeOf sim) g test) le_rfl
    _ = 2 / L.m ^ 25 := by ring

/-- **Proposition 11.8.** There is an absolute constant `c₀` such that, if the pattern is `(C + c₀)`-hard, then no test
of size `m ^ C` on the transcript of a null run has a correlation above m⁻²⁰ with Bob's sign. -/
theorem null_runs (assumption : PlantedCliqueAssumption) : ∃ c₀ : ℕ, ∀ v C, ∀ᶠ L in large, L.v = v →
    ∀ H : Pattern L.v, H.IsHard (C + c₀) L.m →
      SignIsHidden (L.m ^ C) (1 / (L.m : ℝ) ^ 20) (withBobsSign (L.run H false)) := by
  obtain ⟨c, simulated⟩ := null_run_is_simulated
  refine ⟨c + 33, fun v C => ?_⟩
  filter_upwards [simulatedRun_hides assumption v c C] with L hides nodes H hard
  obtain ⟨prior, close⟩ := simulated L H
  have mixture : SignIsHidden (L.m ^ C) (2 / L.m ^ 25) (prior.bind simulatedRun) :=
    .mix prior (hides nodes H (by rwa [add_assoc]))
  exact (mixture.of_close close).mono le_rfl (by crude)

end PlantedClique.Params
