import PlantedClique.Security.Simulators
import PlantedClique.Protocol.Blind

/-!
# What is small on null runs is small on real ones (Section 11.3)

1. By Lemma 9.5, we may suppose that Bob replies before Alice has drawn her secrets. Then only her first message depends
   on her signal.
2. The rest of the transcript leaves her vector tame, so a simulator can write the transcript of each edge.
3. A real run is then a circuit applied to the signs of a spike, a null run is the same circuit applied to uniform
   signs, and spikes are faint.

These are the paper's steps. But the first costs only a factor `n` and an error m⁻⁵⁰ here, where the paper pays m² and
2 m⁻², so the result is sharper.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Complexity Filter Finset

/-! ## Step 1. Bob replies first -/

/-- The transcript of an edge on which Bob replies first, as a function of Alice's signal `φ`. -/
def blindTranscript (L : Params) (ψ : L.Cell → ℝ) (θ : ℝ) (φ : L.Cell → ℝ) : Law L.View :=
  ((L.blindOpening φ ψ θ).bind L.finish).map Prod.fst

section

variable {L : Params} {H : Pattern L.v} {bob : L.Choices H}

/-- Such transcripts on all edges. -/
def Choices.blindTranscripts (bob : L.Choices H) (φ : H.edges → L.Cell → ℝ) : Law (H.edges → L.View) :=
  Law.pi fun e => L.blindTranscript (bob.signal e) (bob.strength e) (φ e)

/-- In a real run, no event is more than about `n` times as likely as it would be if Bob replied first. -/
theorem real_below_blind (chosen : bob ∈ (L.bobsChoices H).support) : Below L.n (1 / (L.m : ℝ) ^ 50)
    ((H.signal L.m L.s).bind bob.transcripts) ((H.signal L.m L.s).bind bob.blindTranscripts) := by
  -- An edge with typical inputs costs a factor 2, and there are fewer than lg n edges.
  have one_edge {φ ψ θ} (typical : L.Typical φ ψ θ) :
      Below 2 (1 / L.m ^ 55) (L.transcript φ ψ θ) (L.blindTranscript ψ θ φ) :=
    ((L.opening_below_blind typical).bind_left _).map _
  have doubling : |(2 : ℝ) ^ Fintype.card H.edges| ≤ L.n := by
    rw [abs_of_pos (by positivity), Fintype.card_coe, n]
    exact_mod_cast Nat.pow_le_pow_right two_pos (by linarith [L.card_edges_le H, L.p_le_ℓ])
  -- The inputs are typical unless the two signals overlap too much, and that is rare.
  let apart (φ : H.edges → L.Cell → ℝ) := ∀ e, |φ e ⬝ᵥ bob.signal e| ≤ L.ν
  have rare : (H.signal L.m L.s).pr (¬ apart ·) ≤ L.p * L.tiny := by
    simpa only [apart, not_forall, not_le] using L.pr_overlap_le (signal_of_chosen chosen)
  have all_edges := Below.bind_of_good (H.signal L.m L.s) apart (by positivity) (by positivity) fun φ hφ overlap =>
    .pi one_le_two (by positivity) fun e => one_edge (typical_of_chosen (real := true) chosen hφ (overlap e))
  exact all_edges.mono (le_of_abs_le doubling)
    ((add_le_add le_rfl rare).trans (by crude [doubling, L.abs_card_edges_le H]))

/-- In a null run it makes almost no difference who goes first. -/
theorem null_close_blind (chosen : bob ∈ (L.bobsChoices H).support) :
    Close (1 / L.m ^ 50) (bob.transcripts 0) (bob.blindTranscripts 0) :=
  close_on_all_edges fun e => ((L.opening_close_blind (typical_null chosen e)).bind_left _).map _

end

/-! ## Step 2. Conditioning on the rounds -/

/-- Once Bob replies first, an edge can be simulated from the signs that carry Alice's signal. -/
theorem blind_simulable : ∃ c : ℕ, ∀ (L : Params) ψ θ, L.Simulable (L.R + 1) (L.m ^ c) (L.blindTranscript ψ θ) := by
  obtain ⟨c, rebuild⟩ := randomCirc_rebuild
  refine ⟨c + 1, fun L ψ θ => ?_⟩
  -- Reveal the signs that Bob reads, and all of the transcript but Alice's first message. That leaves her vector tame.
  let reveal (x : L.Secret (L.R + 1)) := (unif L.Cover).bind fun cover => (L.fresh L.R).bind fun (y, d) =>
    (L.reply θ d (L.overheard ψ cover)).bind fun X =>
      (takeTurns L.speak L.R (X, x, y)).map fun (rounds, _, last, _) => (cover, X, rounds, last)
  have tame : L.LeavesTame reveal :=
    .mix _ fun _ => .mix _ fun (y, _) => .mix _ fun X => ((L.rounds_leave_tame le_rfl X).1 y).map _
  -- A circuit fills in that message from the signs Y₀ that carry her signal.
  let write (seen : L.Cover × _) (Y₀ : L.Carrier) : Law L.View := (L.rebuild ψ seen.1 Y₀).map (·, seen.2)
  have circuit (seen) : RandomCirc (L.m ^ (c + 1)) (write seen) :=
    ((rebuild L ψ seen.1).map (localCirc_wires (by fun_prop))).mono (by have := L.size_le c; omega)
  -- This is our transcript, with the draws in another order.
  refine (tame.simulable le_rfl circuit).congr fun φ => Law.ext' fun F => ?_
  simp only [reveal, write, blindTranscript, blindOpening, finish, withCopy, carry, Law.ex_bind, Law.ex_map,
    Law.ex_const, (L.fresh (L.R + 1)).ex_comm, (takeTurns L.speak L.R _).ex_comm]

/-! ## Step 3. Comparison with a null run -/

/-- On simulated edges, Alice's signal hardly increases any efficient statistic, because spikes are faint. -/
theorem simulated_stays_small (assumption : PlantedCliqueAssumption) (v c C : ℕ) : ∀ᶠ L in large, L.v = v →
    ∀ (H : Pattern L.v) (sim : H.edges → L.Simulator L.View (L.R + 1) (L.m ^ c)),
      StaysSmall (L.m ^ C) 3 (1 / (L.m : ℝ) ^ 20) ((H.signal L.m L.s).bind (simulate sim)) (simulate sim 0) := by
  filter_upwards [spikes_faint assumption v (C + c + 20)] with L faint nodes H sim
  have real : (H.signal L.m L.s).bind (simulate sim) = ((spikeOf sim).means.bind signs).bind (writeAll sim) := by
    rw [funext (simulate_eq sim), Law.bind_comm]
    rfl
  have no_spike (c : H.edges → L.Dim (L.R + 1) → ℝ) : signs (L.spikeMeans c 0) = unif _ :=
    (congrArg signs (funext fun _ => by simp [spikeMeans])).trans signs_zero
  have null : simulate sim 0 = (unif _).bind (writeAll sim) := by simp only [simulate_eq, no_spike, Law.bind_const]
  rw [real, null]
  refine .bind ?_ zero_le_three (randomCirc_writeAll sim)
  exact (faint nodes _ le_rfl H (spikeOf sim)).staysSmall.mono
    ((L.composed_size_le _ _).trans (Nat.pow_le_pow_right L.m_pos (by omega))) le_rfl (L.one_div_size_le (by omega))

/-- The three steps together, for fixed choices of Bob. -/
theorem transcripts_stay_small (assumption : PlantedCliqueAssumption) (v C : ℕ) : ∀ᶠ L in large, L.v = v →
    ∀ H : Pattern L.v, ∀ bob ∈ (L.bobsChoices H).support,
      StaysSmall (L.m ^ C) (L.m ^ 2) (1 / L.m ^ 10) ((H.signal L.m L.s).bind bob.transcripts) (bob.transcripts 0) := by
  obtain ⟨c, simulable⟩ := blind_simulable
  filter_upwards [simulated_stays_small assumption v c C] with L step_3 nodes H bob chosen
  -- The simulators are drawn before Alice's signal, so the same ones serve for both kinds of run.
  obtain ⟨prior, simulated⟩ := Simulable.pi fun e => simulable L (bob.signal e) (bob.strength e)
  let real := (H.signal L.m L.s).bind fun φ => prior.bind fun sim => simulate sim φ
  let null := prior.bind fun sim => simulate sim 0
  have small : StaysSmall (L.m ^ C) 3 (1 / L.m ^ 20) real null := by
    rw [show real = _ from Law.bind_comm _ prior _]
    exact .mix prior zero_le_three fun sim _ => step_3 nodes H sim
  -- Going back to the true runs costs a factor `n` on one side, and almost nothing on the other.
  have true_real : Below L.n (1 / L.m ^ 40) ((H.signal L.m L.s).bind bob.transcripts) real :=
    have close := Close.bind_support (H.signal L.m L.s) fun φ hφ => simulated φ (Pattern.abs_signal_le hφ)
    ((real_below_blind chosen).trans (.of_close close) L.n.cast_nonneg).mono (mul_one _).le (by crude)
  have true_null : Close ((1 / L.m ^ 20) ^ 2) null (bob.transcripts 0) :=
    ((null_close_blind chosen).trans (simulated 0 (by simp))).symm.mono (by crude)
  exact ((small.of_close true_null zero_le_three (by positivity)).of_below true_real L.n.cast_nonneg).mono le_rfl
    (by crude) (by crude)

/-- **Proposition 11.7,** in a sharper form. An efficient statistic of the transcript and of Bob's sign that is small on
null runs is small on real runs. The exponents do not depend on the pattern. -/
theorem real_runs (assumption : PlantedCliqueAssumption) (v C : ℕ) : ∀ᶠ L in large, L.v = v → ∀ H : Pattern L.v,
    StaysSmall (L.m ^ C) (L.m ^ 2) (1 / L.m ^ 10) (withBobsSign (L.run H true)) (withBobsSign (L.run H false)) := by
  filter_upwards [transcripts_stay_small assumption v (C + 1)] with L small nodes H
  -- Bob's choices have the same law in both kinds of run. Once they are fixed, his sign is a constant.
  rw [withBobsSign_run, withBobsSign_run]
  refine .mix _ (sq_nonneg _) fun bob chosen => ?_
  refine .bind ?_ (sq_nonneg _) (.pure (localCirc_wires (IsProj.id.prodMk (.const bob.sign))))
  exact (small nodes H bob chosen).mono (by have := L.size_le C; omega) le_rfl le_rfl

end PlantedClique.Params
