import PlantedClique.Security.Posterior
import PlantedClique.Security.Spikes
import PlantedClique.Security.Transcripts

/-!
# Writing a transcript from a spike (Corollary 11.3)

Suppose that a party's signal enters a transcript only through signs Sg_K(ρ c φᵀ), and that the rest of the transcript
leaves `c` tame. Then we may draw that rest first. What remains is a *simulator*: a tame law for `c`, and a small
circuit that writes out the transcript from those signs. After a small change, real runs have this form for Alice, and
null runs for Bob.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Complexity Finset Matrix

variable (L : Params) {X V : Type} [Bits V] {j t S : ℕ} {φ : L.Cell → ℝ}

/-- The signs that carry a signal `φ` along the vector `c`. -/
def carry (c : L.Dim t → ℝ) (φ : L.Cell → ℝ) : Law (L.Slot t → Bool) := spread L.K (L.ρ • outer c φ)

/-- A tame law for a party's vector, and a random circuit that writes a transcript from the signs that carry its signal,
with at most `S` gates for each bit of the transcript. -/
structure Simulator (V : Type) [Bits V] (t S : ℕ) where
  secret : Law (L.Dim t → ℝ)
  write : (L.Slot t → Bool) → Law V
  tame : L.TameSecret secret
  circuit : RandomCirc S write

/-- The transcript that a simulator gives for the signal `φ`. -/
def Simulator.run {L : Params} (sim : L.Simulator V t S) (φ : L.Cell → ℝ) : Law V :=
  (sim.secret.bind (L.carry · φ)).bind sim.write

/-- For every `φ` with entries in [-1, 1], the transcript `view φ` is close to what a random simulator gives. The
simulator is drawn without knowing `φ`. -/
def Simulable (t S : ℕ) (view : (L.Cell → ℝ) → Law V) : Prop :=
  ∃ prior : Law (L.Simulator V t S), ∀ φ, (∀ q, |φ q| ≤ 1) → Close (1 / (L.m : ℝ) ^ 55) (view φ) (prior.bind (·.run φ))

variable {L} in
theorem Simulable.congr {view view' : (L.Cell → ℝ) → Law V} (h : L.Simulable t S view) (same : ∀ φ, view' φ = view φ) :
    L.Simulable t S view' :=
  funext same ▸ h

/-! ## From a nearly tame vector to a tame one -/

open Classical in
/-- A vector with an absurdly large entry is replaced by 0. -/
def discardLarge (u : L.Dim t → ℝ) : L.Dim t → ℝ := if ∀ i, |u i| ≤ √L.K then u else 0

/-- Nearby vectors carry a signal in nearly the same way. -/
theorem close_carry (ht : t ≤ L.R + 1) (hφ : ∀ q, |φ q| ≤ 1) (c u : L.Dim t → ℝ) :
    Close (L.m ^ 110 * l2Norm (c - u)) (L.carry c φ) (L.carry u φ) := by
  -- The mean of each sign is one entry of the vector, times a weight of at most 1 / √K.
  let weight (q : L.Slot t) := |L.ρ * φ q.1.2 / √L.K|
  have total : ∑ q, weight q ≤ L.m ^ 110 := by simp only [weight]; crude [hφ]
  refine (close_signs _ _).mono ?_
  calc _ = ∑ q, weight q * |(c - u) q.1.1| / 2 := sum_congr rfl fun q _ => by
        rw [← abs_mul]
        exact congrArg (|·| / 2) (by simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, outer]; ring)
    _ ≤ ∑ q, weight q * l2Norm (c - u) :=
        sum_le_sum fun q _ => by grw [half_le_self (by positivity), abs_apply_le_l2Norm (c - u)]
    _ ≤ _ := by grw [← sum_mul, total]

/-- The same bound holds if `u` may be discarded. For then it is so far from a modest `c` that the bound exceeds 1. -/
theorem close_carry_discardLarge (ht : t ≤ L.R + 1) (hφ : ∀ q, |φ q| ≤ 1) {c : L.Dim t → ℝ} (modest : L.Modest c)
    (u : L.Dim t → ℝ) : Close (L.m ^ 110 * l2Norm (c - u)) (L.carry c φ) (L.carry (L.discardLarge u) φ) := by
  unfold discardLarge
  split_ifs with small
  · exact L.close_carry ht hφ c u
  obtain ⟨i, far⟩ := not_forall.1 small
  have gap : (L.ℓ : ℝ) + 1 ≤ √L.K := by crude
  refine (close_one _ _).mono (one_le_mul_of_one_le_of_one_le (one_le_pow₀ L.one_le_m) ?_)
  linarith [modest i, abs_sub_abs_le_abs_sub (u i) (c i), l2Norm_sub_comm c u,
    show |u i - c i| ≤ _ from abs_apply_le_l2Norm (u - c) i]

variable {L}

/-- Discarding keeps a vector tame, because a reduction can guess whether it happens. -/
theorem Tame.tameSecret {μ : Law (L.Dim t → ℝ)} (h : L.Tame j (L.n * √L.m) μ) (few : j < 10 ^ 5 * L.p ^ 2) :
    L.TameSecret (μ.map L.discardLarge) where
  tame := by
    have either : ∀ kept : Bool, L.Tame j (L.n * √L.m) (μ.bind fun u => .pure (if kept then u else 0))
      | true => h
      | false => by simpa using (Tame.pure 0).mono j.zero_le (l2Norm_zero.trans_le (by positivity))
    have guessed := Tame.guess (j' := 1) μ (fun u => decide (∀ i, |u i| ≤ √L.K)) (by simpa using L.two_le_n)
      (fun _ => mem_univ _) (by positivity) either
    exact (guessed.mono few le_rfl).congr (by simp [discardLarge, Law.map])
  bounded c mem i := by
    obtain ⟨u, -, rfl⟩ := Law.mem_support_map.1 mem
    unfold discardLarge
    split_ifs with small
    exacts [small i, by simp]

/-- A nearly tame vector that is mostly modest carries every signal nearly as some tame vector does. -/
theorem AsTameAsNoise.exists_tameSecret {κ : Law (L.Dim t → ℝ)} (h : L.AsTameAsNoise κ) (ht : t ≤ L.R + 1) :
    ∃ κ' : Law (L.Dim t → ℝ), L.TameSecret κ' ∧ ∀ φ, (∀ q, |φ q| ≤ 1) →
      Close (1 / L.m ^ 60 + κ.pr (¬ L.Modest ·)) (κ.bind (L.carry · φ)) (κ'.bind (L.carry · φ)) := by
  classical
  -- The vector `c` is coupled with a tame neighbor `u`, which we take unless it is absurdly large.
  obtain ⟨π, rfl, tame, near⟩ := NearlyTame.mono h le_rfl (L.first_norm_le ht)
  refine ⟨_, tame.tameSecret (L.secret_sets_lt ht), fun φ hφ => ?_⟩
  have each (c u : L.Dim t → ℝ) : Close (L.m ^ 110 * l2Norm (c - u) + if ¬ L.Modest c then 1 else 0)
      (L.carry c φ) (L.carry (L.discardLarge u) φ) := by
    split_ifs with modest
    · simpa only [add_zero] using L.close_carry_discardLarge ht hφ modest u
    · exact (close_one _ _).mono (le_add_of_nonneg_left (by positivity))
  have on_average : L.m ^ 110 * (π.ex fun ω => l2Norm (rowSum ω.1 - ω.2)) ≤ 1 / L.m ^ 60 :=
    calc _ ≤ L.m ^ 110 * (L.n * √L.m / L.m ^ 200) := by gcongr
      _ ≤ _ := by crude [L.abs_sqrt_le_m (Nat.le_self_pow two_ne_zero _)]
  refine (Close.bind_ex π fun ω => each (rowSum ω.1) ω.2).mono ?_
  grw [Law.ex_add, Law.ex_const_mul, on_average, Law.pr_map, Law.pr_eq]

/-- **Corollary 11.3,** for the one linear map that is needed, and with the circuit built in. A transcript can be
simulated if a circuit writes it from something that leaves a party's vector tame, and from the signs that carry that
party's signal. -/
theorem LeavesTame.simulable {reveal : L.Secret t → Law X} (h : L.LeavesTame reveal) (ht : t ≤ L.R + 1)
    {write : X → (L.Slot t → Bool) → Law V} (circuit : ∀ seen, RandomCirc S (write seen)) :
    L.Simulable t S fun φ => (L.withCopy reveal).bind fun (seen, c) => (L.carry c φ).bind (write seen) := by
  have rounds : |(t : ℝ)| ≤ 2 * L.p := by rw [Nat.abs_cast]; exact_mod_cast L.R_add_one ▸ ht
  -- Draw first what is revealed, together with the law `κ` that this leaves for the vector.
  obtain ⟨prior, close⟩ := Given.mono (δ := 1 / (L.m : ℝ) ^ 57) h (by crude [rounds])
  -- The vector is almost always modest before anything is revealed, so on average it still is afterwards.
  have modest : (prior.ex fun (_, κ) => κ.1.pr (¬ L.Modest ·)) ≤ 1 / L.m ^ 56 := by
    have copies := (close.map Prod.snd).symm
    simp only [withCopy, Law.bind_map, Law.map_map, Law.map_const] at copies
    exact ((copies.pr_le (¬ L.Modest ·)).trans (add_le_add (L.pr_copy_not_modest ht) le_rfl)).trans (by crude)
  -- So `κ` may be replaced by a tame law. That law and the circuit are the simulator.
  choose secret tame alike using fun κ : {κ : Law (L.Dim t → ℝ) // L.AsTameAsNoise κ} => κ.2.exists_tameSecret ht
  refine ⟨prior.map fun (seen, κ) => ⟨secret κ, write seen, tame κ, circuit seen⟩, fun φ hφ => ?_⟩
  have conditioned := close.bind_left fun (seen, c) => (L.carry c φ).bind (write seen)
  have replaced := Close.bind_ex prior fun ω => (alike ω.2 φ hφ).bind_left (write ω.1)
  rw [Law.ex_add, Law.ex_const] at replaced
  exact (conditioned.trans (replaced.mono (add_le_add le_rfl modest))).mono (by crude)

/-! ## All edges together -/

variable {H : Pattern L.v} {c C : ℕ}

/-- The transcripts that one simulator on each edge gives for the signal `φ`. -/
def simulate (sim : H.edges → L.Simulator V t S) (φ : H.edges → L.Cell → ℝ) : Law (H.edges → V) :=
  Law.pi fun e => (sim e).run (φ e)

/-- The edges are simulated independently. -/
theorem Simulable.pi {view : H.edges → (L.Cell → ℝ) → Law V} (h : ∀ e, L.Simulable t S (view e)) :
    ∃ prior : Law (H.edges → L.Simulator V t S), ∀ φ : H.edges → L.Cell → ℝ, (∀ e q, |φ e q| ≤ 1) →
      Close (1 / (L.m : ℝ) ^ 50) (Law.pi fun e => view e (φ e)) (prior.bind fun sim => simulate sim φ) := by
  choose prior close using h
  refine ⟨Law.pi prior, fun φ hφ => ?_⟩
  simpa only [Law.pi_bind, simulate] using close_on_all_edges fun e => close e _ (hφ e)

/-- The tame laws of the simulators specify a spike. -/
def spikeOf (sim : H.edges → L.Simulator V t S) : L.Spike H t := ⟨fun e => (sim e).secret, fun e => (sim e).tame⟩

/-- Their circuits, side by side, write the transcripts of all edges from the signs of that spike. -/
def writeAll (sim : H.edges → L.Simulator V t S) (y : H.edges × L.Slot t → Bool) : Law (H.edges → V) :=
  Law.pi fun e => (sim e).write fun q => y (e, q)

/-- So the simulators together apply one random circuit to signs whose means are a spike. -/
theorem simulate_eq (sim : H.edges → L.Simulator V t S) (φ : H.edges → L.Cell → ℝ) :
    simulate sim φ = (Law.pi (spikeOf sim).secret).bind fun c => (signs (L.spikeMeans c φ)).bind (writeAll sim) := by
  simp only [simulate, Simulator.run, Law.pi_bind, Law.bind_bind, signs, Law.pi_uncurry (ι := H.edges)]
  rfl

theorem randomCirc_writeAll (sim : H.edges → L.Simulator V t (L.m ^ c)) : RandomCirc (L.m ^ (c + 1)) (writeAll sim) :=
  .pi fun e => ((sim e).circuit.call (localCirc_wires (by fun_prop))).mono (by have := L.size_le c; omega)

/-- A test on the transcripts becomes a slightly larger test on those signs. -/
theorem tossable_writeAll (sim : H.edges → L.Simulator V t (L.m ^ c)) {f : (H.edges → V) → ℝ}
    (test : Tossable (L.m ^ C) f) : Tossable (L.m ^ (C + c + 3)) fun y => (writeAll sim y).ex f :=
  (Tossable.ex (randomCirc_writeAll sim) (test.rewire IsProj.id.snd)).mono (L.composed_size_le C (c + 1))

end PlantedClique.Params
