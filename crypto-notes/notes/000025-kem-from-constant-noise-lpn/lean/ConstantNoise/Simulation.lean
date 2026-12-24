import ConstantNoise.Background.Powers
import ConstantNoise.Simulation.Advantage
import ConstantNoise.Simulation.Hybrids

/-!
# From an attacker to a rare event

To learn anything about a shared key, an attacker must complete a chain for the message of the challenge. This event is
called Ask, and a simulation can watch for it without any secret key. If the noisy matrix in the challenge is replaced by
a uniform one, the message is hidden and Ask is very unlikely. The two reductions show that it stays rare as we restore
first the ciphertext and then the public key.

The folder `Simulation` is best read in this order.
* `Simulator` defines the simulation and the experiments, and `Intermediate` the game between it and the real one.
* `Planting`, `Agreement` and `Advantage` compare the real and the random game with the intermediate game.
* `Guesses`, `BadEvents` and `FailureSearch` bound the bad events, by the lemma in `FreshBlocks`.
* `Honest` compares the intermediate game with the simulation, and `Hybrids` compares the experiments.

The other files support these.
* The hash inputs of the scheme: `Uses`, `Inputs`, `Messages`, `SecretSets`.
* Changing a random oracle: `Reprogramming`, `Chains`, `Ends`. Its share of failing encryptions: `FailureShare`.
* The attacker's queries: `Traces`, `QueryBounds`.
* The simulation with an oracle that is drawn in advance: `Books`, `LazySampling`, `FixedOracle`.

With the same tools, `Correctness` carries the bound on failures over to a whole exchange.
-/

noncomputable section
namespace ConstantNoise
variable {U c T qD : ℕ} {A : Attacker U} {ε α : ℝ}

theorem FailuresAreRare.mean_le (failure : FailuresAreRare) : uniformSets.ex worstFailure ≤ 1.24 / 2 ^ 118 := by
  refine (le_of_lt failure).trans ?_
  rw [show (-117.7 : ℝ) = 0.3 - (118 : ℕ) by norm_num, Real.rpow_sub two_pos, Real.rpow_natCast]
  exact div_le_div_of_nonneg_right (two_rpow_le 3) (by positivity)

/-- The setting of the theorem. The advantage is to be at most `ε`, which we may take to be at most 1. -/
structure Setting (A : Attacker U) (c T qD : ℕ) (ε : ℝ) : Prop where
  within : A.Within T qD (U * c)
  keys : U ≤ 2 ^ 7
  challenges : U * c ≤ 2 ^ 64
  budget : 2 ^ 143 * ε = T + 125000000 * qD + 2 ^ 36 * (U * c) + 2 ^ 38 * U
  le_one : ε ≤ 1

/-- Each of the attacker's resources is at most a multiple of `ε`. -/
theorem Setting.counts (setting : Setting A c T qD ε) :
    T ≤ 2 ^ 143 * ε ∧ qD ≤ 2 ^ 117 * ε ∧ U * c ≤ 2 ^ 107 * ε ∧ U ≤ 2 ^ 105 * ε := by
  have nonneg := Nat.cast_nonneg (α := ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [setting.budget, nonneg T, nonneg qD, nonneg U, mul_nonneg (nonneg U) (nonneg c)]

/-- A run of the experiment costs at most 2^143 ε, together with its preparation by the solver. -/
def WithinBudget {X : Type} [Complexity.Bits X] (ε : ℝ) (E : X → Law Bool) : Prop :=
  ∃ time : ℕ, Experiment time E ∧ time + 210 * 10 ^ 9 ≤ 2 ^ 143 * ε

variable [NeZero U] [NeZero c]

/-! ## Simulation without the secret keys -/

/-- **The advantage is at most Pr[Ask] + 0.003 ε.** -/
theorem advantage_le_ask (failure : FailuresAreRare) (compression : CompressionAddsNoise) {decaps} (isDecaps : IsDecaps decaps)
    (setting : Setting A c T qD ε) : ∃ B₀, ∀ B ≥ B₀, advantage decaps A c (randomOracle B) ≤ askChance A c + 0.003 * ε := by
  have asks := setting.within.queriesAtMost
  have hashes : ((T / 153600 : ℕ) : ℝ) ≤ T / 153600 := Nat.cast_div_le
  generalize T / 153600 = Q at asks hashes
  obtain ⟨B₁, intermediate⟩ := advantage_le_intermediate isDecaps asks setting.challenges
  obtain ⟨B₂, fits⟩ := setting.within.exists_cutOff
  refine ⟨B₁ + B₂ + 2 ^ 27, fun B large => ?_⟩
  have random := isRandom_randomOracle (B := B) (by omega)
  -- Both games agree with the intermediate game, unless Ask or a bad event occurs in it.
  replace intermediate := intermediate B (by omega) _ random
  -- The intermediate game is close to the simulation.
  have ask := ask_le_askChance compression random (fits B (by omega)) setting.challenges
  -- The bad events are rare. The largest term is the search for a failure under 2^7 keys, which is below 0.0023 ε.
  have bad := bad_is_rare random asks setting.challenges
  have search : (Q : ℝ) / 2 ^ 24 * (U * (33 / 32 * uniformSets.ex worstFailure + 1 / 2 ^ 122)) ≤
      Q / 2 ^ 24 * (2 ^ 7 * (33 / 32 * (1.24 / 2 ^ 118) + 1 / 2 ^ 122)) := by
    have := uniformSets.const_le_ex worstFailure_nonneg
    have := failure.mean_le
    have : (U : ℝ) ≤ 2 ^ 7 := by exact_mod_cast setting.keys
    gcongr
  obtain ⟨cost, decapsulations, challenges, keys⟩ := setting.counts
  rw [Nat.cast_mul] at intermediate ask
  linarith [Nat.cast_nonneg (α := ℝ) U]

/-! ## The solvers are within the assumed costs -/

namespace Setting
variable (setting : Setting A c T qD ε)
include setting

theorem withinBudget (cheap : ExperimentsAreCheap) : WithinBudget ε (keyExperiment A c) ∧
    WithinBudget ε (columnExperiment A c watchMessage) ∧ WithinBudget ε (columnExperiment A c watchSalt) := by
  obtain ⟨time, total⟩ : ∃ time, time + 210 * 10 ^ 9 = T + 125000000 * qD + 2 ^ 36 * (U * c) + 2 ^ 38 * U :=
    ⟨_, Nat.sub_add_cancel (by have := NeZero.pos U; omega)⟩
  have run : (time : ℝ) + 210 * 10 ^ 9 = 2 ^ 143 * ε := by rw [setting.budget]; exact_mod_cast total
  have short : time < 2 ^ 143 := by rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith [setting.le_one]
  obtain ⟨onKeys, onMessage, onSalt⟩ := cheap U c T qD A setting.keys setting.challenges setting.within time total short
  exact ⟨⟨time, onKeys, run.le⟩, ⟨time, onMessage, run.le⟩, ⟨time, onSalt, run.le⟩⟩

/-- The share of one challenge in `ε` is not too small. -/
theorem share_large (share : ε ≤ U * c * α) : 1 / 2 ^ 107 ≤ α ∧ ε ≤ 2 ^ 64 * α := by
  have pos : (0 : ℝ) < U * c := by exact_mod_cast NeZero.pos (U * c)
  have few : (U * c : ℝ) ≤ 2 ^ 64 := by exact_mod_cast setting.challenges
  have large : 1 / 2 ^ 107 ≤ α := le_of_mul_le_mul_left (by linarith [setting.counts.2.2.1]) pos
  exact ⟨large, share.trans (mul_le_mul_of_nonneg_right few (le_trans (by positivity) large))⟩

/-- The reduction from LPN applies to probabilities of the order ε / N. -/
theorem by_lpn (columns : ColumnsStayRare) (hard : Assumptions U) {E} (affordable : WithinBudget ε E) (share : ε ≤ U * c * α)
    (le_one : α ≤ 1) :
    (chance E (unif _) ≤ 0.236 ^ 2 * α → chance E lpnInput ≤ 0.256 ^ 2 * α) ∧
    (chance E lpnInput ≤ 1.001 ^ 2 * α → chance E (unif _) ≤ 1.021 ^ 2 * α) := by
  obtain ⟨time, experiment, cost⟩ := affordable
  obtain ⟨large, share⟩ := setting.share_large share
  have short : time ≤ 2 ^ 143 := by rw [← Nat.cast_le (α := ℝ)]; push_cast; linarith [setting.le_one]
  exact columns hard.1 time E experiment short α large le_one (by linarith)

omit [NeZero c] in
/-- The reduction from SD applies to probabilities of the order ε / U. -/
theorem by_decoding (keys : KeysStayRare) (hard : Assumptions U) {E} (affordable : WithinBudget ε E) (share : ε = U * α) :
    chance E (unif _) ≤ 0.256 ^ 2 * α → chance E honestKey ≤ 0.998 ^ 2 * α := by
  obtain ⟨time, experiment, cost⟩ := affordable
  have one : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (NeZero.pos U)
  have large : 1 / 2 ^ 105 ≤ α := le_of_mul_le_mul_left (by linarith [setting.counts.2.2.2]) (zero_lt_one.trans_le one)
  have le_one : α ≤ 1 := (le_mul_of_one_le_left (le_trans (by positivity) large) one).trans (share.ge.trans setting.le_one)
  exact keys U (NeZero.pos U) setting.keys hard.2 time E experiment α large le_one (by linarith)

/-! ## The hybrid argument -/

omit [NeZero U] [NeZero c] in
/-- A chain costs at least 128 · 153,600 operations, so the attacker completes at most 0.854 · 2^119 ε of them. -/
theorem few_chains : ∃ q ≤ 2 ^ 119, (q : ℕ) * (153600 * 128) ≤ 2 ^ 143 * ε ∧
    ∀ M (Z : Fin U × Fin c → Body) m, ∀ o ∈ (simulate A M Z m).support, o.books.Counts q := by
  have cost := setting.counts.1
  have short : T ≤ 2 ^ 143 := by rw [← Nat.cast_le (α := ℝ)]; push_cast; linarith [setting.le_one]
  exact ⟨T / 153600 / 128, by omega, le_trans (by exact_mod_cast (by omega)) cost, simulate_counts setting.within (by omega)⟩

/-- With at most 2^7 keys, one challenge gets at most 109.3 · 2^119 ε / N of these. -/
theorem few_for_salt (share : ε = U * c * α) : chance (columnExperiment A c watchSalt) lpnInput ≤ 109.3 * α := by
  obtain ⟨q, le, cost, counts⟩ := setting.few_chains
  have large := (setting.share_large share.le).1
  have pos : (0 : ℝ) < c := Nat.cast_pos.2 (NeZero.pos c)
  have keys : ε ≤ 2 ^ 7 * (c * α) := by
    rw [share, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast setting.keys) (mul_nonneg pos.le (le_trans (by positivity) large))
  have few : (q : ℝ) / 2 ^ 119 / c ≤ 2 ^ 24 / 153600 * α := by rw [div_le_iff₀ pos]; linarith
  have salts : ((U * c : ℕ) : ℝ) ^ 2 ≤ (2 ^ 64) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast setting.challenges) 2
  linarith [few_for_one_challenge counts le]

end Setting

/-- **Ask is rare.** In units of the share of ε, the square root of its probability starts below 0.236. It rises to at most 0.256
when the ciphertext is restored, and to at most 0.998 when the key is. The names are the paper's, but a₆₄ and a₀ count the
chains with the challenge's salt on a different scale. -/
theorem ask_is_rare (columns : ColumnsStayRare) (keys : KeysStayRare) (cheap : ExperimentsAreCheap) (hard : Assumptions U)
    (setting : Setting A c T qD ε) : askChance A c ≤ 0.998 ^ 2 * ε := by
  obtain ⟨onKeys, onMessage, onSalt⟩ := setting.withinBudget cheap
  -- The share of one challenge in ε is α, and that of one key is c α.
  have one : (1 : ℝ) ≤ U * c := by exact_mod_cast NeZero.pos (U * c)
  obtain ⟨α, share⟩ : ∃ α : ℝ, ε = U * c * α := ⟨_, (mul_div_cancel₀ ε (zero_lt_one.trans_le one).ne').symm⟩
  have nonneg : 0 ≤ α := le_trans (by positivity) (setting.share_large share.le).1
  have le_one : α ≤ 1 := (le_mul_of_one_le_left nonneg one).trans (share.ge.trans setting.le_one)
  -- Few queries concern any one challenge, even if its matrix is uniform.
  have a₆₄ : chance (columnExperiment A c watchSalt) lpnInput ≤ 109.3 * α := setting.few_for_salt share
  have a₀ : chance (columnExperiment A c watchSalt) (unif _) ≤ 1.021 ^ 2 * (109.3 * α) := by
    rcases le_total (109.3 * α) 1 with small | large
    · exact (setting.by_lpn columns hard onSalt (by linarith [mul_nonneg (zero_le_one.trans one) nonneg]) small).2 (by linarith)
    · exact (Law.ex_le_const _ fun _ => Law.pr_le_one _ _).trans (by linarith)
  -- A uniform matrix hides the message.
  have p₀ : chance (columnExperiment A c watchMessage) (unif _) ≤ 0.236 ^ 2 * α := by
    obtain ⟨q, le, -, counts⟩ := setting.few_chains
    linarith [message_is_hidden counts le]
  -- Restoring the ciphertext.
  have p₆₄ : chance (columnExperiment A c watchMessage) lpnInput ≤ 0.256 ^ 2 * α :=
    (setting.by_lpn columns hard onMessage share.le le_one).1 p₀
  -- Restoring the key.
  have qL : chance (keyExperiment A c) (unif _) ≤ 0.256 ^ 2 * (c * α) :=
    union_over_challenges.trans (by linarith [mul_le_mul_of_nonneg_left p₆₄ (Nat.cast_nonneg c)])
  have q₀ : chance (keyExperiment A c) honestKey ≤ 0.998 ^ 2 * (c * α) :=
    setting.by_decoding keys hard onKeys (share.trans (mul_assoc _ _ _)) qL
  exact union_over_keys.trans (by linarith [mul_le_mul_of_nonneg_left q₀ (Nat.cast_nonneg U)])

/-! ## The theorems -/

omit [NeZero U] [NeZero c] in
/-- **The security theorem** follows from the two reductions, the two properties of the scheme that need no assumption, and
the cost of the simulation. -/
theorem security_of (columns : ColumnsStayRare) (keys : KeysStayRare) (failure : FailuresAreRare)
    (compression : CompressionAddsNoise) (cheap : ExperimentsAreCheap) : Security := by
  rintro U c _ rfl pos hU hN hard decaps isDecaps T qD A within
  have : NeZero U := ⟨(Nat.pos_of_mul_pos_right pos).ne'⟩
  have : NeZero c := ⟨(Nat.pos_of_mul_pos_left pos).ne'⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (T + 125000000 * qD + 2 ^ 36 * (U * c) + 2 ^ 38 * U) / 2 ^ 143 := ⟨_, rfl⟩
  have compare : (125000000 : ℝ) ≤ 2 ^ (26.9 : ℝ) := le_two_rpow 269
  suffices ∃ B₀, ∀ B ≥ B₀, advantage decaps A c (randomOracle B) ≤ ε from
    this.imp fun B₀ h B large => (h B large).trans (by rw [hε, Nat.cast_mul]; gcongr)
  rcases le_total 1 ε with trivial | le_one
  · exact ⟨0, fun _ _ => le_trans
      (abs_sub_le_of_nonneg_of_le (Law.pr_nonneg _ _) (Law.pr_le_one _ _) (Law.pr_nonneg _ _) (Law.pr_le_one _ _)) trivial⟩
  have setting : Setting A c T qD ε := ⟨within, hU, hN, by rw [hε]; ring, le_one⟩
  have nonneg : 0 ≤ ε := by rw [hε]; positivity
  have rare := ask_is_rare columns keys cheap hard setting
  exact (advantage_le_ask failure compression isDecaps setting).imp fun B₀ h B large => (h B large).trans (by linarith)

theorem Security.mainTheorem (security : Security) : MainTheorem := fun hard decaps isDecaps T A within => by
  refine (security 1 (2 ^ 64) _ (Nat.one_mul _).symm (by positivity) (by omega) le_rfl hard decaps isDecaps T _ A within).imp
    fun B₀ h B large => (h B large).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have query : (2 : ℝ) ^ (26.9 : ℝ) ≤ 2 ^ 27 := two_rpow_le 269
  have total : (1.07 * 2 ^ 100 : ℝ) ≤ 2 ^ (100.1 : ℝ) := le_two_rpow 1001
  push_cast
  linarith

end ConstantNoise
