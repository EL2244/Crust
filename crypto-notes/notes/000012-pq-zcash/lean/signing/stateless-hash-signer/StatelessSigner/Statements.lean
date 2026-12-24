import StatelessSigner.FreeEvaluations
import StatelessSigner.VerifierCount
import HashSignerSecurity.HiddenSetPerQuery
import StatelessSigner.QuantumModelChecks
import StatelessSigner.SchemeInterface
import StatelessSigner.WindowDensity
import StatelessSigner.WholeInputParameters
import StatelessSigner.CounterSkip
import StatelessSigner.DecayBits
import StatelessSigner.TheftJoin
import StatelessSigner.RoutingGadget
import StatelessSigner.RankedLayerHop
import StatelessSigner.SetupValueScheme
import StatelessSigner.JointCollisions
import StatelessSigner.RangeReads
import StatelessSigner.FreshDraws
import StatelessSigner.Locality
import StatelessSigner.EtaBound
import StatelessSigner.SharedRealSteps
import StatelessSigner.PreimageCounting
import StatelessSigner.CompressingParse
import StatelessSigner.WidthCounterSkip
import StatelessSigner.DeviceGameScheme
import StatelessSigner.BoundNumerics
import StatelessSigner.CorruptionLayerHop
import StatelessSigner.StepSetHypotheses
import StatelessSigner.QuantumStrategies
import LedgerRules.SigBytesComplete
import LedgerRules.QuorumRowsSound
/-! The main statements about the scheme. -/
open Finset BigOperators Classical
namespace HashSigs.MainStatements
open Par
section
variable {Γ Val Out Y P R M : Type} (π : Par Γ Val Out Y) [Inhabited Γ] [Inhabited Val]
  (H : P → Addr Γ → List Val → Out) (H8 : P → R → Out → M → Out)
alias digits_incomparable := Par.digits_incomparable
/-- Signatures verify. -/
theorem correct (p S r m σ) (h : π.sign H H8 p S r m = some σ) : π.Vf H H8 (π.vkOf H p S) m σ :=
  sign_ok H H8 p S r m σ h
/-- A signature holds public values and the selected secrets only. -/
alias sign_public := Par.signT_congr
/-- Encoding on words is injective, for the chosen parameter set. -/
theorem encodings_injective : (∀ T T' x x', ConcreteParams.par.ok T → ConcreteParams.par.ok T' → ConcreteParams.enc T x = ConcreteParams.enc T' x' →
      T = T' ∧ x = x') ∧ (∀ T x y, ConcreteParams.par.ok T → ConcreteParams.enc T x ≠ 0 :: 8 :: y) ∧
    (∀ s s', ConcreteParams.par.okS s → ConcreteParams.par.okS s' → ConcreteParams.encS s = ConcreteParams.encS s' → s = s') ∧
    ∀ s, (ConcreteParams.encS s).2.1 % 16 = 9 ∨ (ConcreteParams.encS s).2.1 % 16 = 10 :=
  ⟨fun _ _ _ _ => ConcreteParams.enc_inj, fun _ _ _ => ConcreteParams.enc_not8, fun _ _ => ConcreteParams.encS_inj, ConcreteParams.encS_type⟩
alias enc_injective_words := ConcreteParams.enc_words
alias count_evals := ConcreteParams.evals
alias count_bytes := ConcreteParams.bytes
/-- An accepted signature falls under Top, Inner, Edge or Cover, for any set Op of opened leaves. -/
theorem forgery_case_split (p S m σ) (Op : Set Sec) (hv : π.Vf H H8 (π.vkOf H p S) m σ) :
    let V := π.graph.tab (H p) S
    let E := π.VfT H H8 (π.vkOf H p S) m σ
    (σ.1 ≠ p ∧ ∃ x, E.getLast? = some (π.top, x) ∧ H σ.1 π.top x = π.vkOf H p S) ∨
    σ.1 = p ∧ (π.abs.Inner V S (π.evOf (H p) E) ∨ (∃ T z, π.abs.EdgeAt V Op (π.evOf (H p) E) T z) ∨
      π.sel (H8 p σ.2.1 (π.vkOf H p S) m) ⊆ Op) := Par.forgery_case_split H H8 p S m σ Op hv
/-- Public values decide these cases. -/
alias forgery_cases_public := Abs.public_only
end

section
variable {Γ Val Out U Seed K P O M R C : Type} {π : Par Γ Val Out Val} [Inhabited Γ] [Inhabited Val]
  [Finite Γ] [Fintype U] [Fintype Seed] [Fintype K] [Fintype P] [Fintype O] [Fintype M] [Fintype R]
  [Fintype Val] [Fintype C] [Inhabited R] [Nonempty Seed] [Nonempty K]
/-- At most Q pairs a key. -/
def Capped (A : Forger π U Seed K P O M R C) (Q : ℕ) : Prop := ∀ c f u,
  Set.ncard {x : O × M | asked (run (A.adv c) (fun _ => f) A.n) (.sign u x.1 x.2)} ≤ Q
theorem capped (W : π.Wide) (F : Fns π Seed K P O M R) (A : Forger π U Seed K P O M R C) (z : Γ) {Q}
    (h : Capped A Q) : (setup W F A z).Budget Q := by
  intro c f u
  have := h c (fun q => down (f q)) u
  rw [run_map down (A.adv c) (fun _ => f) _ A.n fun _ _ => rfl] at this
  simp only [asked_map] at this; exact this
/-- The forgery bound: the sum over keys of the advantages of the named reductions, which keep the rules. -/
theorem forgery_bound_case (W : π.Wide) (F : Fns π Seed K P O M R) (A : Forger π U Seed K P O M R C) (z : Γ)
    {Q} (h : Capped A Q) : let Y := π.skip W z
    pr (F.Wins A) ≤ MarkingChances.cr (setup W F A z).Htop (setup W F A z).redCr + ∑ u, (setup W F A z).terms u Y ∧
      (setup W F A z).Rules Y Q := by
  intro Y
  have := (setup W F A z).forgery_sum_keys Y W.w_pos (capped W F A z h)
  exact ⟨(pr_le' fun c => (wins_iff W F A z c).1).trans this.1, this.2⟩
end
alias widths_parse := Par.sign_parses
alias widths_secrets := Par.fns_msE
alias widths_flat := Steps.flat
/-- forgery_bound_case for any distribution of strategies, and for a quantum forger. -/
alias forgery_bound_dist := MarkingChances.Setup.forgery_bound_dist
alias forgery_bound_quantum_form := Par.forgery_bound_quantum_form
alias mixture := QuantumForgery.mix
alias swap_involution := MarkingChances.Setup.tau_tau
/-- Draws indexed by tweak or label equal fresh draws, query by query. -/
alias pre_fresh := MarkingChances.pre_fresh
alias ud_fresh := MarkingChances.ud_fresh
alias itsr_fresh := MarkingChances.itsr_fresh
alias forgery_bound_shape := MarkingChances.Setup.forgery_sum_keys_max
section
variable {Γ Val Out Y U Seed K P O M R C Raw N : Type} {π : Par Γ Val Out Y} [Inhabited Γ] [Inhabited Val]
  [Finite Γ] [Fintype U] [Fintype Seed] [Fintype K] [Fintype P] [Fintype O] [Fintype M] [Fintype R]
  [Fintype Val] [Fintype C] [Inhabited R] [Nonempty Seed] [Nonempty K] [Fintype Raw] [Nonempty Raw]
  (W : π.WideC) (F : FnsC π Seed K P O M R) (A : ForgerC π U Seed K P O M R C) (z : Γ)
/-- The bound for compressing chains; wd p cuts a uniform word to the width of position p, and η is the chance of HitT. -/
theorem win_bound (wd : ℕ → Raw → Val) (B9r : K → π.SecF → Raw)
    (hf : ∀ j x y, pr (fun r => wd j r = wd j x) = pr fun r => wd j r = wd j y)
    (hB : ∀ k, F.B9 k = fun s => (setupC W F A z).msE wd s (B9r k s)) : let Z := setupC W F A z
    pr (F.Wins A) ≤ MarkingChances.cr Z.Htop Z.redCr + 3 * pr Z.HitT + ∑ u, Z.termsE wd (skipC W z) B9r u :=
  (pr_le' fun c => (wins_iffC W F A z c).1).trans ((setupC W F A z).win_main wd _ B9r W.w_pos hf hB)
/-- The chance of HitT is at most a sum over keys of one PRF term and one TCR term. -/
theorem hit_chance (cut : Val → N) : let Z := setupC W F A z
    pr Z.HitT ≤ ∑ u, (MarkingChances.prf F.B11 (Z.H1 u) +
      MarkingChances.tcrW Z.ThS cut (fun τ x => Z.fits τ x ∧ F.wfm τ.1 x.1) (Z.redHit u)) :=
  (setupC W F A z).hit_chance cut (wfC W F A z)
end
alias any_values_shape := MarkingChances.Setup.shapeE
alias any_values_rules := MarkingChances.Setup.rulesE
alias hit_chance_std := Par.hit_chance_std
alias hit_chance_std_iface := MarkingChances.WithParam.hit_le
alias tcr_joint := MarkingChances.tcr_joint
alias derived_seeds_games := Seed.Game.derived_seeds_std
/-- Rules and counts of first stages. -/
alias hit_rules := MarkingChances.Setup.redHit_valid
alias itsr_rules := MarkingChances.Setup.redItsr_valid
alias count_chain := MarkingChances.Setup.askC_count
alias count_steps := MarkingChances.Setup.askE_count
alias udW_fresh := MarkingChances.udW_fresh
alias decay := ConcreteParams.decay
alias decay_bits := ConcreteParams.decay_bits
alias ledger_secrets := WordVerifier.B9_enc
alias phi_small := Cover.phi_digit
alias seed_types := ConcreteParams.enc11
alias no_counter := ConcreteParams.no_counter
alias num_unrouted := NumericFigures.calls_unrouted
alias ledger_enc_injective := WordVerifier.enc_inj
alias ledger_windowed := ChainSigSet.signOf_ok
/-- The join of the bound over several seats, run by run, on the theorems of the ledger. -/
alias ledger_theft := LedgerRules.Safe.theftQuad
alias theft_join_runs := WordVerifier.join
alias theft_join_forger := WordVerifier.tryRows_wins
alias std_win := MarkingChances.WithParam.win_bound
alias num_forge_one := NumericFigures.forge_one
alias num_forge_many := NumericFigures.forge_many
alias num_forge_two_hops := NumericFigures.forge_two_hops
alias num_forge_three_hops := NumericFigures.forge_three_hops
alias num_forge_guess_one := NumericFigures.forge_guess_one
alias num_forge_guess_many := NumericFigures.forge_guess_many
alias num_qforge_one := NumericFigures.qforge_one
alias num_qforge_many := NumericFigures.qforge_many
alias num_randfn_short := NumericFigures.randfn_short
alias num_randfn_short_q := NumericFigures.randfn_short_q
alias num_win_128 := NumericFigures.win_128
alias num_win_wide := NumericFigures.win_wide
alias num_win_plain := NumericFigures.win_plain
alias num_forge_wide := NumericFigures.forge_wide
alias num_calls := NumericFigures.calls
alias num_addr_digit := NumericFigures.addr_digit
alias num_tries := NumericFigures.tries
/-- Derived seeds on corrupted devices: no new account is opened on a corrupted device. -/
alias derived_seeds_rf := Par.derived_seeds_opened
/-- Runs, events and outputs read the table only where signing passes compute it. -/
alias local_events := Par.local_events
alias local_secrets := Par.agree_mat
alias game_in_range := ConcreteParams.game_literal

/-! The ledger's signer on words is an instance, for every compression function. -/
alias ledger_key := WordVerifier.keyOf_eq
alias ledger_sign := WordVerifier.signOf_eq
alias ledger_verify := WordVerifier.verify_up
alias ledger_verify_any := WordVerifier.verify_dn
alias ledger_set := WordVerifier.set_std
alias ledger_same_set := WordVerifier.same_set
alias ledger_fit := WordVerifier.fit
alias ledger_digits := WordVerifier.digits
/-- A forger of the ledger's verifier, key and signing functions wins no more often than its copy in the generic game,
so forgery_bound_case bounds it. -/
theorem ledger_game (c id path) {U C : Type} [Fintype U] [Fintype C] (A : WordVerifier.Forger U C) :
    pr (WordVerifier.Wins c id path A) ≤ pr ((WordVerifier.fns c id path).Wins A.gen) := pr_le' (WordVerifier.wins_gen c id path A)
theorem forgery_bound_ledger (c id path) {U C : Type} [Fintype U] [Fintype C] (A : WordVerifier.Forger U C) {Q}
    (h : Capped A.gen Q) : let Z := setup WordVerifier.wide (WordVerifier.fns c id path) A.gen 0
    pr (WordVerifier.Wins c id path A) ≤ MarkingChances.cr Z.Htop Z.redCr + ∑ u, Z.terms u (WordVerifier.par.skip WordVerifier.wide 0) ∧
      Z.Rules (WordVerifier.par.skip WordVerifier.wide 0) Q :=
  ⟨(ledger_game c id path A).trans (forgery_bound_case WordVerifier.wide _ A.gen 0 h).1, (forgery_bound_case WordVerifier.wide _ A.gen 0 h).2⟩
alias density := ConcreteParams.density
/-- The chosen parameter set meets the hypotheses of forgery_bound_case and random_fn_bound. -/
noncomputable def built_wide : ConcreteParams.par.Wide where
  lift x := Fin.append x x
  tr_lift x := funext fun i => Fin.append_left x x i
  dig_tr := rfl
  w_pos := by decide
  k_pos := by decide
alias built_fit := ConcreteParams.fit

alias qu_bound := QuantumForgery.hiddenSet_free
alias cover_bound := Cover.cover_lemma
alias X_digit := Cover.X_digit
alias X_digit_lower := Cover.X_digit_lower
alias X2_digit := Cover.X2_digit
alias X_more := Cover.X_more
/-- random_fn_bound, q quantum queries and c classical evaluations. -/
alias random_fn_bound := Par.rand_fn_bound_whole
alias random_fn_bound_built := ConcreteParams.rand_fn_bound_built
alias random_fn_bound_bits := ConcreteParams.rand_fn_bound_bits
/-- The same with H and Λ split by type, against an adversary that is given all public values. -/
alias random_fn_bound_typed := Par.rand_fn_bound_quantum
alias free_evaluations := Par.free_eval
alias bits_classical := Cover.bits_classical
alias bits_quantum := Cover.bits_quantum
alias model_query := QuantumForgery.orc_std
alias model_total := QuantumForgery.prob_total
/-- Soundness and completeness of the ledger's verifier. -/
alias rows_verifier_sound := ChainSigSet.met_verify
alias rows_verifier_full := ChainSigSet.verify_met
/-- The gadget, one layer, soundness. -/
alias gadget_sound := WordVerifier.gadget_vf
alias gadget_satisfied := WordVerifier.gadget_sat
/-- Derived seeds with N a bound on devices and on all accounts. -/
alias derived_seeds_rf_total := Par.derived_seeds_rf_total
alias quorum_is_sound := LedgerRules.Safe.quorum_sound
alias quorum_is_complete := LedgerRules.Safe.quorum_full
end HashSigs.MainStatements
