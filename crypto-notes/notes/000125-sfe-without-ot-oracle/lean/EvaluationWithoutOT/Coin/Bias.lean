import EvaluationWithoutOT.Coin.Parameters
import EvaluationWithoutOT.OneOracle

/-!
# The bias relative to one oracle

Proposition 8.2 bounds the bias on average over the oracle. Here it is put in the form of a game, and carried over to
one fixed oracle.
-/

noncomputable section
namespace EvaluationWithoutOT.Coin.Parameters
open Classical Dealer Filter Shared Complexity
open Cryptography (QueryAlg)

variable (P : Parameters)

/-! ## The cheater's game -/

/-- The cheater tries to make the party `i.1` output `i.2`. -/
def game (i : Party × Bool) : Game (Query Request) (Answer (Option Reply)) (List BitString) (Option BitString) where
  win κ o C := (randomString (2 * width (P.dealer κ) κ + 1)).pr fun r =>
    (protocol (P.dealer κ) κ o).outputAgainst i.1 C r = i.2
  par κ := 1 / 2 + unfairness (P.dealer κ)

theorem game_shortInputs (i : Party × Bool) : (P.game i).ShortInputs := by
  obtain ⟨n, poly, -, above⟩ := (P.poly_length.add P.poly_width).exists_monotone
  refine ⟨fun κ => n κ * (4 * n κ + 2) + 1, by fun_prop, fun κ o C C' same =>
    (randomString (2 * width (P.dealer κ) κ + 1)).pr_congr fun r => ?_⟩
  have := above κ
  beta_reduce
  rw [outputAgainst_eq, outputAgainst_eq, play_congr (C := C) (C' := C') fun t early short => ⟨rfl, same t ?_⟩]
  exact codeLength_messages (le_trans (b := (P.dealer κ).length) (Nat.le_of_lt_succ early) (by omega))
    fun m hm => le_trans (b := 2 * width (P.dealer κ) κ + 1) (short m hm) (by omega)

/-- Against a cheater who makes `t` queries for each message, the game is an experiment of size `s`. -/
theorem game_experiment (i : Party × Bool) {κ t s : ℕ} (le : κ ≤ t) (large : ((P.dealer κ).length + 1) * (t + 5) ≤ s)
    {C : List BitString → QueryAlg (Query Request) (Answer (Option Reply)) (Option BitString)}
    (few : ∀ l, (C l).AsksWithin (cheap (services P.dealer) t) t) :
    IsExperiment (cheap (services P.dealer) s) s ((P.game i).payoff κ C) := by
  have price : t + 5 ≤ s := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans large
  have count : ((P.dealer κ).length + 1) * (t + 3) + ((P.dealer κ).W + 1) * 2 ≤ s := by
    linarith [(P.dealer κ).W_le_length]
  have honest := P.honest_cheap (κ := κ) (t := s) (by omega)
  have output (r : BitString) : Queryable (cheap (services P.dealer) s) s fun o =>
      (protocol (P.dealer κ) κ o).outputAgainst i.1 (fun l => (C l).run o) r := by
    have messages := queryable_play (len := 2 * width (P.dealer κ) κ + 1) (p := i.1) (q := t + 3)
      (H := fun o l => (protocol (P.dealer κ) κ o).say i.1 ⟨[], r, l⟩) (C := fun o l => (C l).run o)
      (fun l => (queryable_say _ _).mono honest (by omega))
      (fun l => (Queryable.run (few l)).mono (fun _ h => Nat.le_trans h (by omega)) (by omega))
      ((P.dealer κ).length + 1)
    simp only [outputAgainst_eq]
    exact (messages.bind fun l => (queryable_output (d := P.dealer κ) i.1 ⟨[], r, l⟩).mono honest le_rfl).of_le count
  refine ⟨(randomString (2 * width (P.dealer κ) κ + 1)).map fun r o =>
    if (protocol (P.dealer κ) κ o).outputAgainst i.1 (fun l => (C l).run o) r = i.2 then 1 else 0,
    fun _ mem => ?_, fun o => Law.pr_eq ..⟩
  obtain ⟨r, -, rfl⟩ := Law.mem_support_map.1 mem
  exact ⟨(output r).map fun b => if b = i.2 then (1 : ℝ) else 0, fun o => by dsimp only; split_ifs <;> norm_num⟩

/-- **Proposition 8.2,** as a game. -/
theorem game_hard (i : Party × Bool) : (P.game i).HardUnderSources (services P.dealer) fun κ => κ ^ P.exponent κ := by
  obtain ⟨n, poly, mono, above⟩ := (P.poly_length.add (.const 2)).exists_monotone
  refine ⟨P.game_shortInputs i, fun t => 2 * (n t * (n t * t) + 1) + n t * (t + 5), by fun_prop,
    (eventually_gt_atTop 0).mono fun κ pos => ⟨Nat.pow_pos pos, fun t le C few => ?_⟩⟩
  have long : (P.dealer κ).length + 2 ≤ n t := (above κ).trans (mono le)
  refine ⟨P.game_experiment i le ((Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_left ..)) few,
    fun μ known source _ => (fair source (P.keys_eq κ) few i.1 i.2).trans (add_le_add le_rfl ?_)⟩
  have count : ((P.dealer κ).W + 2) * (((P.dealer κ).length + 1) * t) ≤ n t * (n t * t) :=
    Nat.mul_le_mul (by have := (P.dealer κ).W_le_length; omega) (Nat.mul_le_mul_right _ (by omega))
  have absorb {x y z k : ℕ} (h : x ≤ y) (h' : 2 * (y + 1) ≤ z) : 2 * (x + k) ≤ z * (k + 1) := by nlinarith
  exact div_le_div₀ (by positivity) (by exact_mod_cast absorb count (by beta_reduce; omega))
    (pow_pos (Nat.cast_pos.2 (Nat.pow_pos pos)) 2) (by exact_mod_cast P.many_keys κ)

/-! ## The bias in terms of the number of rounds -/

/-- `R` times the bias of Proposition 8.2, or a little more. -/
def factor (κ : ℕ) : ℕ := (2 + 1024 * (P.levels κ * P.groups κ)) * (3 * (P.levels κ + 4))

theorem unfairness_le (κ : ℕ) : unfairness (P.dealer κ) ≤ P.factor κ / P.R κ := by
  have phases : P.R κ ≤ 3 * (P.levels κ + 4) * (P.dealer κ).W := by
    have rounded := Nat.lt_mul_div_succ (P.R κ - 2) (by omega : 0 < P.levels κ + 4)
    have one : 1 ≤ (P.dealer κ).W := le_max_left ..
    have fit : (P.R κ - 2) / (P.levels κ + 4) ≤ (P.dealer κ).W := le_max_right ..
    nlinarith [show P.R κ ≤ P.R κ - 2 + 2 by omega]
  have scaled : (2 + 1024 * ((P.dealer κ).levels * (P.dealer κ).groups)) * P.R κ ≤ P.factor κ * (P.dealer κ).W :=
    (Nat.mul_le_mul_left _ phases).trans_eq (Nat.mul_assoc ..).symm
  rw [unfairness, div_le_div_iff₀ (Nat.cast_pos.2 (P.dealer κ).W_pos) (Nat.cast_pos.2 (P.R_pos κ))]
  exact_mod_cast scaled

/-- A cheater who wins none of the four games achieves little bias. -/
theorem bias_le {κ : ℕ} {o : Query Request → Answer (Option Reply)} {C : Law Strategy} {ε : ℝ} (nonneg : 0 ≤ ε)
    (h : ∀ i, C.ex ((P.game i).win κ o) ≤ (P.game i).par κ + ε) (p : Party) :
    (P.coin κ o).bias p C ≤ P.factor κ / P.R κ + ε := by
  unfold coin
  split_ifs with fits
  · have sum : C.ex ((P.game (p, false)).win κ o) = 1 - C.ex ((P.game (p, true)).win κ o) := by
      rw [← C.ex_one, ← Law.ex_sub]
      exact Law.ex_congr _ fun _ => (Law.pr_congr _ fun _ => by simp).trans (Law.pr_not ..)
    have heads : _ ≤ 1 / 2 + unfairness (P.dealer κ) + ε := h (p, true)
    have tails : _ ≤ 1 / 2 + unfairness (P.dealer κ) + ε := h (p, false)
    have small := P.unfairness_le κ
    change |C.ex ((P.game (p, true)).win κ o) - 1 / 2| ≤ _
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  -- With too few rounds for one phase, the bound is at least 1/2.
  have half : (1 / 2 : ℝ) ≤ P.factor κ / P.R κ := by
    rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.2 (P.R_pos κ))]
    have : 3 * (P.levels κ + 4) ≤ P.factor κ := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast (by omega : 1 * P.R κ ≤ P.factor κ * 2)
  have low := C.ex_nonneg _ fun C => (randomString announce.length).pr_nonneg (announce.outputAgainst p C · = true)
  have high := C.ex_le_const fun C => (randomString announce.length).pr_le_one (announce.outputAgainst p C · = true)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- With `L` levels and `g` leaks in each, the bias is `O(g L² / R)`. -/
def biasBound (κ : ℕ) : ℝ := 16000 * (P.groups κ * (P.levels κ : ℝ) ^ 2) / P.R κ

/-- This bound leaves room for another `1 / R`. -/
theorem factor_le : ∀ᶠ κ in atTop, (P.factor κ : ℝ) / P.R κ + 1 / P.R κ ≤ P.biasBound κ := by
  filter_upwards [P.leaks] with κ ⟨levels, groups⟩
  have both := Nat.mul_pos levels groups
  have bound : P.factor κ + 1 ≤ 16000 * (P.groups κ * P.levels κ ^ 2) := by
    rw [factor, show P.groups κ * P.levels κ ^ 2 = P.levels κ * P.groups κ * P.levels κ by ring]
    generalize P.levels κ * P.groups κ = x at both
    nlinarith [Nat.mul_le_mul_left x levels, Nat.mul_le_mul_right (P.levels κ) both]
  rw [← add_div, biasBound]
  gcongr
  exact_mod_cast bound

/-! ## Fixing the oracle -/

/-- Relative to `O₁` there is a coin toss whose bias, for cheaters who have `O`, is at most `β`. -/
def Tosses (O₁ O : Oracle) (β : ℕ → ℝ) : Prop :=
  ∃ coin, IsExactCoinToss O₁ P.R coin ∧ BiasAtMost O coin β ∧
    WithSecurity O (fun κ => κ ^ P.exponent κ) fun κ C ε => ∀ p, (coin κ).bias p C ≤ β κ + ε

variable {P} in
theorem Tosses.mono {O₁ O : Oracle} {β β' : ℕ → ℝ} (h : P.Tosses O₁ O β) (le : ∀ᶠ κ in atTop, β κ ≤ β' κ) :
    P.Tosses O₁ O β' :=
  let ⟨coin, isCoin, bias, secure⟩ := h
  ⟨coin, isCoin, fun p C efficient => ((bias p C efficient).and le).mono fun _ h => h.1.trans h.2,
    secure.mono (le.mono fun _ le _ _ _ h p => (h p).trans (add_le_add le le_rfl))⟩

theorem outputs_coin {ω : Tables Addr} (typical : Typical (services P.dealer) ω) (κ : ℕ) :
    (P.coin κ (oracle (services P.dealer) ω)).outputs [] [] = law fun b : Bool => (b, b) := by
  unfold coin
  split_ifs
  exacts [outputs_protocol typical (P.keys_eq κ), outputs_announce]

theorem tosses_of_realizes {ω : Tables Addr} {O₁ O : Oracle}
    {π : ℕ → QueryProtocol (Query Request) (Answer (Option Reply)) Bool} (run : ∀ κ o, (π κ).run o = P.coin κ o)
    (typical : Typical (services P.dealer) ω)
    (real : Realizes (oracle (services P.dealer) ω) O₁ O (fun _ : Unit => π) (fun κ => κ ^ P.exponent κ) P.game) :
    P.Tosses O₁ O P.biasBound := by
  have isCoin : IsExactCoinToss O₁ P.R fun κ => P.coin κ (oracle (services P.dealer) ω) :=
    { efficient := by simpa only [run] using real.efficient ()
      rounds := fun κ => P.rounds_coin κ _
      tosses := by
        simp only [TossesCoin, P.outputs_coin typical, statDist_self]
        exact Asymptotics.superpolynomialDecay_zero _ _
      exact := P.outputs_coin typical }
  have secure := (WithSecurity.all real.secure fun _ _ _ _ _ le h => h.trans (add_le_add le_rfl le)).mono
    (.of_forall fun κ C ε nonneg h => P.bias_le nonneg h)
  refine ⟨_, isCoin, fun p C efficient => ?_, secure.mono (P.factor_le.mono fun κ le C ε _ h p => ?_)⟩
  · -- For an efficient cheater the excess is negligible, and so less than `1 / R`.
    obtain ⟨c, small⟩ := polyBounded_iff_eventually.1 P.poly_R
    filter_upwards [secure.efficient (superpolynomial_pow P.grows)
      (fun _ _ _ _ le h p => (h p).trans (add_le_add le_rfl le)) efficient c, P.factor_le, small] with κ h le small
    have excess : 1 / (κ : ℝ) ^ c ≤ 1 / P.R κ :=
      one_div_le_one_div_of_le (Nat.cast_pos.2 (P.R_pos κ)) (mod_cast small)
    linarith [h p]
  · linarith [h p, show (0 : ℝ) ≤ 1 / P.R κ by positivity]

theorem one_oracle : ∃ O, P.Tosses O O P.biasBound ∧ RecordsRuleOut (services P.dealer) O := by
  obtain ⟨π, runs, run⟩ := P.exists_runs fun _ => Set.subset_univ _
  obtain ⟨ω, O, typical, real, ruleOut⟩ := exists_oracle P.polySize (fun _ : Unit => runs) P.game_hard
  exact ⟨O, P.tosses_of_realizes run typical real, ruleOut⟩

/-- The coin toss never looks at a leak, so it can do with an oracle that has only the lowest level. -/
theorem two_oracles (records : Records (services P.dealer) (requests fun _ => {r | r.level = 0}) HasInsiderRecord) :
    ∃ O₁ O₂, P.Tosses O₁ (join O₁ O₂) P.biasBound ∧ ∀ m ot, Protocol.IsEfficient m O₁ ot → ¬IsOT m (join O₁ O₂) ot := by
  obtain ⟨π, runs, run⟩ := P.exists_runs (allowed := requests fun _ => {r | r.level = 0}) fun _ _ => And.right
  obtain ⟨ω, O₁, O₂, typical, real, noOT⟩ :=
    exists_two_oracles P.polySize (fun _ : Unit => runs) P.game_hard (fun _ _ _ _ => nofun) records
  exact ⟨O₁, O₂, P.tosses_of_realizes run typical real, noOT⟩

end EvaluationWithoutOT.Coin.Parameters
