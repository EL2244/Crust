import EvaluationWithoutOT.Attacks.Scores
import EvaluationWithoutOT.Attacks.FailStop

/-!
# A growing record biases every coin (Theorem 7.1(c))

Either party can run Eve during the execution, and the speaker can run her on his next message before he decides whether
to send it. So he can place the bets of Cleve and Impagliazzo.
-/

noncomputable section
namespace EvaluationWithoutOT
open Function

/-- If the protocol comes close to tossing a coin, then one of four fail-stop cheaters biases it. -/
def biasCoin : Goal where
  Met P A := 0 < P.rounds → Close (1 / (4000 * P.rounds)) (P.outputs [] []) (law fun b : Bool => (b, b)) →
    ∃ p s : Bool, 1 / (2000 * √P.rounds) < P.bias p (P.failStop (!p) fun v => A (s.toNat, v))
  congr {P P' A} h met := by
    simpa only [h.rounds, h.outputs_eq (x := []) (y := []) (by simp) (by simp), h.bias_eq] using met

variable {Q R : Type} {μ : Law (Q → R)} {ok ok' all : Set Q} {t q : ℕ} {δ : ℝ} {π : QueryProtocol Q R Bool}

/-! ## Eve makes the backup bits independent -/

/-- What a party would output without the last message, with it, and after its own next message. -/
def Protocol.nearbyOutputs (P : Protocol Bool) (p : Party) (v : View) : Bool × Bool × Bool :=
  (P.output p { v with messages := v.messages.dropLast }, P.output p v,
    P.output p { v with messages := v.messages ++ [P.next p v] })

theorem QueryProtocol.Within.nearbyOutputs (hπ : π.Within ok t) (p : Party) (v : View) :
    Queryable ok (4 * t) fun O => (π.run O).nearbyOutputs p v :=
  ((Queryable.run (hπ.output p _)).pair ((Queryable.run (hπ.output p v)).pair
    ((hπ.next p v).bind fun m => .run (hπ.output p { v with messages := v.messages ++ [m] })))).of_le (by omega)

/-- These are its backup bits within one message of the present time `k`. -/
theorem QueryProtocol.backup_nearby {j k : ℕ} (hk : k ≤ π.rounds) (le : j ≤ k + 1) (le' : k ≤ j + 1) :
    ∃ pick : Bool × Bool × Bool → Bool, ∀ O r,
      (π.run O).backup r j = pick ((π.run O).nearbyOutputs (!speaker j) ((π.run O).view r (!speaker j) k)) := by
  obtain rfl | e | ⟨rfl, e⟩ : k = j + 1 ∨ min j π.rounds = k ∨ j = k + 1 ∧ min j π.rounds = j := by omega
  · refine ⟨(·.1), fun O r => ?_⟩
    simp only [Protocol.nearbyOutputs, Protocol.backup, Protocol.view, Protocol.history_succ, List.dropLast_concat,
      show min j (π.run O).rounds = j from Nat.min_eq_left (Nat.le_of_succ_le hk)]
  · exact ⟨(·.2.1), fun O r => e ▸ rfl⟩
  · refine ⟨(·.2.2), fun O r => ?_⟩
    rw [Protocol.backup, show min (k + 1) (π.run O).rounds = k + 1 from e, speaker_succ, Bool.not_not]
    rfl

/-- Eve's record after `k` messages, as a function of the oracle and the tapes. -/
def QueryProtocol.recordAt {Z : Type} (π : QueryProtocol Q R Bool) (eve : List BitString → (Q → R) → Z) (k : ℕ)
    (ω : (Q → R) × Secret × Secret) : Z :=
  eve ((π.run ω.1).history ω.2 (min k π.rounds)) ω.1

variable (μ π all q δ) in
/-- An eavesdropper with `q` queries, whose record grows and makes the two current backup bits nearly independent. -/
structure Watcher where
  {Z : Type}
  eve : List BitString → (Q → R) → Z
  cheap : ∀ l, Queryable all q (eve l)
  grows : IsHistory (π.recordAt eve)
  indep : ∀ j k, k ≤ π.rounds → j ≤ k → k ≤ j + 1 → NearlyIndepGiven δ ((μ.prod (twoTapes π.length)).map fun ω =>
    (π.recordAt eve k ω, (π.run ω.1).backup ω.2 j, (π.run ω.1).backup ω.2 (j + 1)))

theorem HasGrowingRecord.watcher (h : HasGrowingRecord μ ok (moves t) ok' q) (hπ : π.Within ok t) (ne : ok.Nonempty)
    (sub' : ok' ⊆ all) : Nonempty (Watcher μ all q (1 / (moves t + 1)) π) := by
  obtain ⟨Z, eve, earlier, cheap, recalls, indep⟩ :=
    h.protocol hπ ne (secret [] π.length) (secret [] π.length) hπ.nearbyOutputs
  refine ⟨eve, fun l => (cheap l).mono sub' le_rfl, fun k ω ω' e => ?_, fun j k hk le le' => ?_⟩
  · have back (ω : (Q → R) × Secret × Secret) :=
      recalls ω.1 ω.2 (min (k + 1) π.rounds) (by omega) (min k π.rounds) (by omega)
    exact (back ω).symm.trans ((congrArg _ e).trans (back ω'))
  · obtain ⟨first, e₁⟩ := π.backup_nearby (j := j) hk (by omega) le'
    obtain ⟨second, e₂⟩ := π.backup_nearby (j := j + 1) hk (by omega) (by omega)
    simp only [e₁, e₂, QueryProtocol.recordAt, Nat.min_eq_left hk, speaker_succ]
    cases speaker j
    exacts [((indep k hk).map second first).swap, (indep k hk).map first second]

/-! ## The cheaters run Eve -/

namespace Watcher
variable (W : Watcher μ all q δ π) {bet : (Q → R) × Secret × Secret → Bet}

def backups : Backups ((Q → R) × Secret × Secret) W.Z :=
  ⟨μ.prod (twoTapes π.length), π.recordAt W.eve, fun ω => (π.run ω.1).backup ω.2, π.rounds, δ, W.grows, W.indep⟩

/-- Eve's forecast of the coin before the first message. It depends only on the oracle. -/
def prior (O : Q → R) : ℝ := W.backups.forecast 0 π.rounds (O, default)

theorem forecast_zero (ω : (Q → R) × Secret × Secret) : W.backups.forecast 0 W.backups.R ω = W.prior ω.1 :=
  W.backups.forecast_congr (by simp only [backups, QueryProtocol.recordAt, Nat.zero_min]; rfl) _

variable (bet) in
open Classical in
/-- The cheater quits if the record after his next message calls for a bet on that message, in his direction `s`. -/
def quits (s : Bool) (v : View) (O : Q → R) : Bool :=
  ∃ ω, bet ω = ⟨v.messages.length, s⟩ ∧
    π.recordAt W.eve (v.messages.length + 1) ω = W.eve (v.messages ++ [(π.run O).next (speaker v.messages.length) v]) O

theorem carriesOut (strategy : W.backups.IsStrategy 0 bet) (O : Q → R) :
    (π.run O).CarriesOut (W.quits bet · · O) fun r => bet (O, r) := fun r s i lt => by
  have next : W.eve ((π.run O).history r (i + 1)) O = π.recordAt W.eve (i + 1) (O, r) :=
    congrArg (fun k => W.eve ((π.run O).history r k) O) (Nat.min_eq_left lt).symm
  have length : ((π.run O).view r (speaker i) i).messages.length = i := Protocol.length_history ..
  simp only [quits, decide_eq_true_eq, length]
  exact ⟨fun ⟨ω, e, same⟩ => (strategy.inTime ω _ (by rw [e]; exact same.trans next)).symm.trans e,
    fun e => ⟨_, e, next.symm⟩⟩

theorem queryable_quits (hπ : π.Within ok t) (sub : ok ⊆ all) (s : Bool) (v : View) :
    Queryable all (attackCost t q) (W.quits bet s v) :=
  have record := ((hπ.next (speaker v.messages.length) v).mono sub le_rfl).bind fun m => W.cheap (v.messages ++ [m])
  (record.of_determined fun O O' e => by rw [quits, quits, e]).of_le (le_trans (by omega) (le_attackCost t q))

/-- The payoff is computed from Eve's last record and three backup bits. -/
theorem queryable_payoff (hπ : π.Within ok t) (sub : ok ⊆ all) (strategy : W.backups.IsStrategy 0 bet) (τ : ℝ)
    (r : Secret × Secret) :
    Queryable all (attackCost t q) fun O => (bet (O, r)).payoff τ π.rounds ((π.run O).backup r) (W.prior O) := by
  have backup (j : ℕ) : Queryable all (t * t + t) fun O => (π.run O).backup r j :=
    hπ.output_view sub r _ (Nat.min_le_right j _)
  have record : Queryable all (t * t + q) fun O => π.recordAt W.eve π.rounds (O, r) :=
    (hπ.view sub r bob (Nat.min_le_right π.rounds _)).bind fun v => W.cheap v.messages
  have past (k : ℕ) : FactorsThrough (π.recordAt W.eve k) (π.recordAt W.eve π.rounds) := fun ω ω' e => by
    simpa only [QueryProtocol.recordAt, Nat.min_assoc, Nat.min_self] using
      W.grows.of_le (Nat.min_le_right k π.rounds) e
  have known : Queryable all (t * t + q) fun O => (bet (O, r), W.prior O) :=
    record.of_determined fun O O' e => Prod.ext (strategy.inTime _ _ (past _ e)) <|
      (W.forecast_zero (O, r)).symm.trans ((W.backups.forecast_congr (past 0 e) _).trans (W.forecast_zero (O', r)))
  exact (known.bind fun k => (backup k.1.time).bind fun z => (backup π.rounds).bind fun c =>
    (backup (π.rounds + 1)).map fun c' => 4 * ((if k.1.direction then 1 else -1) * (z.toNat - c.toNat)) +
      τ * (c.toNat - c'.toNat) ^ 2 - τ * (c.toNat - k.2) ^ 2).of_le (le_trans (by omega) (le_attackCost t q))

/-- If Eve's error is small, then some way of betting has a mean payoff of at least `-0.03 τ`. -/
theorem exists_bet (pos : 0 < π.rounds) (nonneg : 0 ≤ δ) (small : δ ≤ 1 / (1000 * (π.rounds + 1))) :
    ∃ bet, W.backups.IsStrategy 0 bet ∧ -(threshold π.rounds * (3 / 100)) ≤ (μ.prod (twoTapes π.length)).ex fun ω =>
      (bet ω).payoff (threshold π.rounds) π.rounds ((π.run ω.1).backup ω.2) (W.prior ω.1) := by
  obtain ⟨bet, strategy, mean⟩ := W.backups.exists_bet (threshold_nonneg π.rounds)
  simp only [W.forecast_zero] at mean
  have loss : 4 * δ + π.rounds * (8 * threshold π.rounds ^ 2 + 8 * δ) ≤ 3 / 100 := by
    linarith [mul_threshold_sq pos, (le_div_iff₀ (by positivity)).1 small]
  exact ⟨bet, strategy, (neg_le_neg (mul_le_mul_of_nonneg_left loss (threshold_nonneg _))).trans mean⟩

end Watcher

/-- **A growing record biases every coin,** on average over the oracle. The score is the payoff of the bet. -/
theorem HasGrowingRecord.attack (h : HasGrowingRecord μ ok (moves t) ok' q) (hπ : π.Within ok t) (ne : ok.Nonempty)
    (sub : ok ⊆ all) (sub' : ok' ⊆ all) : biasCoin.OnAverage μ π all (attackCost t q) := by
  rcases π.rounds.eq_zero_or_pos with silent | pos
  · exact biasCoin.onAverage_of_score (secrets := .pure ()) (c := 0) (fun _ _ => false) (fun _ _ => 0) (by simp)
      (fun _ => .const _) (fun _ => .const _) (by norm_num) fun _ _ pos => absurd silent (Nat.ne_of_gt pos)
  obtain ⟨W⟩ := h.watcher hπ ne sub'
  obtain ⟨bet, strategy, mean⟩ := W.exists_bet pos (by positivity) (record_error_le hπ.rounds)
  refine biasCoin.onAverage_of_score (fun x => W.quits bet (x.1 = 1) x.2)
    (fun r O => (bet (O, r)).payoff (threshold π.rounds) π.rounds ((π.run O).backup r) (W.prior O)) mean
    (fun _ => W.queryable_quits hπ sub _ _) (W.queryable_payoff hπ sub strategy _)
    (fun r O => Bet.abs_payoff_le _ ⟨threshold_nonneg _, by linarith [threshold_le pos]⟩
      (W.backups.forecast_mem_Icc ..) ..) fun O high _ close => ?_
  have error : 10 / (attackCost t q + 1 : ℝ) ≤ 2 * (1 / (4000 * π.rounds)) := (score_error_le hπ.rounds q).trans <| by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨p, s, biased⟩ := (W.carriesOut strategy O).exists_bias pos (W.backups.forecast_mem_Icc ..) close <|
    le_trans (show -(threshold π.rounds / 25) ≤ _ by linarith [one_div_le_threshold pos]) high
  exact ⟨p, s, by cases s <;> exact biased⟩

end EvaluationWithoutOT
