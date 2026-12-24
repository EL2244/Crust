import AdaptiveCoinFlipping.Model
import AdaptiveCoinFlipping.Examples.Veto

/-!
# Tests of the definitions

Small examples for the clauses that majority and the veto leave untested: the bar on impossible messages, a family that
does not withstand a corruption, an order of speakers that follows the messages, and the runs of players with private
coins.
-/

noncomputable section

namespace AdaptiveCoinFlipping

open Filter Protocol

/-- The only player always says tails, and the outcome is what it says. -/
def alwaysTails : Protocol 1 Bool := .message 0 (.pure false) .output

/-- The only player repeats its private coin, and the outcome is heads if the two messages differ. -/
def sayTwice : PrivateCoinProtocol 1 Bool Bool :=
  .message 0 id fun a => .message 0 id fun a' => .output (a != a')

/-- Corrupt the only player at the start. Send `true`, and then `false`. -/
def contradict : Adversary 1 Bool := ⟨fun _ => {0}, fun _ _ => subset_rfl, List.isEmpty⟩

theorem contradict_corruptsAtMost : contradict.CorruptsAtMost 1 := fun _ => by simp [contradict]

/-- A message that no honest player sends would win, but `CanForce` does not count it. -/
theorem impossible_messages_are_barred :
    (∃ A : Adversary 1 Bool, A.CorruptsAtMost 1 ∧ (alwaysTails.outcome A).mass true = 1) ∧
      ∀ k p : ℝ, alwaysTails.CanForce k true p → p ≤ 0 := by
  refine ⟨⟨contradict, contradict_corruptsAtMost, by simp [alwaysTails, outcome, contradict, Law.mass_pure]⟩, ?_⟩
  rintro k p ⟨A, ⟨allowed, -⟩, -, wins⟩
  by_cases corrupted : 0 ∈ A.corrupted []
  · have sent : A.send [] = false := by simpa using allowed corrupted
    simpa [alwaysTails, outcome, corrupted, sent, Law.mass_pure] using wins
  · simpa [alwaysTails, outcome, corrupted, Law.mass_pure] using wins

/-- The veto is a nearly fair coin that does not withstand a single corruption. -/
theorem veto_withstands_zero_not_one : (Withstands veto fun _ => 0) ∧ ¬Withstands veto fun _ => 1 := by
  constructor
  · refine withstands_iff.2 ⟨3 / 4, by norm_num, ?_⟩
    filter_upwards [veto_nearly_fair.eventually_const_lt (show (1 / 4 : ℝ) < 1 / 2 by norm_num),
      veto_nearly_fair.eventually_lt_const (show (1 / 2 : ℝ) < 3 / 4 by norm_num)] with n lower upper b forced
    have honest := (no_corruptions n Bool (veto n) b _).1 forced
    have total := mass_not ((veto n).outcome .idle) true
    cases b
    · rw [Bool.not_true] at total
      linarith
    · linarith
  · rw [withstands_iff]
    rintro ⟨p, hp, safe⟩
    obtain ⟨n, safe, hn⟩ := (safe.and (eventually_ge_atTop 1)).exists
    exact safe false ((veto_tails hn).mono le_rfl hp.le)

/-- The first of three votes decides who votes second. -/
theorem order_can_follow_the_votes (μ : Law Bool) (f : List Bool → Bool) :
    (message (0 : Fin 3) μ fun a => message (if a then 1 else 2) μ fun a' => message (if a then 2 else 1) μ fun a'' =>
      output (f [a, a', a''])).InSomeOrder μ f := by
  refine ⟨by simp, rfl, fun a => ⟨?_, rfl, fun _ => ⟨?_, rfl, fun _ => ⟨?_, rfl⟩⟩⟩⟩ <;> cases a <;> decide

/-- Without corruptions the adversary has no influence on players with private coins. -/
theorem private_no_corruptions {n : ℕ} {M R : Type} [Nonempty M] (P : PrivateCoinProtocol n M R) {A : Adversary n M}
    (few : A.CorruptsAtMost 0) (r : Fin n → R) (h : List M) : P.run A r h = P.run .idle r h := by
  have nobody (h) : A.corrupted h = ∅ := by simpa using few h
  induction P generalizing h with
  | output => rfl
  | message i f next ih => simp [PrivateCoinProtocol.run, nobody, ih, Adversary.idle]

/-- Private coins persist: an honest player repeats itself. A corrupted one could win by contradicting itself, which
`MainTheoremPrivateCoins` rules out, because no honest run has that transcript. -/
theorem private_coins_persist :
    (∀ r, sayTwice.run .idle r = ([r 0, r 0], false)) ∧
      ∃ A : Adversary 1 Bool, A.CorruptsAtMost 1 ∧ ∀ r, sayTwice.run A r = ([true, false], true) :=
  ⟨fun r => by simp [sayTwice, PrivateCoinProtocol.run, Adversary.idle],
    contradict, contradict_corruptsAtMost, fun r => by simp [sayTwice, PrivateCoinProtocol.run, contradict]⟩

end AdaptiveCoinFlipping
