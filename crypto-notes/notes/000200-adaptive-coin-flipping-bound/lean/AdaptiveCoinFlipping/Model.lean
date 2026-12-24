import AdaptiveCoinFlipping.Statements
import AdaptiveCoinFlipping.Forcing

/-!
# Checks on the model

The adversary has the powers it should have and no others, and a round is what it should be.
-/

namespace AdaptiveCoinFlipping

open Protocol

theorem no_corruptions : NoCorruptions := by
  intro n M _ P b p
  constructor
  · rintro ⟨A, -, few, wins⟩
    have nobody (h) : A.corrupted h = ∅ := by simpa using few h
    have same (P : Protocol n M) (h) : P.outcome A h = P.outcome .idle h := by
      induction P generalizing h with
      | output => rfl
      | message i μ next ih => simp [outcome, nobody, ih, Adversary.idle]
    rwa [← same]
  · have allowed (P : Protocol n M) (h) : P.Allows .idle h := by
      induction P generalizing h with
      | output => trivial
      | message i μ next ih => exact ⟨by simp [Adversary.idle], fun a _ => ih a _⟩
    exact fun wins => ⟨.idle, allowed P [], fun _ => by simp [Adversary.idle], wins⟩

theorem elections_fail : ElectionsFail := by
  intro n M toss side election leader a ha
  have : Nonempty M := ⟨a⟩
  refine CanForceFrom.canForce (C := ∅) ?_
  induction election generalizing leader with
  | output =>
    have possible : (Law.pure a).support ⊆ toss.support := by simpa using ha
    exact (canForceFrom_message (C := {leader []}) (by simp) possible fun c =>
      canForceFrom_output (by simp) (side c)).mono (Finset.empty_subset _) (by simp [Law.mass_pure])
  | message i μ next ih =>
    exact (canForceFrom_message (by simp) (subset_refl μ.support) fun a => ih a _).mono
      subset_rfl (by simp)

theorem outcome_idle_inTurn {n m : ℕ} {M : Type} [Nonempty M] (μ : Fin n → Law M) (speaker : Fin m → Fin n)
    (next : List M → Protocol n M) :
    (inTurn μ (List.ofFn speaker) next).outcome .idle =
      (Law.pi fun j => μ (speaker j)).bind fun a => (next (List.ofFn a)).outcome .idle := by
  induction m generalizing next with
  | zero => simp [inTurn]
  | succ m ih =>
    rw [List.ofFn_succ, inTurn, outcome_idle_message, Law.pi_finCons]
    simp [ih, List.ofFn_succ]

theorem honest_round : HonestRound := fun _ _ _ μ next => outcome_idle_inTurn μ id next

theorem coins_do_not_help : CoinsDoNotHelp := by
  intro n M P 𝒜 k b admissible
  obtain ⟨A, hA, best⟩ := 𝒜.exists_mem_ex_le fun A => (P.outcome A).mass b
  exact ⟨A, (admissible A hA).1, (admissible A hA).2, best⟩

end AdaptiveCoinFlipping
