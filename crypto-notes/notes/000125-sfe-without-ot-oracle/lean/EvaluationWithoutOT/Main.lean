import EvaluationWithoutOT.Release
import EvaluationWithoutOT.Coin
import EvaluationWithoutOT.SquareRoot
import EvaluationWithoutOT.Kushilevitz
import EvaluationWithoutOT.Sanity
import EvaluationWithoutOT.Sanity.Cleve
import EvaluationWithoutOT.Sanity.ThreeRounds
import EvaluationWithoutOT.Sanity.Examples

/-!
# All the statements, with their proofs

Both separations have the same plan. Relative to a random oracle of a special kind, our protocol is secure, and yet an
attacker on any protocol can make a *record* given which the two views are nearly independent.

* `Release` is the separation for secure evaluation. `Coin` and `Dealer` are the one for coin tossing.
* `Sessions` has the shape that the two oracles share.
* `Learner` is the eavesdropper behind all the records.
* `Attacks` shows what a record rules out.
* `OneOracle` passes from counting queries on average to polynomial time relative to one oracle.
-/

namespace EvaluationWithoutOT
open Filter

example : EvaluationWithoutKeyAgreement := evaluation_without_key_agreement
example : KushilevitzIsIntermediate := kushilevitz_is_intermediate
example : GradualRelease := gradual_release
example : FairCoinWithoutOT := fair_coin_without_ot
example : FairCoinWithoutKeyAgreement := fair_coin_without_key_agreement
example : NoBlackBoxOTFromOptimalCoin := no_black_box_ot_from_optimal_coin
example : OTRelativeToSomeOracle := ot_relative_to_some_oracle
example : FailStopCheatersCount := fail_stop_cheaters_count
example : ThreeRoundsGiveOT := three_rounds_give_ot
example : CleveBound := cleve_bound

theorem beats_square_root : BeatsSquareRoot := .of_theorems fair_coin_without_ot fair_coin_without_key_agreement

/-- The headline: relative to an oracle, Kushilevitz's table has a secure protocol although there is no OT and not even
key agreement. -/
theorem kushilevitz_without_ot (R : ℕ → ℕ) (three : ∀ κ, 3 ≤ R κ) (grows : Tendsto R atTop atTop) :
    ∃ O, (∃ P, SecurelyEvaluates O R P kushilevitz) ∧ NoOT O ∧ NoKeyAgreement O :=
  let ⟨O, protocols, impossible⟩ := evaluation_without_key_agreement R three grows
  ⟨O, protocols 3 3 kushilevitz kushilevitz_is_intermediate.1, impossible⟩

end EvaluationWithoutOT
