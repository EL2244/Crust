import EvaluationWithoutOT.Coin.Choices
import EvaluationWithoutOT.Dealer

/-!
# A nearly optimal coin without OT (Theorems 1.2 and 1.3, Corollary 9.6)

The oracle is a dealer who leaks (`Dealer/Oracle`). With `L` levels and `g` leaks in each, a phase takes about `L`
rounds and the cheater has `L g` chances of an early leak. So the bias is `O(g L² / R)`. An attacker can afford one
level more than any protocol. One leak in that level lets an insider play the referee, which rules out OT. An
eavesdropper needs twice as many leaks as a key has bits.

The files in `Coin` show that our coin toss is fair, and those in `Dealer` make the records for all other protocols.
-/

namespace EvaluationWithoutOT
open Coin Dealer

/-- **Theorem 1.2.** -/
theorem fair_coin_without_ot : FairCoinWithoutOT := by
  refine ⟨16000, fun R L pos poly grows => ?_⟩
  let P := oneLeak pos poly grows
  obtain ⟨O, tosses, ruleOut⟩ := P.one_oracle
  have insider := insiderRecords P.poly_length (P.oneMoreLevel rfl) fun _ => Nat.one_pos
  exact ⟨O, tosses.mono (oneLeak_bias pos poly grows), ruleOut.noOT insider⟩

/-- **Theorem 1.3.** -/
theorem fair_coin_without_key_agreement : FairCoinWithoutKeyAgreement := by
  refine ⟨128000, fun R L pos poly grows => ?_⟩
  let P := manyLeaks pos poly grows
  obtain ⟨O, tosses, ruleOut⟩ := P.one_oracle
  have eve := finalRecords P.poly_length (P.oneMoreLevel rfl) fun κ => (congrArg (2 * ·) (P.keyBits_dealer κ)).le
  exact ⟨O, tosses.mono (manyLeaks_bias pos poly grows), ruleOut.noOT eve.insider, ruleOut.noKeyAgreement eve⟩

/-- **Corollary 9.6.** One level of leaks is enough if the protocols may not read it. -/
theorem no_black_box_ot_from_optimal_coin : NoBlackBoxOTFromOptimalCoin := by
  refine ⟨16000, fun R pos poly => ?_⟩
  let P := oneLevel pos poly
  have more := oneMoreLevel_of_lowest P.poly_base fun _ => Nat.one_pos
  obtain ⟨O₁, O₂, tosses, noOT⟩ := P.two_oracles (insiderRecords P.poly_length more fun _ => Nat.one_pos)
  obtain ⟨coin, isCoin, fair, -⟩ := tosses.mono (oneLevel_bias pos poly)
  refine ⟨⟨O₁, O₂, ⟨coin, isCoin, fair⟩, noOT⟩, fun m construction => ?_⟩
  -- A black-box construction would turn this coin toss into an OT that `O₂` does not break.
  obtain ⟨ot, efficient, secure⟩ := construction O₁ coin isCoin
  exact noOT m ot efficient (secure O₂ fair)

end EvaluationWithoutOT
