import InBand.CheckedGiveBlockWeight
import InBand.CheckedRealWholeGame
import Ledger.IdealToBound
/-! # The added clauses: what each says, and when it forbids nothing -/
namespace PrivacyGame.PrimeChecked
open PrunedLedger Hide
set_option linter.unusedSectionVars false
variable [Dial]
variable {P : Par} {U : Nat}
/-- a far bound: Last epoch is void -/
theorem Life_far (h : P.last = fun _ => none) (C : Pub (sig U)) (q) : Life P C q := by
  have : ∀ (K : Book (sig U)) i, inTime P K i := fun K i => by cases i <;> simp [inTime, h]
  cases q <;> simp [Life, this]
/-- one key an address: Keys is void -/
theorem Keys_fresh (h : Function.Injective Dial.kx) (C : Pub (sig U)) (q) : Keys C q := by
  cases q <;> try rfl
  rename_i i _
  refine decide_eq_true fun d v m => ?_
  cases e : i d <;> rw [e] at m <;> try cases m
  obtain ⟨_, a, b⟩ := mem_kin.1 m; have := h b; have := (List.getElem?_eq_some_iff.1 a).1; omega
#print axioms Keys_fresh
#print axioms Life_far
end PrivacyGame.PrimeChecked
