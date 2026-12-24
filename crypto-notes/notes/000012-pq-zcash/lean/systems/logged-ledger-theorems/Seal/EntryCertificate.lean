import Seal.EntryChecksZero
import Seal.EntryChecksOne
import Seal.EntryChecksTwo
import Seal.EntryChecksThree
import Seal.EntryChecksFour
import Seal.EntryChecksFive
import Seal.EntryChecksSix
/-! All entries hold; the list rises; controls. -/
set_option maxRecDepth 100000
namespace Seal
theorem ents_hold : ∀ x ∈ ents, x.Holds := fun x hx => Ent.sound (List.all_eq_true.1 (by
  simp only [ents, List.all_flatten, List.all_cons, List.all_nil, Bool.and_self, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20]) x hx)
theorem ents_rise : ents.length = 105 ∧ (ents.map (·.J)).Pairwise (· < ·) ∧ (ents.map (·.J)).getLast? = some (2 ^ 21) := by
  decide +kernel
/-- Controls: one more column of A fails, at an inner level and at a last level. -/
theorem ents_control : (e20.all fun x => x.ins.all fun v => decide (¬ BlockRowFolds.BlockRowProofs.chk ({ v.1 with A := v.1.A + 1 }.inner v.2) v.2.u)) ∧
    (e0.all fun x => !BlockRowFolds.BlockRowProofs.tcheck ({ x.top with A := x.top.A + 1 }.last x.adv)) := by decide +kernel
end Seal
