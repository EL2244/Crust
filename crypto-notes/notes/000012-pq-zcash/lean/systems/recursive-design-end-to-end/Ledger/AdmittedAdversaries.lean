import Ledger.DisciplineOnPlays
/-! The admitted adversaries: fresh z, valid names, early openings -/
namespace PrunedLedger
variable {U : Nat}
def Past.Valid (g : Past U) (N : NoteName) : Prop := (g.payee N).isSome ∨ N.at = none
def Past.Admitted (g : Past U) : Move U → Prop
  | .credit _ _ N _ => g.Valid N
  | .walk .. => True
  | .plan _ q z => (∃ i, z = .fresh i ∧ i ∉ g.plans.map (·.2)) ∧ ∀ y ∈ q.ins, g.Valid y.2
  | m => g.Ok m
def Adv.EarlyOpen : Adv U → Past U → Prop
  | .out _, _ => True | .ask _ k, g => ∀ v, (k v).EarlyOpen g | .boxV _ _ _ k, g | .boxS _ _ _ k, g => k.EarlyOpen g
  | .look k, g => ∀ B, (k B).EarlyOpen g | .move m k, g => g.Admitted m ∧ ∀ r, (k r).EarlyOpen (g.after m r)
end PrunedLedger
