import PrunedLedger.BaseDesign
/-! Rules for chains that may hold mints -/
namespace PrunedLedger
variable (P : Params)
/-- Rules, but a block may also hold mints: entries without actions, whose one leaf is cms -/
abbrev RulesM (ch : Chain) : Prop := ch.length < 2 ^ P.d' ∧ (∀ b ∈ ch, (leaves b).length ≤ P.ν) ∧
  (∀ x ∈ forms ch, (N1 P x.2 ∧ N2 P x.1 x.2 ∧ N3 x.2) ∨ x.2.pairs = []) ∧ N4 P ch
end PrunedLedger
