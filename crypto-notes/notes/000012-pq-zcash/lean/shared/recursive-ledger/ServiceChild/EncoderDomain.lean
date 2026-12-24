import ServiceChild.FilledTables
/-! Boolean checks that calls of the instance are in their encoder's domain: wQuad tests one call of the leaf, quad or record shape, and wfs tests all calls of a list. -/
namespace CompiledCircuits.FilledTables
open LedgerRules LedgerRules.ChainCircuits
def wQuad : Safe.Call W4 → Bool
  | (t, [_, _, _, _]) => t = DomainTagNumber.leaf ∨ t = DomainTagNumber.quad
  | (t, [_, x, _, _, _, _]) => t = DomainTagNumber.record ∧ x.d = 0 ∧ x.a.toNat < 2^24 ∧ x.b.toNat < 2^24 ∧ x.c.toNat < 2^8
  | _ => false
def wfs (c : CompiledCircuits.Cfg) (a : FilledTables.Adv) (l : List It) : Bool := (l.flatMap (cal c a)).all fun y => (y.1 < 64 ∨ 68 < y.1 ∧ y.1 < 2 ^ 64) ∨ wQuad y
end CompiledCircuits.FilledTables
