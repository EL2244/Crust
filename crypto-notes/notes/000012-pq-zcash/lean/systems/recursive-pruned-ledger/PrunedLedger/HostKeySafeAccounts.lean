import PrunedLedger.HostRuns
import PrunedLedger.LinkedSafeAccounts
/-! The claims for safe accounts, with runs under a host's key (Seen; the list seen in ForeignSpendSeen) -/
namespace PrunedLedger.M
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens)
variable (ch : WChain) (ev : Nat × WForm → LinkedOwners.Ev) (runs seen : List Press) (lost : Row → Nat × Nat → Prop) (os : List OwnNamed)
def ForeignSpendSeen : Prop :=
  let foreign : Nat × WForm → Bool := fun x => ∀ R ∈ runs ++ seen, R.eff.tx H ≠ x.2.eff.tx H
  let held : Tri Nat → Bool := fun t => t ∈ os.map (·.1.tri H)
  LinkedOwners.Honest T H S G ch ev runs os → (∀ R ∈ seen, R.Seen T H) →
  (∀ o ∈ os, ∀ x ∈ forms ch, o.1 ∈ x.2.ins → LinkedOwners.Fine T H S G ev runs lost o x) →
  (∀ x ∈ forms ch, ¬ foreign x → ∀ N ∈ x.2.ins, N ∈ os.map (·.1)) →
  (((forms ch).filter foreign).map fun x => x.2.eff.vb + (x.2.fee : Int)).sum
    + val (·.v) ((((forms ch).filter foreign).flatMap (·.2.makes H)).filter held)
    + val (·.v) ((unspent H ch).filter (!held ·))
    = val (·.v) ((((forms ch).filter (!foreign ·)).flatMap (·.2.makes H)).filter (!held ·)) ∧
  ∀ x ∈ forms ch, ¬ foreign x → ∃ R ∈ runs ++ seen, Truth H R.toRun x.2 ∧ Obeys T.P H R.toRun x.2
def TxMatchSeen (R : Press) : Prop := Wd T H ch → R.Seen T H → ∀ x ∈ forms ch.pub, R.eff.tx H = x.2.eff.tx H →
  R.eff = x.2.eff ∧ T.row x.1 = T.rowOf R.eff ∧ (R.eff.ex ≠ 0 → x.1 ≤ R.eff.ex) ∧
  ∀ c ∈ R.cells.zipIdx R.lo, (∀ a ∈ c.1.acts.zipIdx, ¬ a.1.spend →
      (chunk (T.at x.1) x.2.pairs c.2)[a.2]? = some ((a.1.N.tri H).cm H, a.1.N.ψ)) ∧
    (∀ f ∈ c.1.fee, x.2.cms = Tri.cm H ⟨f.κ H, x.2.eff.a c.2, f.w - x.2.fee⟩ ∧ x.2.fee ≤ f.cap) ∧
    x.2.e ≤ c.1.eb ∧ x.1 < (c.1.eb + 2) * T.P.E ∧ (c.1.fee.isSome ↔ c.2 + 1 = x.2.eff.c) ∧
    c.1.acts.length = (chunk (T.at x.1) x.2.pairs c.2).length
def OwnersNoDoubleSeen (R R' : Press) : Prop := Wd T H ch → R.Seen T H → R'.Seen T H → R.eff.tx H ≠ R'.eff.tx H →
  (∃ w ∈ R.names H, w ∈ R'.names H) →
  ¬ ((∃ x ∈ forms ch.pub, x.2.eff.tx H = R.eff.tx H) ∧ ∃ y ∈ forms ch.pub, y.2.eff.tx H = R'.eff.tx H)
end PrunedLedger.M
