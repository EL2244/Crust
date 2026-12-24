import RecursiveGate.HashCasesClosed
/-! The messages of a step and of the units read off it. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness
variable {c : Cfg} (h : ∀ _ : Nat, c.next c = true)
abbrev I1 := I0 (cs := fun _ => c) h
abbrev F1 := fam (cs := fun _ => c) h QuadByteHash.p12
def unitG : Step W4 → Cs W4 := let G := cl1 c.d (F1 h)
  fun | .v x w => G (.inl (0, .inr (.v x, .v [] w))) | .s y w => G (.inl (0, .inr (.s y, .s { w with auth := [] }))) | s => liftC (I1 h).o (lifts [s])
def stM (s : StStep W4) : Cs W4 := s.own (I1 h).o c.d 1 ++ s.base.flatMap fun b => b.calls (I1 h).o ++ unitG h b
end CompiledCircuits.Cfg
