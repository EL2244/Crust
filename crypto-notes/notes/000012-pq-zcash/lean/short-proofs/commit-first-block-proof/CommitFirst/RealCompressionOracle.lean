import RecursiveGate.FastCompression
import CommitFirst.HashOracleLayer
/-! The oracle over any compression c of realC's type; over realC it runs on machine words. -/
set_option autoImplicit false
namespace CommitFirst
open LedgerRules.ChainCircuits TerminalVerifier
def gW (x : D4) : W4 := ⟨x.a, x.b, x.c, x.d⟩
def wG (x : W4) : D4 := ⟨x.a, x.b, x.c, x.d⟩
/-- the call behind a point: counter t, length 64, flags 27 -/
def cu (z : ByteVerifier.In) : RecursiveGate.Cu := (z.t.toBitVec, RecursiveGate.lfK 64 27, encW (gW z.cv), encW (gW z.l), encW (gW z.r))
def oc (c : CompiledCircuits.Cf) (z : ByteVerifier.In) : ByteVerifier.Out := let u := cu z; let y := c u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2; ⟨wG (decW y.1), wG (decW y.2)⟩
def realB (z : ByteVerifier.In) : ByteVerifier.Out := let y := RecursiveGate.cmp2 z.t 0x1b00000040 (gW z.cv) (gW z.l) (gW z.r); ⟨wG y.1, wG y.2⟩
theorem realB_eq : realB = oc CompiledCircuits.realC := funext fun z => by
  have := RecursiveGate.cmp2_eq z.t 0x1b00000040 (gW z.cv) (gW z.l) (gW z.r)
  unfold realB oc; generalize RecursiveGate.cmp2 .. = y at *
  exact congrArg (fun y : Leaf.Dg × Leaf.Dg => (⟨wG (decW y.1), wG (decW y.2)⟩ : ByteVerifier.Out)) this
end CommitFirst
#print axioms CommitFirst.realB_eq
