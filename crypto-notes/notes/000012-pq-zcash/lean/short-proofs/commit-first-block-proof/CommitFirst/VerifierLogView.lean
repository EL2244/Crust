import CommitFirst.RealCompressionOracle
import RecursiveGate.ClosedLift
/-! The verifier's points and answers in the log of single calls. -/
set_option autoImplicit false
namespace CommitFirst
open TowerProofs RecursiveGate RecursiveGate.CipherLift
def eD4 : Rows.D ≃ TerminalVerifier.D4 := ⟨fun x => ⟨⟨x.a⟩, ⟨x.b⟩, ⟨x.c⟩, ⟨x.d⟩⟩, fun x => ⟨x.a.toBitVec, x.b.toBitVec, x.c.toBitVec, x.d.toBitVec⟩, fun _ => rfl, fun _ => rfl⟩
def eOut : Rows.Out ≃ ByteVerifier.Out := ⟨fun x => ⟨eD4 x.lo, eD4 x.hi⟩, fun x => ⟨eD4.symm x.d, eD4.symm x.e⟩, fun _ => rfl, fun _ => rfl⟩
def eIn (z : ByteVerifier.In) : Rows.In := zi (cu z)
theorem eIn_inj : Function.Injective eIn := Function.LeftInverse.injective (g := fun y => ⟨⟨y.ct.c⟩, eD4 y.cv, eD4 y.m0, eD4 y.m1⟩) fun _ => rfl
/-- the verifier's log inside a log D of cells: the answer is the output function of the state -/
def view (D : Finset (Rows.In × ChildLayoutSteps.Cell)) (z : ByteVerifier.In) (o : ByteVerifier.Out) : Prop := ∃ s, ((own (eIn z)).1, s) ∈ D ∧ o = eOut (BlakeCipher.outp (eIn z).cv (s (own (eIn z)).2))
variable {D : Finset (Rows.In × ChildLayoutSteps.Cell)} {c : CompiledCircuits.Cf} (s : Shows D c) {z : ByteVerifier.In}
include s
theorem view_val {o} (h : view D z o) : o = oc c z := have ⟨y, m, e⟩ := h; e.trans (congrArg eOut (s (cu z) y m))
theorem view_has (h : Has D (cu z)) : view D z (oc c z) := have ⟨y, m⟩ := h; ⟨y, m, (congrArg eOut (s (cu z) y m)).symm⟩
end CommitFirst
#print axioms CommitFirst.view_has
