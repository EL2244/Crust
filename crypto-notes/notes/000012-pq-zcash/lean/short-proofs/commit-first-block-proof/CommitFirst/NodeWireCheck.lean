import CommitFirst.CircuitCutToJoin
import CommitFirst.ExecutableConstantsInstance
import CommitFirst.VerifierLogView
import CommitFirst.WireDecoder
/-! V's check of the wire under real BLAKE3 as the slot chk of the node. -/
set_option autoImplicit false
namespace CommitFirst
open TowerProofs TowerField RecursiveVerifier.WholeMessageStep LedgerRules.RecursiveRows CompiledCircuits RecursiveGate RecursiveGate.RootCheck
open ByteVerifier (OP chkW Sh)
theorem realO_eq : oOf realB = realO := funext₂ fun _ _ => by unfold realO; rw [LedgerRules.ChainCircuits.ByteBridge.cmp_fast]; rfl
/-- the leaf's wire: the digest that the node computed, then the proof -/
def wire (d : Leaf.Dg) (e : List UInt8) : ByteArray := ⟨((LedgerRules.ChainCircuits.decW d).bytes ++ e).toArray⟩
theorem u64_le (v : UInt64) (b : ByteArray) (i) (h : ∀ k < 8, TerminalVerifier.by8 b (i + k) = (v >>> .ofNat (8 * k)).toUInt8.toUInt64) : TerminalVerifier.u64 b i = v := by
  have h0 := h 0 (by omega)
  simp only [TerminalVerifier.u64, TerminalVerifier.u32, Nat.add_assoc, Nat.reduceAdd, show TerminalVerifier.by8 b i = _ from h0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, Nat.reduceLT]
  refine UInt64.toNat_inj.1 ?_
  have := v.toNat_lt
  simp [Nat.shiftRight_eq_div_pow]; omega
theorem wire_x (d e) : lD (.rd (wire d e) 0) = d.l := by
  have : ∀ j < 4, TerminalVerifier.u64 (wire d e) (8 * j) = [(LedgerRules.ChainCircuits.decW d).a, (LedgerRules.ChainCircuits.decW d).b, (LedgerRules.ChainCircuits.decW d).c, (LedgerRules.ChainCircuits.decW d).d].getD j 0 := fun j l => u64_le _ _ _ fun k p => by
    interval_cases j <;> interval_cases k <;> rfl
  rw [TerminalVerifier.D4.rd, this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega)]; rfl
variable (s : Sh) (cid : TerminalVerifier.D4) (b : ByteArray)
/-- the slot chk of the verifier -/
def chkV (d : Leaf.Dg) (e : List UInt8) : Bool := (chkW s cid b (wire d e)).run realB = 0
end CommitFirst
#print axioms CommitFirst.realO_eq
