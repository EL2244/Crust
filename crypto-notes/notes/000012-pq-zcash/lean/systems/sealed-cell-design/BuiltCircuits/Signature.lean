import BuiltCircuits.Parameters
import CellSpec.CellWithSignature
import BuiltCircuits.Data.Signature
/-! The kernel runs the checker of the signature's hash calls on the rows of the prototype's signature check that it reads. -/
set_option maxRecDepth 100000
namespace SealedCell.Check.Built
open TowerField RowChecker Leaf PreimageSigRows KernelRun
/-- The signature check, with its numbers of hash blocks, adder blocks and fresh words: the rows that tie its hash calls together, and any further rows. -/
def signature (rest : List RowChecker.Row) : Cell.Gd := ⟨Signature.order.getD 0 0, Signature.order.getD 1 0, Signature.order.getD 2 0, raw Signature.rows ++ rest⟩
/-- the first of the 144 index bits among the fresh words -/
def indexBits : Nat := Signature.params.getD 0 0
abstract_steps PreimageSigRows.check over req nw Cell.nc km Cell.kd
theorem tab_eq (Γ) : tab Γ = (Γ.rows.map fun r => normRI (Cell.ren (tau Γ) r)).toArray := by rw [normRI_eq]; rfl
def testNet : Cell.Par := ⟨"test", 0, 0, 0, 0, fun _ => 0⟩
theorem signature_ok : (check testNet indexBits (signature []) (tab (signature [])) Signature.fresh Signature.place).toBool = true := by
  rw [check.over_eq _ steps, tab_eq]; decide +kernel
/-- ap_hash with no check left: on the test network, the signature check makes the verifier's hash calls. -/
theorem signature_hash {P : Cell.Par} (n : P.net = "test") {rest ak m σ} (h : (signature rest).Sat Cell.Full ak m σ) : HashHalf P ak m σ indexBits := by
  suffices k : HashHalf testNet ak m σ indexBits by
    have e : PreimageSigRows.key P = PreimageSigRows.key testNet := by funext a b; unfold PreimageSigRows.key Cell.kd; rw [n]; rfl
    have ⟨a, b, c, d, f⟩ := k
    exact ⟨by simpa only [StepOk, e] using a, b, by simpa only [e] using c, d, by simpa only [Query, NodeOk, e] using f⟩
  have a := signature_ok
  cases e : check testNet indexBits (signature []) (tab (signature [])) Signature.fresh Signature.place with
  | error => rw [e] at a; cases a
  | ok s =>
    obtain ⟨a, b, c, d, f, g⟩ := h
    exact ap_hash testNet e (by decide +kernel) (fun _ => And.left) ⟨a, b, c, d, f, fun r k => g r (List.mem_append_left _ (by simpa [signature] using k))⟩
end SealedCell.Check.Built
#print axioms SealedCell.Check.Built.signature_hash
