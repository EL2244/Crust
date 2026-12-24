import LinkProofs.Linked
import LinkProofs.BlockMatrices
import LinkProofs.NodePorts
import LinkProofs.JoinedSentence
import LinkProofs.SignedFromMatrices
import LinkProofs.SmallCircuit
import LinkProofs.Release
import LinkProofs.SyncReads
import LinkProofs.LongWalk
import LinkProofs.WideCircuits
import LinkTest.Pass
import LinkStatement.FileImage
import Proofs.SafetyTheorem
import Proofs.ArchiveHistoryLaws
namespace PrimeDesign.CircuitLink
open FundsRows in
theorem plans_ok : ∀ p ∈ plans, p.Sound := by
  simp only [plans, List.forall_mem_cons]
  exact ⟨planCells_ok, fun _ => at_sound _, planR_ok, planWr_ok, planWc_ok, planWk_ok, FundsRows.planS_ok (by decide), planSg_ok, fun _ h => by cases h⟩
theorem link (h) : Linked BlockMatrix.test (theLoad h) ∧ Tied BlockMatrix.test (theLoad h) ∧ Blocks BlockMatrix.test := ⟨linked plans_ok, tied (linked plans_ok) (safe histFile_ok), BlockMatrix.blocks⟩
theorem ports (h) : Ported BlockMatrix.test (theLoad h) Entry.port := Entry.ported
theorem whole_all (h) : Whole (passAll BlockMatrix.test (theLoad h) Entry.port (HashSigner.test h)) := whole_of HashSigner.signed (link h).1 (link h).2.1 (ports h)
theorem whole (h) : Whole (thePass h) := ⟨(whole_all h).1, fun P cv S M reg E es hs acc bs N r a => (whole_all h).2 P cv S M reg E es hs acc bs N r (by
  simp only [thePass, passAll, Bool.and_eq_true, List.all_eq_true, List.forall_mem_map, List.forall_mem_singleton, Task.spawn] at a ⊢
  exact ⟨⟨a.1.1.2, a.1.2⟩, fun x hx => (a.2 x hx).2⟩)⟩
end PrimeDesign.CircuitLink
#print axioms PrimeDesign.CircuitLink.link
#print axioms PrimeDesign.CircuitLink.whole
