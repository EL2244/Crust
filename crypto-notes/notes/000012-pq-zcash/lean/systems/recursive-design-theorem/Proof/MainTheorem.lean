import Proof.TrapdoorHidden
import Proof.LinearLists
import Proof.RealCompression
import Proof.KidSizes
import Proof.EndAssembly
import Proof.PlansNoLoss
import Proof.SignerRows
import Proof.AcceptedItems
import Proof.StepAssembly
import Proof.DistinctDigests
import Proof.KeyDrawFolds
import Proof.FewTables
import Proof.LowDegree
import Proof.OuterStep
import Proof.InnerParts
/-! The main theorem. -/
namespace ReadStatement
theorem mainClaim_of (pk : W) : MainClaim (mkR pk) := have n := noded pk codeK; have i := inned pk
  ⟨finite, shortLists pk shortListsN shortListsI, lowR pk inLow, fewR pk inFew, step_of world (inStep i kecEq world) (foldStep world) (outStep (coded pk) world) (NodeTexts.accModel n),
    endOf pk realEq kecEq (hEq realEq) runOk usedOk (NodeTexts.treeI n realEq) (inEndH i realEq kecEq) (inEndS i realEq kecEq) msgsOk noLoss (wiredR realEq) timelyR (sigOn realEq)⟩
theorem mainClaim : MainClaim theR := mainClaim_of _
/-- what the compiled test shows -/
theorem met_the {c fl ad Z} (h : metB pk0 c fl ad Z = true) : type_of% (met codeK (inMet (inned pk0) kecEq) h) := met codeK (inMet (inned pk0) kecEq) h
#print axioms mainClaim
#print axioms met_the
end ReadStatement
