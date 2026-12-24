import Proof.RunInterface
import Proof.NodeInterfaces
import Proof.InnerInterfaces
import Proof.WitnessLosses
/-! The end from its parts. -/
namespace ReadStatement
def EndOf : Prop := ∀ pk, RealEq → KecEq → HEq → RunOk → UsedOk → TreeI (mkR pk) → InEndH pk (mkR pk) → InEndS pk (mkR pk) → MsgsOk → NoLoss → WiredR → TimelyR → SigOn → End (mkR pk)
end ReadStatement
