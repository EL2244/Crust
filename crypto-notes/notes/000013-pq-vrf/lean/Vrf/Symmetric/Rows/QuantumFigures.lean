import Vrf.Symmetric.Rows.Proof.QuantumLifts
import Vrf.Symmetric.Rows.Witness.QuantumFigures
/-! # The rows against quantum queries: figures and lifts -/
namespace Vrf.Symmetric.Rows.Top
open QFig
theorem quantumFigures : SumFigure := sumFigure
theorem freshHides : FreshHides := QFig.freshHides
theorem quantumLifts : SumLifts := sumLifts
end Vrf.Symmetric.Rows.Top
