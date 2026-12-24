import Vrf.Symmetric.Ruled.Proof.Ascon
import Vrf.Symmetric.Ruled.Proof.Figures
/-! # The Ascon VRF under the rules for quantum queries is unique, unbiasable and correct -/
namespace Vrf.Symmetric.Ruled
open AsconVrf
theorem anyKey : RuledAnyKey := ruledAnyKey
theorem correct : RuledCorrect := ruledCorrect
theorem cases : RuledCases := ruledCases
theorem figures : RuledFigures := ruledFigures
end Vrf.Symmetric.Ruled
