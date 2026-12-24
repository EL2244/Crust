import Vrf.Ring.Proof.Tree.Table
import Common.Tools.OracleTable
import Common.Tools.Ratio
/-! # Listed keys have paths -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal
theorem paths : Paths :=
  fun _ _ _ _ _ g v h => epsilon_spec (p := fun i => g i = v) (List.mem_ofFn.1 h)
end Vrf.Ring
