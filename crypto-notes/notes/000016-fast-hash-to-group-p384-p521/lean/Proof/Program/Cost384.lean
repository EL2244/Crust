import Gen.Counts
import Proof.Program.Names
/-! # P-384: operation counts, by evaluation -/
namespace HashToGroup.Code

theorem counts384_ok : counts384.all (fun e => B384.cost e.1 == e.2) = true := by
  unfold Build.cost Build.prices
  by_names

theorem public384 : ∀ e ∈ counts384, (B384Lanes.cost e.1).secret = 0 := by
  unfold Build.cost Build.prices
  by_names

end HashToGroup.Code
