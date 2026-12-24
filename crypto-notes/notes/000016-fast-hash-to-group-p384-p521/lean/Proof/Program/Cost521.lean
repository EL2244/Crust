import Gen.Counts
import Proof.Program.Names
/-! # P-521: operation counts, by evaluation -/
namespace HashToGroup.Code

theorem counts521_ok : counts521.all (fun e => B521.cost e.1 == e.2) = true := by
  unfold Build.cost Build.prices
  by_names

theorem public521 : ∀ e ∈ counts521, (B521Lanes.cost e.1).secret = 0 := by
  unfold Build.cost Build.prices
  by_names

end HashToGroup.Code
