import DelsarteLimit.Statements
import DelsarteLimit.Codes.Delsarte
import DelsarteLimit.Program.Basic

/-! # No code is larger than the value of the program (Section 1.1) -/

namespace DelsarteLimit

/-- Delsarte's bound. -/
theorem delsarte_bound : DelsarteBound := fun _ _ code ne far =>
  have feasible := feasible_distanceDistribution ne
  have distance := hasDistance_distanceDistribution far
  ⟨feasible, distance, size_distanceDistribution code, size_distanceDistribution code ▸ feasible.size_le_LP distance⟩

end DelsarteLimit
