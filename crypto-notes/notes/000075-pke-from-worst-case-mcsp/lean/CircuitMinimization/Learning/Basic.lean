import CircuitMinimization.Definitions
import BlockCiphers.Standard.Translation.Learning
import Shared.Complexity.Circuit.Boolean

/-! # Learning gets easier for smaller circuits and larger learners -/

namespace CircuitMinimization

theorem Learnable.mono {n s s' T T' : ℕ} (h : Learnable n s T) (smaller : s' ≤ s) (larger : T ≤ T') : Learnable n s' T' :=
  BlockCiphers.Standard.CanLearn.mono h (fun _ _ small => small.mono smaller) larger le_rfl

end CircuitMinimization
