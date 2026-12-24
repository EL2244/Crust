import Control.Part.Statement
theorem Control.top : Control.Claim := fun n h => absurd (h n) (Nat.lt_irrefl _)
