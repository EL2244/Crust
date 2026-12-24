import Control.Part.Statement
theorem Control.top : Control.Claim := fun _ h => absurd h (Nat.lt_irrefl _)
