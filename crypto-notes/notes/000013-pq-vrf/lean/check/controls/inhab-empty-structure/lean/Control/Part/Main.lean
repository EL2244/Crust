import Control.Part.Statement
theorem Control.top : Control.Claim := fun f => absurd (f 0).small (Nat.lt_irrefl _)
