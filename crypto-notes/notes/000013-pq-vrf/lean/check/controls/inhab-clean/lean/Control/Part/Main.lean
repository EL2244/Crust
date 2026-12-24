import Control.Part.Statement
theorem Control.top : Control.Claim := fun T _ _ h => by have := T.odd; omega
