import Control.Part.Statement
theorem Control.top : Control.Claim := fun n a b => by unfold Control.Small at a; unfold Control.Large at b; omega
