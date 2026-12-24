import Control.Part.Statement
theorem Control.top : Control.Claim := ⟨rfl, fun p => by induction p; assumption⟩
