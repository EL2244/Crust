import Control.Statement
macro "fresh" h:term : tactic => `(tactic| exact $(id h))
theorem Control.help : Control.Claim := by fresh rfl
