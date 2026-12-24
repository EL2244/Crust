import Control.Statement
macro "fresh" "=1" h:term : tactic => `(tactic| exact $h)
theorem Control.help : Control.Claim := by fresh =1 rfl
