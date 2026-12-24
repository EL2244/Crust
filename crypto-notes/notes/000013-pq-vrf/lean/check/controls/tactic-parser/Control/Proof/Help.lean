import Control.Statement
macro "fresh" _h:num : tactic => `(tactic| rfl)
theorem Control.help : Control.Claim := rfl
