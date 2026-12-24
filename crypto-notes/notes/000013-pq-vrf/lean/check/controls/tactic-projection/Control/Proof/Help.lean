import Control.Statement
macro "fresh" "[" hs:term,* "]" : tactic =>
  `(tactic| exact $hs.getElems.back!)
theorem Control.help : Control.Claim := by fresh [1, rfl]
