import Control.Statement
macro "fresh" "[" hs:term,* "]" h:term : tactic =>
  `(tactic| (have := [$hs,*]; exact $h))
theorem Control.help : Control.Claim := by fresh [1, 2] rfl
