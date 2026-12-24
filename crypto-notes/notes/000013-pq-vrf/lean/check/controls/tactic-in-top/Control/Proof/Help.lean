import Control.Statement
macro "fresh " h:term : tactic => `(tactic| exact $h)
