import Control.Part.Statement
theorem Control.Witness.more (n : Nat) (h : Control.Hard n) : Control.Hard (n + 1) := fun k => Nat.lt_succ_of_lt (h k)
