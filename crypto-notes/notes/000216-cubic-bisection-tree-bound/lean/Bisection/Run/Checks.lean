import Bisection.Run.Final

/-! # What the kernel checks about the stored states

Each check runs one round, which takes the kernel about ten seconds and two gigabytes. -/

noncomputable section

namespace Bisection.Certificate

/-- One round leads from the state `n` to the state `n + 1`, which is written as the end of the segment from the empty
state 0. -/
def checkRound (c : Bool) (n : Nat) : Bool :=
  exceeds (nextTails c (state c n) (state c n)) (state c 0) (state c (n + 1)) 1000000

end Bisection.Certificate
