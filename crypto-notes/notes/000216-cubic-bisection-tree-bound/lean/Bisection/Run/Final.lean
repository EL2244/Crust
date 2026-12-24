import Bisection.Run.RedStates
import Bisection.Run.BlueStates

/-! # The stored states, by color -/

noncomputable section

namespace Bisection.Certificate

/-- The stored state number `n` for the color `c`. -/
def state (c : Bool) (n : Nat) : State := .load (if c then redStates else blueStates) n

/-- The state from which Proposition 7.1 is read off. -/
def finalState (c : Bool) : State := state c 61

/-- The state from which Appendix A starts. -/
def earlierState (c : Bool) : State := state c 60

end Bisection.Certificate
