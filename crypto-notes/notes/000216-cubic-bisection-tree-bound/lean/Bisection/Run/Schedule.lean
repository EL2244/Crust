import Bisection.Certificate.Program

/-! # Which states are stored

The kernel checks the first 52 rounds one at a time. Later the states change slowly and move almost in a straight line,
so that nine segments cover the rest.

A segment is slower than the plain iteration. The state that the iteration reaches in 130 rounds is proved to be reached
within 200, and that of round 216 within 240. -/

namespace Bisection.Certificate

/-- The rounds of the plain iteration whose states are stored. They become the states number 1 to 61. -/
def storedRounds : List Nat := List.range' 1 52 ++ [57, 62, 66, 72, 80, 88, 104, 130, 216]

end Bisection.Certificate
