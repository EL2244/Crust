import ConstantNoise.Programming.Attacker
import ConstantNoise.Programming.Shuffling
import ConstantNoise.Programming.Solvers

/-!
# Programming the machine

The assumptions are about machine code, but nobody wants to read the solvers in that form. This folder proves once that
randomized functions which are put together by certain rules have code, and what that code costs.

* `Execution`, `Routine`: what it means for a piece of code to compute a function at a cost.
* `Composition`, `Branching`, `Loops`, `Addresses`, `Scopes`, `Wiring`: the constructions in machine code.
* `Rules`, `Tables`, `Sampling`, `Shuffling`: the rules that the rest of the project uses.
* `Relocation`, `Attacker`: the attacker's own program as a routine, at its own cost.
* `Solvers`: a routine that succeeds often enough is a solver in the sense of the assumptions.
-/
