import SumOfPermutations.Programming.Constructions
import SumOfPermutations.Programming.Transfer
import SumOfPermutations.Programming.UsualSense
import SumOfPermutations.Programming.Sanity

/-!
# From procedures to programs

* `Trees` and `Steps` unfold a program into a procedure, and show that it takes a constant number of steps for each tick.
  `Transfer` concludes that a program is as secure and as fast as the procedure that it implements.
* `Elementary` and `Programmable` are the rules for building programs. `Monomials`, `Tables`, `Simulator` and `Constructions`
  apply them to the simulator.
* `UsualSense` and `Sanity` test the model: a program is a simulator in the usual sense, and its steps hide no work.
-/
