import ConstantNoise.Coins.ReadingProgram
import ConstantNoise.Coins.Reuse
import ConstantNoise.Coins.SearchProgram

/-!
# Learning from coins

Both solvers turn the experiment into coins that show heads rarely, and a little more or less often when a guess is right.
This folder has what the two have in common.

* `Steps`: how much one toss tells, and the choice of a step in a hybrid argument.
* `Credit`, `Search`: the sequential search for a good coin, which drops a coin as soon as the evidence turns against it.
* `Reading`, `Best`: recovering a vector from coins that hint at its parities.
* `Reuse`: deriving all tosses from a single instance.
* `Arithmetic`, `Loops`, `SearchProgram`, `ReadingProgram`: the search and the reading as programs, with their costs.
-/
