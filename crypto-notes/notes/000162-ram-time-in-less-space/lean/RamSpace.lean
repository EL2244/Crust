import RamSpace.AnyOperations
import RamSpace.AnyOperations.Example
import RamSpace.Corollaries
import RamSpace.Examples
import RamSpace.GridTapes
import RamSpace.IndexTapes
import RamSpace.LogarithmicCost
import RamSpace.Table
import RamSpace.Time

/-!
# Random-access time `t` fits in space about `t^(2/3)`

`Statements` says what is proved. The proof follows the paper.

* `Polynomials` (Section 4): the map that extends a history by one block has low degree.
* `Algorithm` and `Correctness` (Section 5): a replay works in borrowed registers, and keeps only a bookmark of its own.
* `Space` (Section 6): two registers and one bookmark for each epoch take space `O(t^(2/3) · w · log(tw))`.
* `Table` (Theorem 3.2), `Languages` (Theorem 1.1), `Time` (its running time) and `LowerBound` (Theorem 1.2).
* `AnyOperations`: the word RAM of the introduction. `Programs` and `Corollaries`: the textbook word RAM.
* `IndexTapes` and `LogarithmicCost` (Section 7.3): random-access Turing machines, and RAMs with logarithmic cost. They share
  `Trials`, the search for a bound on the time, and `Hierarchy`, the step to the lower bound.
* `GridTapes` (Remark 7.4): tapes of higher dimension.

`Background` is a calculus of space bounds, which is proved equivalent to Turing machines.
-/
