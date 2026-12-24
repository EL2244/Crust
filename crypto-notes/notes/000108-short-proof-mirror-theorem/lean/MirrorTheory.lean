import MirrorTheory.Systems.MirrorTheorem
import MirrorTheory.Systems.Variants
import MirrorTheory.Systems.NonEquations
import MirrorTheory.Lines.Range
import MirrorTheory.Constructions.XorOfPermutation
import MirrorTheory.Constructions.EncryptedDaviesMeyer
import MirrorTheory.Sanity
/-!
# A short proof of Patarin's mirror theorem

`Definitions` and `Statements` say what is proved, and `Sanity` tests the definitions. The proofs are in five folders.

* `Greedy` is Section 4: place the sets greedily, follow the effect of one point, and watch the forecasts.
* `RandomSets` adds the symmetry, and proves Theorems 3.1 and 6.3.
* `Systems` turns equations into rigid sets, and proves the mirror theorem and its variants.
* `Lines` is Section 5: the counterexamples, and the range of the theorem.
* `Constructions` proves the two security bounds.
-/
