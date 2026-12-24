import MatchingSDP.Matching
import MatchingSDP.MaxCSP
import MatchingSDP.Polytopes
import MatchingSDP.Sanity
import MatchingSDP.UpperBounds

/-!
# Perfect matching has no small semidefinite program

The results are stated in `Statements`, on top of `Definitions`. The main proof is best read in this order.

1. `Formulations/Factorization`: a formulation is a proof, that is, a psd factorization of the slack matrix.
2. `Grigoriev` and `Matching/Tseitin`: squares of low degree cannot see parity.
3. `Decoys`, `Matching/Gadget` and `Matching/Embedding`: the parity equations are hidden in a random matching.
4. `Lifting`: averages and square roots, taken in turn, make a small factorization into nearly a sum of such squares.
5. `Matching/Rank`: so the slack matrix has exponential psd rank.
6. `Graphs` and `Matching`: explicit graphs of degree three, and the main theorem.

`Polytopes` and `UpperBounds` are Section 6 of the paper, and `Pattern` and `MaxCSP` are Section 7. `Sanity` tests the
definitions.
-/
