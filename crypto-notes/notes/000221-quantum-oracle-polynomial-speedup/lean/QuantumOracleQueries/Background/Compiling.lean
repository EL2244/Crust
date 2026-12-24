import QuantumOracleQueries.Background.Compiling.Programs
import QuantumOracleQueries.Background.Compiling.Reversible

/-!
# Writing quantum circuits in polynomial time

Eve is one uniform algorithm, so a classical machine has to write down every circuit that she runs. `Compiles e U O` says that
it can do so for the operator `U`. The rules for it are textbook facts, which the paper uses without comment.

* `Compiling/Rules`: products, loops, choices, inverses and ancillas.
* `Compiling/Gates`: single gates.
* `Compiling/Reversible`: any classical computation in polynomial time, by Bennett's trick.
* `Compiling/Programs`: the way to and from the shared library's definition of quantum polynomial time.
-/
