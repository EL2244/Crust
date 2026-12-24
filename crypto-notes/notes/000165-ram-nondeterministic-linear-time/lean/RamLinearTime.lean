import RamLinearTime.Certificate.Printed
import RamLinearTime.Grandjean.Variants
import RamLinearTime.InMemory
import RamLinearTime.Sanity

/-!
# Nondeterministic linear time beats deterministic linear time on word RAMs

`Definitions` and `Statements` say what is proved. The proof goes through these modules in order, each with a folder of details.

* `Certificate`: any pattern of memory accesses has a few XORs from which every block can be replayed quickly.
* `Replay`: one program recovers any step of a computation from a certificate of `O(t / log* t)` words.
* `Speedup`: tests of pairs of steps catch every false certificate (Theorem 1.3).
* `Separation`: if guessing were cheap, the speedup would contradict the time hierarchy (Theorem 1.1).
* `Grandjean`: the same for `DLIN` and `NLIN` (Corollary 1.2).
* `Automata`: the same for a natural problem.
* `InMemory`: the same for the machine of Definition 4.1, which finds its input in memory.

`Programming` lets us describe algorithms for the word RAM with the loss of only a constant factor in time.
-/
