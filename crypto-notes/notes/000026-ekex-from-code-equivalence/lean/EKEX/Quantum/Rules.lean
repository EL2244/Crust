import EKEX.Quantum.Eve
import EKEX.Quantum.Search
import EKEX.Quantum.Fourier
import EKEX.Quantum.Solver

/-! # The quantum rules

The rest of the proof treats a quantum circuit as a random function with a size, and uses only these rules.

* `Basic`: `Tests` for circuits that contain Eve, `Quantum` for parts of a solver, their composition, and the observers.
* `Eve`: her own circuit as a test.
* `Prefix`: an amplified test is an observer (`Tests.signed`, `Tests.unsigned`), and an observer gives a coin (`exists_coin`).
* `Search`: amplitude amplification, with a known or an unknown probability of success.
* `Coins`: the test for a zero amplitude (`Quantum.filter`), and the search for one (`Quantum.seek`).
* `Fourier`: Fourier sampling.
* `Solver`: a circuit that finds permutations refutes the assumption. -/
