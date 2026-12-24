# A quantum search-to-decision reduction for decoding, in Lean

Both theorems of the paper are proved with the same constants, and so are its example and its two lemmas. The front page's count of
about 1/ε runs in parallel is a theorem too, for a black box and up to a logarithm. No result from the literature is assumed.
The decoder of Theorem 3.1 is a list of gates on at most three qubits and of queries to any random oracles, and its size and depth
are counted on that list.

The proofs use Lean 4.34.1 and Mathlib.

## What to read

To trust the result, read `AddingPhases/Statements.lean` and the four files in `AddingPhases/Definitions` (308 lines in all). They
rest on Mathlib, and on the shared library's definitions of finite probability, bit strings, syndrome decoding, quantum states, gates
and oracles. To see why it is true, read `Reduction/Decoders`, `Reduction/Phase` and `Reduction`, and then `LowerBound`. The folder
`Circuits` has the general rules for building shallow circuits.

| Paper | Statement | Proof |
|-|-|-|
| Theorem 3.1 | `SearchToDecision` | `search_to_decision`, in `Reduction` |
| Example 3.2 | `WorkedExample` | `worked_example`, in `Reduction` |
| About 1/ε runs in parallel (front page; remark after Theorem 5.1) | `FewRunsInParallel` | `few_runs_in_parallel`, in `FewRuns` |
| The last row of the table in Section 1 | | `exists_decoder`, in `Reduction` |
| Lemma 4.1 | | `one_matrix_stands_for_all`, in `Reduction/Gap` |
| Equation (4.2) | | `one_pass`, in `Reduction/Phase` |
| Sections 4.2 and 4.3 | | `first_decoder`, `second_decoder` |
| Section 4.4 | | `realizable_addPhases`, `realizable_singlePasses`, in `Reduction/Construction` |
| Theorem 5.1 | `SuperpositionIsNecessary` | `superposition_is_necessary`, in `LowerBound` |
| Lemma 5.2 | `BiasIsHardToDetect` | `bias_is_hard_to_detect`, in `LowerBound` |

The folder `Sanity` tests the definitions. The hypotheses of both theorems can be met (`exists_distinguisher`,
`exists_blackBoxReduction`). Probabilities add up to one in every model. Without queries, depth is the library's depth. The library's
quantum query algorithms are oracle algorithms, and so are circuits with a black box, with one evaluation for each run. Runs that
depend on one another take separate rounds. A distinguisher that reads only the matrix has no advantage. A decoder that ignores
its input does no better than guessing, and every decoder fails if there are many more error vectors than syndromes. One classical
evaluation attains the bound of Lemma 5.2.

## Conventions

* For both the distinguisher and the decoder, the final measurements count as a layer.
* Random choices have finitely many outcomes. An oracle algorithm is a finite tree with a finite memory, and its other oracles are
  part of its coins.
* As in the paper, Theorem 3.1 says that a decoder exists. It may depend on the distinguisher, and the time to write it down is not
  counted.
* Runs are counted for the black boxes of Section 5: Boolean functions with an advantage between ε and 2ε. There the two decoders
  are fixed before the distinguisher. Their other gates and their depth are bounded too, since a search for the error vector,
  classical or with Grover's algorithm, would need no runs at all.
* The price of a query to a random oracle is a parameter. Free queries can stand in for gates, so the assumption of Example 3.2
  is meant for positive prices, or for no oracles.

## Where the proof takes another route

* In place of Hamiltonian simulation, a copy in the first decoder makes two modified passes with a reflection between them. This
  step is shallower than the paper's by a logarithmic factor, and is proved for these passes only. Appendix A is neither used nor
  formalized, and the gate counts of Section 4.4 are replaced by others. Theorem 3.1 is stated as in the paper.
* In Theorem 3.1 the number of copies is chosen from the true advantage, so a large advantage need not be lowered first. The guess is added to the first spare check; the paper adds it to the last.
* The second decoder keeps an outcome if the workspace is clean, instead of testing its weight and syndrome as the paper does.
* Lemma 5.2 follows Appendix B, with one invariant in place of the sums over the tree.

## Not formalized

The estimates for Prange's algorithm and the costs of earlier reductions are not formalized. When the distinguisher is a quantum circuit, Lean bounds the decoder's gates and depth, as Theorem 3.1 does, and keeps no separate count of runs.

To check these proofs, run `python3 check.py quantum-decoding-search-to-decision` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
