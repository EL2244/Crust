# Key agreement from tensor isomorphism, in Lean

Theorem 1.1 and every numbered result of Part II are proved, against classical and quantum eavesdroppers, for the
printed protocol on the printed ladders. Nothing is assumed besides the hardness assumption that each theorem names.
Running times are those of Turing machines, and the sizes of reductions are those of circuits.

## What to read
Paths are under `TensorIsomorphism/`.
- For Theorem 1.1 and its analogues for codes and forms, read `Definitions/Conventions`, `Definitions/Assumptions` and
  `Statements/Headline`, about 300 lines. They do not mention ladders.
- For Part II, add `Definitions/Ladder`, `Walk` and `ThreeLadders` (Definition 7.1, Construction 7.2 and the constructions of Section 8), and then `Statements/PartTwo`.

These files rely on Mathlib for their algebra and analysis. They use the shared library's `Definitions` of Probability, Complexity, Cryptography and Quantum, along with `LinearCode`, `echelon`, `orZero`, `PSpace` and the encoding of a unit as its value.

| Paper | Statement | Proved in |
|-|-|-|
| Theorem 1.1: keys from tensors | `KeysFromTensors` | `Tensors` |
| 34 million messages, 2¹⁰⁸ bytes and a loss of 2⁵⁹ | `Figures` | `Tensors/Figures` |
| Section 3: keys from any ladder | `KeysFromLadders`, `WalkIsEfficient` | `Ladders` |
| Lemma 7.3: signed cancellation | `Run.Balanced.error_le` and `Run.Balanced.secure`, stated in place | `Walk/Cancellation` |
| Theorem 7.4: the walk is secure | `LadderTheorem` | `Ladders` |
| Example 8.1: codes | `CodesFormALadder`, `CodeTheorem`, `MatricesAndCodes`, `KeysFromCodes` | `Codes` |
| Theorem 8.2: O(n³) messages for side n | `TensorsFormALadder`, `TensorTheorem` | `Tensors` |
| Theorem 8.3: forms | `FormsFormALadder`, `FormTheorem`, `KeysFromForms` | `Forms` |
| Proposition 9.1: the converse | `EveryFormatIsNeeded`, `SecurityImpliesAssumption`, `SecureIffAssumption` | `Tensors` |

A statement saying only that a protocol exists could meet a polynomial bound on the messages by rescaling `n`. The bounds that refer to the side of a tensor come from Theorems 8.2 and 8.3.

## Where the ideas are
`Moves/Cut`, `Moves/Grow` and `Tensors/Moves` steer a tensor, and `Tensors/Ladder` puts the moves together.
`Walk/Relays` and `Walk/Top` check the four conditions of Lemma 7.3, and `Walk/Converse` uses its identity for the
converse. The folder `Time` and the files named `Feasible` bound the costs. `Time/FairCoins` turns the walk into a
protocol with fair coins and bit strings.

`Sanity` tests the definitions. Every finite field can be given by tables, Eve's input determines all the messages,
and quantum adversaries include the Boolean circuits. The three types of form are exactly the alternating matrices, the
symmetric matrices and Mathlib's quadratic forms, with the usual changes of variables. Boolean circuits with far fewer
gates than there are slices do not refute the assumptions on tensors, forms and generator matrices. A feature with probability `p` that masks preserve and that a small circuit detects gives the advantage `p (1 - p)`. Invertibility is such a feature, for tensors with a single slice and, if `q` is even, for the diagonals of `n` symmetric matrices of side `n`. Moves that offer no choice force `L ζ + δ ≥ 1`, and a protocol that reveals its key is not secure.

## Where Lean and the paper differ
- A machine is given the field as its tables of addition and multiplication.
- A ladder's masks need only erase history, as the masks of any group do. Its preimage samplers are non-uniform circuits.
- A message has a box for everything that is sent in a run, and one of these boxes is filled. The counts of objects and bytes refer to the filled boxes. Eve is also given the empty boxes, so her input is about `2 L` times as long as the transcript.
- Eve's task is to tell the key from a fresh bit. This bounds her advantage in guessing it, at the cost of one gate if
  she is classical, and of about eight gates for each bit of her input if she is quantum.
- For classical adversaries, the `W` of Theorem 7.4 is smaller than in the paper: one preimage sampler and one of Alice's lists. For quantum ones it is nine times that, plus four gates for each bit of Eve's input, which can exceed one
  session. The polynomials of Section 8 absorb this.
- The quantum theorems hold for every set of gates that includes NOT, CNOT, Toffoli and Hadamard. The intended sets
  consist of unitaries on boundedly many qubits, as `standardGates` does.
- Theorem 8.3 and Example 8.1 are stated for all fields. They say nothing in the cases where, as the paper notes, the assumption is false (even `q` for symmetric matrices, and `q ≤ 4` for codes).

**Not formalized** are the other attacks on the assumptions, which the paper cites, sketches or estimates in Section 5
and in the remarks of Section 8. They include the front page's remark that an algorithm for MinRank would break the
assumption. The remark on keys of several bits is also left out.

The project uses Lean 4.34.1 and Mathlib. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py key-agreement-from-tensor-isomorphism` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
