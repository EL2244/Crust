# Key agreement from a hash, if the eavesdropper has no room to sort

These files use Lean 4.34.1 and Mathlib. They prove the paper's results end to end: the security of the protocol, with the paper's constants; the time, memory and messages of its parties; and both attacks. **Nothing is assumed.** What the paper cites is proved in the form in which it is needed: the mixing of the swap-or-not and sometimes-recurse shuffles here, and V. A. Markov's bound on coefficients, the hybrid argument and amplitude amplification in the shared library.

## What to read

About 480 lines, in `SmallMemory/`:

- `Definitions/Eavesdroppers`: Definition 4.1 (quantum channels on a register of bounded size, which may depend on the whole transcript), advantage, and classical eavesdroppers.
- `Definitions/Parties`: two parties with a few bits of memory, who hear each word once, and whose steps are taken by polynomial-time Turing machines.
- `Definitions/Construction`: Construction 4.2, down to Bob's seed and the shuffle.
- `Statements`.

They use Mathlib and the shared definitions of finite distributions (`Law`), of quantum states, channels and the standard oracle, of strings of bits and binary numbers (`Str`, `len`, `bin`, `num`), and of polynomial bounds and time (`PolyBounded`, `PolyTime`, `Efficient`). The first two files are needed because the shared models of query algorithms and of protocols with an oracle count no memory.

| Paper | Statement | Proved in |
|-|-|-|
| Theorem 1.1 | `KeyAgreementFromAHash` | `Main` |
| Construction 4.2: the keys are equal | `Agreement` | `Protocol` |
| Its costs in the two orders, which do not affect security | `LevelOrder`, `DepthFirstOrder`, `SameSecurity` | `Parties/` |
| Theorem 4.3, Corollary 4.4 | `CostsMultiply`, `ThreeHeights` | `Security` |
| Table 1 | `constant_height`, `KeyAgreementFromAHash`, `largest_height` | `Sanity`, `Main` |
| Proposition 5.1, and the abstract's last sentence | `Rereading`, `Sorting`, `ClassicalIsQuantum` | `Attacks/` |
| Proposition 5.2 | `BatchedGrover` | `Attacks/Grover` |
| Section 5.3: *N* = 2<sup>1400</sup> | `Sizes` | `Security` |

The attacks also test the model: with a little more memory, an eavesdropper of the very kind that Theorem 4.3 rules out finds the key. `Parties/SameSecurity` carries them over from the construction to the words that the parties put on the wire. `Sanity` puts security and attack side by side for one protocol (`memory_matters`) and at *N* = 2<sup>1400</sup>, where the bounds that 49 levels withstand break a single level (`secure_example`, `insecure_examples`). It shows that finding the key breaks the definition of security at the same cost (`exists_distinguisher`, `falls_to_grover`), and that the eavesdroppers include the quantum query algorithms of the shared library that output a bit, with their workspace counted as memory (`exists_of_queryAlgorithms`).

## The proof of security

Start at `secure_of_regime` in `Security`, and go on to `Climbing/Tree`.

| Paper | Theorem | File |
|-|-|-|
| Lemma 6.1: removing the seed | `abs_advantage_sub_ideal_le` | `Seed/Removal` |
| Lemma 6.2: Alice's messages | `ex_aliceMessages_le` | `Ideal/Messages` |
| Definitions 6.3 and 6.5, paths | `Program`, `touching`, `Program.Sparse` | `Paths/`, `Levels/Definitions` |
| Lemma 6.4: touching the root | `advantage_ideal_le` | `Ideal/Root` |
| Lemma 7.2, and varying the rate | `eval_one_le`, `ex_le_of_hasDegree` | `Polynomials/` |
| Lemma 7.3: guessing | `Wiring.ex_weight_le_of_missing` | `Levels/Guessing` |
| Lemma 7.4: planting | `exists_planting` | `Levels/Planting` |
| Proposition 7.1: touching given rows | `Wiring.ex_weight_amplitude_le` | `Levels/DirectProduct` |
| Proposition 8.1: one level up | `sparse_next` | `Levels/Grouping`, `Climbing/OneLevel` |
| Section 8.2: climbing the tree | `ex_weight_root_le` | `Climbing/Tree` |

The route is the paper's, with two simplifications. Sparsity is a property of an interval of Eve's one program, and the higher levels are put into a partial oracle instead of into her channels. And Proposition 7.1 bounds *U*[*A*] for a set of *j* rows directly, with no final projection. Lemma 6.4 therefore assumes, for every program, the bound ξ² on all the paths that touch the root taken together, and concludes 12ξ rather than 6*T*ξ. Lemma 7.4 states that there is a law for π⁰ and π¹ in which π⁰ avoids the marked names, when these number at most a twentieth of the rows; the witness is the law from the paper.

## Where the statements differ from the paper

- The parties' memory is shown to be polylog *N*, as Theorem 1.1 and Table 1 say. The exponents in Section 4.2 (*O*(*n*³) and *O*(4<sup>*h*</sup>*n*³) bits, *O*(*n*³) queries for a row) are not tracked, and so level order is treated only at heights where 4<sup>*h*</sup> is polylog *N*. Since the parties are uniform machines, the height must be computable from *n* in polynomial time; the third row of Table 1 is stated for rational ε.
- The attacks are charged for queries and for the memory kept across them, exactly as in Propositions 5.1 and 5.2, whose constants are made explicit. The work between two queries is not counted, so "as fast as Alice and Bob" is proved for queries only.
- Tuples are encoded in one particular way, as *n* + 8 words, and Alice also sends a first offset, which is zero. Eve's register may have any dimension up to 2<sup>*S*</sup>, and *h*₀ need not be the least possible.
- The comparisons in the running text of Section 5 are not stated separately, apart from `Sorting` and `Sizes`.

To check these proofs, run `python3 check.py key-agreement-vs-small-memory` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
