# Impagliazzo–Rudich holds with one quantum party, in Lean

This project proves the results of the paper's introduction: the attack with O(*n*¹³ δ⁻⁹ log(*n*|Σ|/δ)) classical
queries, its extension to protocols with any timing, the bound O(*n*¹⁴ δ⁻⁹ log(2*n*/δ)) for any Σ, the black-box
separation, and the protocol that forces *n*³ queries. Nothing is assumed. It uses Lean 4.34.1, Mathlib and our library
`Shared`.

## What to read

Other than Mathlib, one must trust only these four files and the definitions that they use from `Shared`: finite probability (`Law`, `unif`, `randomOracle`), quantum states and operations (`IsDensity`, `IsChannel`, `IsInstrument`, `IsPOVM`), classical and quantum query algorithms (`QueryAlg`, `QueryAlgorithm`, `standardOracle`), bit strings (`Str`), `PolyBounded` and `Negligible`.

| File | What it holds |
|:-|:-|
| [Definitions/Protocols.lean](OneQuantumParty/Definitions/Protocols.lean) | A quantum Alice and a classical Bob (Definition 7.1), and what it means to break them |
| [Definitions/QuantumProtocols.lean](OneQuantumParty/Definitions/QuantumProtocols.lean) | Two quantum machines that choose in private when to query (Remark 7.2) |
| [Definitions/BlackBox.lean](OneQuantumParty/Definitions/BlackBox.lean) | Fully black-box constructions (Definition 11.1) |
| [Statements.lean](OneQuantumParty/Statements.lean) | The statements below |

| In the paper | Statement | Proof |
|:-|:-|:-|
| Theorem 1.1, with a classical Bob | `MainTheorem` | `main_theorem` |
| Theorem 1.1, for two quantum machines of which one queries classically | `ClassicalQueries` | `classical_queries` |
| Theorem 1.2, in these two forms | `AnyRange`, `ClassicalQueriesAnyRange` | `any_range`, `classical_queries_any_range` |
| Remark 7.2 | `HasNormalForm` | `has_normal_form`; the count (*r* + 2)*n* is `QuantumProtocol.queries_le` |
| Theorem 1.1 without the condition on timing | `AnyTiming` | `any_timing` |
| Corollary 11.2 | `BlackBoxSeparation` | `black_box_separation` |
| The protocol of Brassard and Salvail (Section 1) | `CubicLowerBound` | `cubic_lower_bound` |

The last of these also tests the model, since it needs Alice to run Grover's search and Eve to be unable to cheat. As
further tests, `Protocol.exists_law` and `QuantumProtocol.exists_law` show that the two models define probability
distributions. A quantum machine can run any quantum query algorithm (`Machine.exists_of_queryAlgorithm`), and two
machines that read the same point are broken by one query but not by none (`exists_broken_iff_query`). The definition of
a black-box construction can be met with *c* ≤ *c′* (`exists_isBlackBox`), and its first condition with *c* = 1
(`exists_correct`).

## The proof

Start with [Picture/Basic.lean](OneQuantumParty/Picture/Basic.lean), which defines the picture of Section 2, and
[Attack/Phase.lean](OneQuantumParty/Attack/Phase.lean), which follows one phase of the attack (Figure 2).

| Folder | What it shows | In the paper |
|:-|:-|:-|
| `Picture/` | Pictures, tests, degree and influence | Sections 2, 7.2 and 7.3 |
| `Surprises/` | Surprises are safe to read (`read_surprises`) | Lemmas 10.3 and 10.8 |
| `Decoys/` | The decoy lemma (`decoy_lemma`), the bound by rank (`ex_entropy_le_of_rank`), the form for any range (`decoy_lemma_any_range`) and reading with decoys (`read_with_decoys`) | Section 8, Lemmas 10.3 and 10.6 |
| `Attack/` | The parties' queries (`alice_query`, `bob_query`), the induction (`Steps.won`), that the parties do not notice the decoys (`real_le_hybrid`), and the parameters | Lemmas 10.1, 10.5 and 10.7, Section 10.4 |
| `NormalForm/` | Padding Alice's queries, and imitating Bob classically | Remark 7.2 |
| `Separation/` | A function and an adversary on which the reduction fails | Section 11 |
| `Examples/` | The cubic lower bound and the tests | Section 1 |

## Where Lean differs from the paper

The statements are a little more general. Alice may use any quantum channels, Bob may repeat a query, and Eve is
deterministic. In a black-box construction, only the numbers and lengths of the queries and messages have to be
polynomial, and not the sizes of the circuits. So Lean speaks of machines with free computation, and never of circuits;
a family of circuits is such a machine once its messages and keys are padded to one length. The constant is 10¹³ in
Theorem 1.1 and 2 · 10¹³ in Theorem 1.2. The cubic lower bound says that a protocol exists, and its proof builds that of
Brassard and Salvail, rescaled so that Eve has *n*³ queries and the parties have O(*n*): `Puzzles.exists_puzzles` gives
its transcript and keys, and `Puzzles.pr_finds_le` bounds Eve's success. Requiring Eve to be deterministic does not weaken the lower bound, since her best coins can be fixed.

The proof takes another route in four places.

- Eve is built by induction from the end of the protocol, on unnormalized states. Distances are measured by tests, and
  square roots are replaced by linear upper bounds.
- In the decoy lemma, the unread part of Alice's table stays in superposition, as in Section 4.2, and the potential is
  the entropy of her side. A bound on the entropy that one query adds takes the place of Lemma 8.3.
- Eve stops recording decoys as soon as little information is left, and not after a random number of them. So
  `decoy_lemma` gives a rule for stopping that leaves at most (*n* ln(*T*|Σ|) + 1)/(*J* + 1) on average, where Lemma 8.2
  bounds the sum over the stages. In the same way `decoy_lemma_any_range` stands for Lemma 8.6.
- The separation chooses the tables one at a time by Markov's inequality, without the Borel–Cantelli lemma, and uses the bound in `Shared` on inverting a random function instead of Lemma 11.3.

To check these proofs, run `python3 check.py impagliazzo-rudich-one-quantum-party` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
