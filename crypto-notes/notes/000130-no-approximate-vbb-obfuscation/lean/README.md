# One-way functions rule out approximate obfuscation, in Lean

This project proves the paper's theorem and its three corollaries, with running times on Turing machines. Theorem 1.1 and
Corollaries 7.2 and 7.4 are proved both against probabilistic polynomial time and against attackers with advice, which in the
corollaries are the simulators. The project uses Lean 4.34.1 and Mathlib.

**Nothing is assumed but the one-way function in the statements.** The results that the paper cites on the way are proved too:
generators from one-way functions (Håstad, Impagliazzo, Levin and Luby, by a reduction without advice), pseudorandom functions
and permutations, and the removal of a random oracle (Canetti, Kalai and Paneth). So is the converse of Theorem 1.1, that such a
family for agreement 2/3 implies one-way functions (Bitansky and Paneth).

## What to read

To trust the results, read [Definitions](ApproximateObfuscation/Definitions.lean) and
[Statements](ApproximateObfuscation/Statements.lean). They rest on Mathlib, and on the shared library's definitions of finite
probability, polynomial time, circuits and one-wayness. The corollaries say that something does not exist, so we also check that
it could: if P = NP, then both kinds of obfuscator exist, with any positive error (`obfuscatorsIfPEqualsNP`,
`IsObfuscator.withOracle`). [Sanity](ApproximateObfuscation/Sanity.lean) has further checks. Without any assumption, one
efficient family only hides its secret and another only gives it away (`Family.blind_hides`, `Family.leak_extractable`). A random
constant obfuscates the circuits with one output, with error one half (`isObfuscator_coin`), and the identity does not, with or
without an oracle (`not_isObfuscator_id`, `not_isOracleObfuscator_id`).

To see the idea, read [Construction](ApproximateObfuscation/Construction.lean), and then
[Nonces](ApproximateObfuscation/Extraction/Nonces.lean), [Voting](ApproximateObfuscation/Extraction/Voting.lean) and
[Lists](ApproximateObfuscation/Extraction/Lists.lean). [Main](ApproximateObfuscation/Main.lean) puts everything together.

| Paper | Lean | Module |
|-|-|-|
| **Theorem 1.1** | `robustlyUnobfuscatableFunctions` | Main |
| Section 1: the assumption is minimal | `oneWayFunctionsAreNecessary`, `oneWayFunctionsExist_iff` | Limits, Main |
| Section 1: if P = NP; agreement one half | `obfuscatorsIfPEqualsNP`, `noExtractionAtOneHalf` | Limits |
| Section 3.1: generators, functions, permutations | `OneWayFunctionsExist.pseudorandomGenerator`, `.pseudorandomFunction`, `.strongPermutation` | Sanity, Pseudorandom |
| Section 3.2: the function; (3.2); (3.3) | `Secrets.function`, `.matching_bijective`, `.add_labels` | Construction |
| Definition 3.1; (3.4) | `Secrets.Errs`; `Secrets.errorRate_le` | Construction, Construction/Errors |
| Propositions 3.2 and 3.3 together | `singleQueryFamily` | SingleQuery |
| Proposition 3.2 | `exists_extractor` | Extraction |
| Lemma 4.1 | `Services.Accurate.pr_nonce_ne_le`, `.close_nonce` | Extraction/Nonces |
| Lemma 4.3 | `Services.Accurate.pr_gate_ne_le`, `.pr_spoiled_le` | Extraction/Voting, Extraction/Lists |
| Proposition 3.3; Lemma 5.1 | `OneWayFunctionsExist.hiding`; `Hiding.view_independent` | Hiding, Hiding/Symbolic |
| Section 6 | `SingleQueryFamily.robust` | Batches |
| **Corollary 7.2** | `noApproximateObfuscator` | Main, Obfuscators |
| **Corollary 7.3** | `noRandomOracleObfuscator` | Main, Obfuscators |
| Section 7.1: removing the oracle | `IsOracleObfuscator.remove_oracle` | Obfuscators/RandomOracle |
| **Corollary 7.4** | `noOneBitObfuscator` | Main, Obfuscators |

## Where Lean and paper differ

In the statements:

- A family has a member for every security parameter, not only for the powers of two, and its number of inputs strictly increases. Theorem 1.1 gives such a family, and the converse starts from one. A gate is any function of two bits.
- `singleQueryFamily` states Propositions 3.2 and 3.3 for some family, some test for errors that satisfies (3.4) and some
  constant. `exists_extractor` and `OneWayFunctionsExist.hiding` state them for the function in Construction, where a nonzero
  answer of the zero component also counts as an error. The printed lengths
  and the constant 10⁻⁵ are not certified: our blocks have 2n bits, pseudorandom functions have keys of polynomial length, and
  the tolerated error rate is 1 / (8·10⁸ (n + 1)).
- The random oracle takes strings of one polynomial length to bits. That this covers queries of several lengths and longer
  answers is standard, and is not proved here. The obfuscator is limited only in its queries, and not in its time. It is given a circuit of the family, and so can find a key, which is what Canetti, Kalai and Paneth give it. Their
  simulators are circuits of polynomial size, and ours are machines with advice, which can run these (`OracleNetlist.canRun`).
- The oracle is removed in the form that Corollary 7.3 needs: the error grows by a constant, the circuits have size polynomial in
  their number of inputs, and nothing is claimed about the running time of the new obfuscator.

In the proofs:

- An instruction may name any gate, and not only NAND. The extractor's lists hold instructions rather than ciphertexts, so
  Hoeffding's inequality does the work of McDiarmid's and of Corollary 4.2. All wires are updated in rounds, and extra rounds
  replace the idle gates. The padding is drawn once, so Lemmas 4.1 and 4.3 start from services that each err with probability
  at most ε. A gate adds 2069ε, where the paper's proof has 157ε.
- Lemma 5.1 is proved by counting rather than by lazy sampling, with the constant 18 in place of 10.

Each file's opening comment notes the smaller differences. One remark that rests on other people's papers is not formalized: the
extension to graded encodings, generic groups and ideal trapdoor permutations (Section 7.1).

To check these proofs, run `python3 check.py no-approximate-vbb-obfuscation` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
