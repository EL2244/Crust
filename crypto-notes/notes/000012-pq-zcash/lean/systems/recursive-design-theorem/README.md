# A validator for the recursive design

This folder holds the Lean for [the page on the recursive design's validator](../../../notes/systems/recursive-design-theorem.md). `ReadStatement.theR` is a runnable validator for the design's 128 kB variant, using keyed BLAKE3 calls and a test network. The theorem `ReadStatement.mainClaim` proves `MainClaim theR`, whose two main clauses are these.

- `End`. Suppose that each block proof of an accepted chain has a witness in a given list (`Owed`), and that below a listed witness every proof has one later in the list and every fold is true (`Ext`). Then excess supply, a note spent or created twice, an altered payment or an unsigned spend yields a collision or a zero output among listed hash calls, or a preimage that opens the simulation trapdoor. The trapdoor's target is a public constant, so nobody generates a secret, but a preimage would forge proofs.
- `Step`. Over an ideal cipher and a uniform key, consider what the same verifier accepts on the attacker's queries alone. An accepted fold is true, and an accepted proof has a witness if some query reads the digest of its first commitment. This fails with probability at most $Q/2^{120}+Q^2/2^{240}$ against an attacker with $Q$ classical queries before it learns the key and $Q$ after.

The two are not composed, so `Ext` is an assumption, and `End` mentions neither time nor probability. Because the validator does not read the transparent pool, mints and deposits are unbounded in total. Start with the header of [Statement/KeyedStatement.lean](Statement/KeyedStatement.lean), which gives the assumptions and the scope in full.

| Folder | Contents |
|-|-|
| `Statement` | The hashes, the ledger as read from bytes, the four losses and `MainClaim` |
| `Validator` | The validator `theR` |
| `Proof` | The proof, ending in `MainTheorem.lean`, and what follows from the compiled tests (below). `View.lean` bounds what the verifier reads from the circuit files (`view`, `blind`) |
| `Plants` | Deliberately bad validators (below) |
| `CodeWalks` | Aids to that reading: which parts of the validator reach a hash, how many lines they span, and which of its constants are hash values |
| `Allocator` | Untrusted advice for the check of the circuit files |
| `tools` | `Run.lean` writes the validator's files and advice, runs `theR` on a chain and on damaged copies, and runs `metB` and `witB`. [The script and its output](../../../code/systems/recursive-design-theorem/) are with the program that makes the chain |

**Compiled tests.** `met_the`, in `MainTheorem.lean`, says what follows when the test `metB` passes on given files, chains and witnesses, and `met_safe` (`MetSafe.lean`) that the chain then shows no loss on the named data. `wit` (`StepWitness.lean`) says that, where `witB` passes, the queries of some program hold an accepted item at that one cipher and key. `OtherCipher.lean` defines the cipher for that test.

**Bad validators that fail the statement.**

- `theR` with a proof waved through (`waive_fails`).
- `theR` without its checks on block proofs, at its own parameters and on files that it accepts (`bare_more`, `bare_takes`, `bare_fails`).
- `theR` made to take a sample chain of another network and list nothing (`skip_fails`, which would hold of any validator).
- A validator that accepts everything and lists no call (`accept_all`, `all_fails`).
- A toy ledger without notes, which satisfies the statement with its balance rule and fails it without (`full_meets`, `full_takes`, `drop_fails`).

**Bad validators that satisfy it.** Some refuse every chain (`none_meets`), recognize the real hash or the digest of the circuit files (`cmp_meets`, `key_meets`, with variants including `row_meets`, `chid_meets` and `chk_meets`), or list a collision (`pair_meets`, `run_hole`). Because a trick grafted onto a good validator escapes runs on honest chains, a reading of the source must exclude it (`graft_meets`, given `Step` with $2^{121}$ in place of $2^{120}$, which leaves room for the trick's own error). The stored runs all use the digest of the files as the key, so they also miss a verifier that works only there, for which `Step` is void (`gate_meets`).

**Step bounds.** For circuit files of up to $2^{64}$ bytes, no count under `MainClaim` runs out (`Proof/StepBounds.lean`). The trees of the statement hash every leaf (`least_reads`, `keys_read`), and the digest of a file does not depend on the height of its tree, up to that size (`key_height`). The routes from a root to its leaves have four levels over the strata, enough for the sixteen shapes (`route_height`, `strata`). $Q$ counts queries, and a program that ends within $Q$ has the same log at any larger $Q$ (`log_more`). The file also compiles two files of [the theorems on the validator's counts](../../shared/recursive-ledger/README.md#step-bounds) against this variant.

The code has its own short names.

| In the code | On the page |
|-|-|
| table; row | witness; constraint |
| item; kids | a proof, inner proof or fold; the items inside a witness |
| root, seal; outer proof | block proof; any proof of the 16 circuits |
| key (`keyOf`); load test | the digest of the circuit files; their mechanical check |
| pair | a collision or a zero output |
| plan | payment terms |
| clear part | transparent part of a block |
