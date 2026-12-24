# Lean proofs of what the recursive design's circuits mean

These files accompany [Checking the recursive design's circuits in Lean](../../../notes/systems/recursive-machine-checks.md). They write the relations for spending and signing out plainly, and prove that, if witnesses can be extracted under an accepted proof, they meet these relations or show a collision, a zero digest or a preimage. Start with `PlainWords/PlainStatements.lean`, which holds only definitions and is the page's section 2.

| Theorem | File in `PlainWords/` | What it says |
|---|---|---|
| `model` | `CircuitMeaning.lean` | The plain relations are equivalent to those of the ledger model, for up to 16 signers and apart from history. |
| `fin`, `finB` | `BytesToStatements.lean` | Theorem C. If the verifier accepts and a log of hash calls meets `Loc`, then the tables that the log names meet both relations for every group of actions, or give a collision, a zero digest or a preimage for the simulation trapdoor. |
| `absent`, `logs` | `HistoryLeaves.lean` | Theorem E. If the inner proofs decode, the chain's epoch trees fit within their depth and a spend's anchor lifts to one of the chain's, then, with the same kinds of exception, each of its nullifiers is absent from its epoch's tree, from the note's birth to the epoch before the spend's anchor. |
| `rare` | `HistoryLeaves.lean` | With an ideal cipher, history proofs rarely fail to decode, and so, separately, do the proofs of a sync service. |
| `pay`, `safeH`, `hist` | `CircuitMeaning.lean` | The circuit `pay` runs the verifier of the history proof. That proof has a round error of $2^{-160}$, and with an ideal cipher it decodes, except rarely, to a chain of lookups for each spend of an older note. |
| `decoded` | `HistoryLeaves.lean` | On a given log of real hash calls, each with one answer, the witness to which an inner proof decodes is unique. |
| `chain_safe` | `ChainTest.lean` | One test on a chain, the provers' tables and named notes. If it returns true, the validator accepts the chain, and the notes and the transparent pool are safe on it, up to a collision or a zero of SHA-256. A spend counts as authorized if the tables verify enough signatures on it. The theorem assumes no extraction. |
| `chain_met`, `fin_met` | `ChainTest.lean`, `ChainMet.lean` | If the same test returns true, the hypotheses of `rec_chainP` hold on the chain, with no device's run listed: the mechanical check, the validator's acceptance, decoding of the inner proofs, and `Loc` for each block proof. On the test network those of `fin` hold for each block proof of 59,840 bytes. No mergeable proof is tested as a root. |
| `shapes`, `rareH` and others | `KernelParts.lean` | Parts of the checks that read no file, evaluated by the kernel; with them, the first half of `rare` without a check. |
| `word_count`, `tree_under` | `StepBounds.lean` | The counts on which the plain statements recurse do not run out. [The shared library](../../shared/recursive-ledger/README.md#step-bounds) shows this for the verifier and the checks. |
| `mixAll_test` | `BranchTable.lean` | On the test network with one branch, the check `mixAll` that `rec_chainP` assumes follows from `recAll` and `svOk`. The kernel evaluates the rest of it. |
| `svOk_pin` | `BranchTable.lean` | `svOk` fixes a hash constant, which the test network meets. It fails on two other networks and on another chain of this one, for all circuit files. |
| `cell_instance` | `Instances.lean` | The plain relations can be met together: on a toy body, one group spends an older note with a 2-of-2 approval, under a stand-in signature check. |

Theorems A, B and D, and the linked list of Theorem C, are proved in `RecursiveGate/` of [the shared library](../../shared/recursive-ledger). `PlainWords/EndTheorems.lean` lists them and prints their axioms.

The circuit files are variables. The theorems about them assume that the mechanical check `recAll` (or a part of it) returns true at `testCfg`, and `absent` and `rare` also assume `svOk`. The proof parameters are those of the 81 kB variant (`shpBuilt`). The ledger's parameters `testCfg` are the specification's values for that variant, with the constants of a test network. `Loc` is the extraction hypothesis, for a given log of real hash calls. The bounds for an ideal cipher count classical queries, and do not imply `Loc`.

The Lean names differ from the page's in a few places.

| In Lean | On the page |
|---|---|
| cell | group of four actions |
| row | constraint |
| file (of an epoch) | epoch tree |
| root (of a header) | output |
| trap | simulation trapdoor |
| pool form, block form | mergeable proof, block proof |

## Running the checks

The programs in `tools` read a folder that [the prover's `circuits.sh`](../../../code/shared/recursive-proof/) writes, and run as compiled code (`python3 build.py --exe FILE DIR`). They and the advice are outside the theorems.

| Program | What it does |
|---|---|
| `Check.lean` | Loads the files and the advice, and evaluates `recAll` and `svOk`. `SettingIsTest.lean` shows that its parameters are `testCfg`, and `CheckFirst.lean` evaluates `fstOk`, the further check behind `firstH` |
| `ExportParts.lean` | Writes out the statements that the checks look for, which the prover compiles into the circuits' relations |
| `Node.lean`, `LedgerTest.lean` | The verifier on bytes and the validator of `rec_chainP`, for comparison with the Rust ones; the relations on given witnesses |
| `CheckObjects.lean`, `WideProof.lean`, `InnerColumns.lean` | Run Lean's verifiers and relations on the prover's outputs |
| `ToProg.lean` | Finds shared subterms by their addresses, in unsafe code; the checks compare its result with the statement |
| `RunChain.lean` | Builds the advice for the test of `chain_safe` from the provers' files, and evaluates it. `RowIsTest.lean` shows that its row of the table of branches is that of `mixAll_test` |
| `Mutants.lean` | Plants faults in the files, and counts the refusals |

[The outputs](../../../code/systems/recursive-machine-checks/) are with the other runs.
