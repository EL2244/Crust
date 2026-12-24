# Lean for the cell design: checking circuits against their relations

The theorems of [the cell design](../../../notes/systems/cell-design.md) need correct circuits, whose constraints express the stated relations. This folder has programs that check this, and proofs that they are sound. A checker looks up the constraints that it expects in a circuit's matrices. If it finds them all, every satisfying assignment meets the relation, over the real BLAKE3 compression, on values that a fixed function reads off the assignment.

## The checkers

Each theorem in the table assumes that the checker accepts the circuit and that an assignment satisfies the constraints. Those of a hash call are not looked up: the theorems take Lean's copy of them, which the runs below compare with the prototype's.

| Theorem | File | What follows |
|-|-|-|
| `cell_sound` | `CellSpec/CellSoundness.lean` | The cell relation of A.7, in the standard hash mode, with a given set of constraints in place of the signature verifier. The public input is the digest of the witnessed statement, unless the witness holds a preimage of the all-zero digest. That is the simulation trapdoor, for which nobody generates a secret |
| `ap_hash` | `CellSpec/FreshWordAlgebra.lean` | A signature check makes the 330 hash calls of the preimage-proof signature's verifier, as `HashHalf` lists them |
| `cell_hash_sound` | `CellSpec/CellWithSignature.lean` | The two together: both actions of a cell make those calls on their key and message |
| `clearing_sound` | `CellSpec/AbsenceNode.lean` | The clearing step of a merge circuit outputs its input digest, or the cleared digest of A.11 with an absence path under each nonzero root, for at most 68 shard digits |
| `merge_sound` | `Recursion/Merge.lean` | A merge tests its level and those of its children, opens their statements, applies the clearing step above to each statement that it verifies if it is a merge of cells with clearing, and exports a root over some of the children's leaves. A program for the verifiers and the accumulator accepts the words that the assignment supplies. No theorem says that this program is the verifier of A.8 |
| `check_sound` | `CircuitAlgebra/ProgramSoundness.lean` | A given program, in a language of twelve instructions, accepts the words that the assignment supplies. `NodePrograms.lean` writes the base prover's merges as such programs, and no theorem says that they are its verifier |

[The wide prover](../../../notes/short-proofs/wide-aggregation-level.md) has other constraints for one compression. In a hand-written model of them, `wide_sound` and `wide_high` give the two halves of BLAKE3's output, once the block's constant bit is set. The folder [`keyed-data`](keyed-data/README.md) has `cell_sound`, `clearing_sound` and `unode_sound`, for trie updates, in the mode of A.12, and the hashes under which `merge_sound` applies there.

## The cell relation

The relation is defined in [`CellRelation.lean`](../../shared/recursive-ledger/CellSpec/CellRelation.lean), with one field for each rule of A.7. The structure `Rel` has the range checks (`shape`), `start`, the two actions and the end (`fin`). `Step` has the rules S1, S2, O, A1 to A4 and B under these names, and `Accept` adds the public input. The network, the kind, the circuit's id and its one signature algorithm, the depth of the note tree, the words $\gamma_i$ and the signature verifier are parameters.

Further theorems draw consequences. Those that need the hash hold unless two inputs they name collide.

- `cells_run`: the links join all $m$ cells of a transaction, if they are numbered in order, state the count $m$ and share its public values, and each cell's outgoing link is the next one's incoming link, into one run. Such a run balances (`Run.balance`), and each of its actions lies in one range with a full quorum (`Run.quorum`, `Run.tile`). So for each action, an action of the run with its scope and policy holds a valid signature on the message for the sighash, under a key at a leaf of its key tree (`Run.signed`).
- `nf_lam` and `lam_fix`: a nullifier fixes its note leaf, and the leaf fixes the value, the policy and the nullifier.
- `member_leaf` and `key_leaf`: a path starts at a leaf of the tree, and fillers and empty slots have no opening (`filler_no_key`, `empty_no_leaf`).
- `HashHalf.binds`: the signature's transcript fixes the key and the message.
- `X_excludes`: an absence path under the root of a list shows that the nullifier is not in the list.
- `ins_R`: an insertion under the root of a list of nonzero keys gives the root of the extended list.

The BLAKE3 trees recurse on a count. `CellSpec/StepBounds.lean` shows that the number of chunks is enough (`tree_count`, `circuit_count`), and that the height 8 in the recursive verifier holds 256 chaining values (`parents_height`).

## Evidence that the statements are not empty

In the kernel, `Honest.accept` and `Honest.run` give witnesses on the real hashes for a transaction of two cells whose quorum crosses the link, for any parameters, keys and paths, and any verifier that accepts the two signatures and the filler. `KeyedHonest.lean` does the same for `Accept` in the keyed-data mode, with the note as the first child at each level of its path. The model of the wide block has a solution, which gives the published digest of the empty string (`wide_solution`). `HashVectors.lean` compares the keyed hash, its extended output and the derived keys with BLAKE3's reference values.

The kernel also runs the checkers on the prototype's circuits. In the standard mode they check the two cells, the hashing of the signature check and the first slot with clearing, and in the keyed-data mode they check [the cells and clearing](keyed-data/README.md). The theorems for the standard mode are in [the folder of the sealed-cell design](../sealed-cell-design/README.md#checks-run-in-the-kernel), whose BLAKE3 the kernel computes quickly. `KernelRun/` holds their tools: circuits encoded as numbers, and equal forms of the sort and lookups in the checkers.

Under `merge_sound` the kernel's instances are toys. `merge_frame` shows that a toy merge of two children meets the clauses of `merge_sound`'s conclusion other than the program's. `round_instance` shows that the checker for programs inside `merge_sound` accepts a toy circuit with a satisfying assignment, for one sumcheck round whose challenge is a BLAKE3 call. No circuit that the checker of `merge_sound` or of `unode_sound` accepts is shown to have a satisfying assignment.

The rest is tested by compiled programs in `CheckRun`, which trust the compiler and the exporter, and which [`circuit-checks`](../../../code/systems/cell-design/circuit-checks/) runs. `Run.lean` applies the checkers to the prototypes' circuits, and to circuits with one check deleted. `Assignment.lean` takes honest assignments for both cell circuits, the first slot of a wide merge with clearing and a merge of the base prover, and finds that they satisfy the constraints as Lean reads them, and that the extracted values meet the relations. For the cells these include `HashHalf`, which has no witness in the kernel. `Assignment.lean` also compares the model of the wide block with the prover's matrices on random blocks.

Nothing here covers the signature's algebra or extraction through recursion, and no theorem says that every witness extends to a satisfying assignment.

The checker for trie updates and the ledger on real digests are in [the folder for static nullifiers](../../sets/static-nullifier-exclusion/README.md), and the symbolic ledger and wallet models are in [the folder for the scanning wallet](../../wallets/scan-stateless-wallet/README.md). In the sources, a *row* is a constraint, a *signature row* is a signature check, and `X` is the page's Absent.
