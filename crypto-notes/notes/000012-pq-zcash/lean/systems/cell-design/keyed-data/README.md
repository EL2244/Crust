# Lean for the keyed-data mode of the cell design

These files check the circuits of the keyed-data mode (A.12 of [the cell design](../../../../notes/systems/cell-design.md)), as [the folder above](../README.md) does for the standard mode. `CellRelation.lean`, `CellSpend.lean` and `CellSoundness.lean` replace the modules of these names that the standard mode uses, of which the first is in [`shared/recursive-ledger`](../../../shared/recursive-ledger/CellSpec/CellRelation.lean). The other modules are shared. Each theorem assumes that the checker accepts the circuit and that an assignment satisfies the constraints.

| Theorem | File | What follows |
|-|-|-|
| `Cell.cell_sound` | `CellSpec/CellSoundness.lean` | The cell relation with plain hashes, a ternary note tree and a chained statement, with a given set of constraints in place of the signature verifier |
| `KeyedTrie.clearing_sound` | `CellSpec/KeyedAbsence.lean` | The clearing step outputs its input digest, or the cleared digest with an absence path under each nonzero root, for at most 68 shard digits |
| `Keyed.unode_sound` | `CellSpec/KeyedUpdate.lean` | Each leaf of an update circuit is the digest of a run of insertions, up to a collision with an all-empty node. A step fixes its new root only if no zero precedes a key in the opened leaf |
| `Recursion.merge_sound` | `CellSpec/KeyedMerge.lean` | The theorem of `Recursion/Merge.lean`, for this mode's hashes |

For the prototype's two cells and the first slot with clearing, the kernel runs the checkers on stored constraints (`Cell.Built.cell_built`, `Cell.Built.clearing_built`, in `BuiltCircuits/`), [as in the standard mode](../../sealed-cell-design/README.md#checks-run-in-the-kernel) and with the limits stated there. Here all constraints of the signature check are a variable, and no assignment is shown or tested for these circuits. `CheckRun/KeyedAround.lean` selects the constraints. `BuiltCircuits/KeyedSame.lean`, which is trusted with the exporter, compares them with the export. `CheckRun/KeyedRun.lean` runs the checkers as compiled code, with their outputs held in [`circuit-checks`](../../../../code/systems/cell-design/circuit-checks/).

`KeyedHonest.lean` gives the cell relation witnesses on the real hashes, for two cells whose quorum crosses the link. No circuit that the checker of `unode_sound` or of `merge_sound` accepts is shown to have a satisfying assignment. No theorem here covers the hashing of this mode's signature check, or leads from these relations to the ledger.
