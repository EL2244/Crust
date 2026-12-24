# Lean for the sealed-cell design

These files model the ledger of [the sealed-cell design](../../../notes/systems/sealed-cell-design.md) on 64-bit words, and prove it safe given witnesses. The hash, the commitment's linear map, the nullifier's mask, the signature check, the sighash and the digests $m_k$ are arbitrary functions. Section B.9 of that page matches the theorems to its text.

Every statement is deterministic, and concerns one run in which each accepted proof comes with its witness. A set `Q` holds the hash inputs that the run evaluates. The main hypothesis, `Inj`, says that no two inputs in `Q` collide under one key, and that none hashes to zero under the key for facts or the key for the simulation trapdoor. Probability, extraction and privacy are outside the model.

The theorems about approvals also assume `Honest`: a key that has not leaked verifies only on messages that its device signed, in a recorded approval or an attestation, and the digests that devices and the validator compute do not collide. Since every message has some valid signature, `Honest` and every conclusion below that speaks of valid signatures are meant for the *cut check*, the signature check cut down to the signatures that occur in the run. Under the full check `Honest` fails on the chain below (`Chain.not_honest`), and such a conclusion holds whether or not anyone signed. A run under the cut check is also a run under the full one (`Reach.mono`), and the checkers for the authority circuits give their conclusions under the cut check.

The names below are in the namespace `SealedCell`. All but `inflation`, `once` and `can_spend` assume `Inj`.

| Theorem | File | What it says |
| --- | --- | --- |
| `supply` | `ExactSupply.lean` | No nullifier is filed twice, the leaves are distinct, each has one worth (`Worth`, `Worth.eq`), and the shielded pool equals the worth of the unspent leaves, whatever is accepted as an authority proof. |
| `inflation` | `Variants.lean` | The event form: openings of unspent leaves worth more than the pool give a collision or a zero among the evaluated inputs. |
| `main` | `ExactSupply.lean` | In addition, when authority proofs have witnesses, each accepted transaction lies in its window, its cells split into masks, and the policy of each note that it spends has valid signatures at `t` distinct leaves of its key tree, on the message made from its mask and some $m_k$, computed from the transaction's sighash and this chain's pinned block of class $k$. |
| `no_theft` | `EndToEnd.lean` | If an account has fewer than `t` leaked keys, each of its filed nullifiers has an honest member's approval of the transaction that filed it, on a mask that holds its cell and on this chain's pinned block. |
| `cost` | `MaskBinding.lean` | Take an approval of an accepted transaction, on this chain's pinned block, that passes the device's checks at the branch's fee unit. In values on the chain, it costs at most the named payments, its share of the fee and the cap on a bump. Every output on the screen becomes a leaf. |
| `spent_shown` | `EndToEnd.lean` | What a transaction spends under such an account's policy is the sum of the inputs that recorded approvals show for it, at most one for each mask. It applies `loss_acct`, which takes any approvals of this transaction that pass the device's checks, one for each mask that holds the policy's notes. |
| `no_gain` | `Device.lean` | If the approvals pass the device's checks at the branch's fee unit, the cells outside the approved masks pay at least their own share. |
| `once` | `EndToEnd.lean` | Accepted transactions share no nullifier, so a body runs once. This is the rule on nullifiers, carried along the chain. |
| `attest` | `EndToEnd.lean` | In a payer or address proof that verifies, the policy of each input has valid signatures at `t` distinct leaves. |
| `can_spend` | `Liveness.lean` | An unspent note that is worth the fee and lies under the root of a valid height $h$ whose window is open, a new dummy of the same policy and valid signatures of `t` distinct members give a one-cell transaction that the ledger accepts. The prover is written out, and uses only the hash inputs that it lists. |
| `supplyB`, `coverB`, `no_theftB`, `costB` | `Branch.lean` | The results on supply, signatures, theft and cost survive changes of consensus rules that keep the hash, the linear map and the nullifier's mask, where each transaction is mined in the branch of its height $h$. |

**Changes of branch.** Outside the last row, a chain has one set of rules, and so one depth of the note tree. In that row `Honest` is assumed for each transaction under the rules of its branch, and digests signed for other branches count with the attestations. The model also lets the offsets of the pinned blocks and the expansion of a gate's seed change, which the specification fixes. Each branch has one signature algorithm, so a branch that accepts two is not covered. There is no such form of `inflation`, `once`, `can_spend`, `Reach.mono` or `cap` (in `MaskBinding.lean`), which says that issuance bounds the pool while the transparent balance is not negative.

**An instance.** `Blake3Chain.lean` shows that the hypotheses hold together on real BLAKE3, with the test network's keys, linear map, tree depth of 48 and pinned blocks. Its chain has two mints, 8,202 further blocks, and a sealed joint transaction with a fee bump. The kernel hashes every input in `Q`, which also holds those of the attacks below, and finds no collision (`Chain.inj`). The theorems `Chain.ex`, `ex_theft`, `ex_cost`, `ex_attest`, `exB` and `ex_theftB` give the hypotheses of `main`, `no_theft`, `cost`, `attest` and the branch theorems under cut checks, and `ex_spend` applies `can_spend`. In `exB` and `ex_theftB` the tree grows deeper between the mints and the payment with every other rule unchanged, and the first branch has no shielded spend. The signature is Merkle's one-time scheme over BLAKE3, in place of the design's own, and keyed BLAKE3 stands for BLAKE2b and SHAKE256 outside the circuits. The file takes about two minutes and 5 GB of memory to check. `ToyExample.lean` has the same payment on a toy hash, for [the flat authority proof](../../signing/flat-authority-proof).

`KernelBlake3.lean` makes this possible. It computes BLAKE3 on natural numbers, proves the result equal to the model's hash (`Fast.env_eq`), and compares that hash with three outputs of the reference library (`Fast.vectors`). The model's hash is BLAKE3 on inputs of at most 1,024 bytes, which covers those of P and Au (`s_P`, `s_au`).

**Broken variants lose.** `Variants.lean` leaves out one rule at a time. Without the membership test, the range of outputs, the balance or the test that a nullifier is new, one more transaction on the chain above, before or after its payment, makes notes worth more than the pool (`Chain.needs`). These four take any authority proof, as `supply` does. If P does not open the policy commitment, one account spends the other's note on its own signature, with no approval (`Chain.needs_tie`). No collision is used.

**The check matters.** The root of the payment's authority proof is an object of the model both under the full check and under a check that reads no signature. It is none under a check that accepts only the second account's signatures (`Chain.needs_sig`).

In the sources, a *press* is an approval, a *row* is a signature check, a *pin* is a pinned block, and a *ref* is an account named to the device. The files named so far are in `SealedCellSteps/`. They import `AuthSoundness.lean` and the cell relation from [`shared/recursive-ledger`](../../shared/recursive-ledger). That folder has a `SealedCellSteps.lean` of its own, for the other designs that it models, which puts the value last in the input of a note's commitment. [The build](../../build.py) looks in this folder first, so the theorems here, and `AuthSoundness.lean` under them, use this folder's module, whose order is that of A.2.

## Checkers for the circuits

`CircuitCheck/` links the relations to the prototype's constraints, with the tools of [the cell design's folder](../cell-design). A checker looks up the constraints that it expects in a circuit's matrices. Each theorem in `Soundness.lean` has two hypotheses: the checker accepts, and an assignment satisfies the constraints, with a hash call's constraints taken from Lean's copy of them. Its conclusion is about values that a fixed function reads off the assignment. The names are in `SealedCell.Check`.

Every theorem gives `FrameOk`: the public words are $\mathrm{St}$ of the id, the rank, the registry's digest, the root and the accumulator; the rank and the children's ids and ranks fit the registry; the root is the application's output, unless the circuit has the simulation trapdoor and the witness holds a preimage of zero; and a program for the children's verifiers, Bind, the pads and the fold accepts (`Table.lean`). No theorem says that this program is the verifier and fold of the page.

`Instances.lean` meets the conclusion of `value_sound` on the two cells of the chain above, each as a child that a first-level step admits (`value_instance`). `ValueInstance.lean` meets its two hypotheses together on a toy circuit for P, with a note tree of depth 1, a small linear map and 64 BLAKE3 calls: in the kernel, the checker accepts the circuit and an assignment that spends a note worth 100, without the trapdoor, satisfies it (`Toy.value_met`). The file takes about six minutes and 13 GB of memory to check. For the exported P at depth 48, an assignment built on the prototype's inputs is shown below (`Built.value_met`). The other theorems lack such an instance; for a step with children or with a signature check, no satisfying assignment is shown.

| Theorem | The application's output |
|-|-|
| `value_sound` | The fact of a cell that meets the relation of P |
| `au0_sound`, `au_sound`, `join_sound`, `arr_sound` | An authority object of the model, if the children's roots are, under every signature check that accepts those signatures on the assignment that meet the constraints (`Sg.Kept`). For Au0 and Au, the relation of the step also holds on the assignment's values, unless Au0's output is zero |
| `tower_sound` | A root whose facts all have witnesses in the model's sense (`Tw`, in `Tower.lean`), if the children's roots do, whatever set of roots the slots for Au admit. Under `Inj`, each fact of P that the run opens below such a root has a witness (`Tw.sound`, `Tr.inv_sn`, `Tr.inv_d`) |
| `flat_sound`, `region_sound` | The output of [a flat authority proof](../../signing/flat-authority-proof), on 1 to 16 preimage-proof signatures, or on the words of one to four checks in an ML-DSA region |

The witnesses of P and of the tower do not depend on the signature check (`ObjP.mono`, `Tw.mono`). The signature check is a given set of constraints, and the constraints inside a region are not read. `Run.lean` applies the checkers as compiled code, which trusts the compiler and the exporter. The scripts and outputs are in the folders `circuit-checks` of [this design](../../../code/systems/sealed-cell-design/circuit-checks) and of [the standard-parts design](../../../code/systems/standard-parts-design/circuit-checks).

## Checks run in the kernel

For the smaller circuits the kernel itself runs the checkers, so no check is left as a hypothesis. `BuiltCircuits/Data` holds the prototypes' circuits as numbers, which [`lean-data.sh`](../../../code/systems/sealed-cell-design/circuit-checks/lean-data.sh) re-exports and compares. The export and that comparison stay trusted. The names are in `SealedCell.Check.Built`.

| Theorem | File in `BuiltCircuits/` | Circuits | Conclusion |
|-|-|-|-|
| `value_built` | `Value.lean` | P of this design and of the standard-parts design, at depths 48 and 57 | `checkP` accepts, and that of `value_sound` |
| `value_met` | `Assignment/Met.lean` | P of this design at depth 48 | An assignment whose inputs to the hash calls come from the prototype satisfies it, and the values read from it are those of a payment that spends two notes |
| `signature_hash` | `Signature.lean` | The constraints that tie a signature check's hash calls together | That of `ap_hash` |
| `au0_built`, `flat_built` | `Authority.lean` | Au0; A4, A8 and A16 | Those of `au0_sound` and `flat_sound` |
| `cell_built` | `Cells.lean` | The cell design's two cells, in the standard mode | That of `cell_hash_sound` |
| `clearing_built` | `Clearing.lean` | The first slot of the cell design's merge with clearing, in the standard mode | `checkX` accepts, and that of `clearing_sound` |

P is stored in full. For the signature's hashing and for clearing, the data are the constraints that the checkers read. None of the theorems says that every constraint is read.

Au0, the flat proofs and the cells hold copies of the signature check. Their data are the constraints around the copies and the place of each copy, and the theorems hold for any further constraints of the check (`rest`) that the assignment satisfies in every copy. The kernel runs a copy of the checker's text in which the step that looks up a copy's constraints is replaced. The conclusion is about the values that this run reads off the assignment. No theorem says that `checkAu0`, `checkFlat` or `Cell.check` accepts. The command `abstract_steps` of the cell design's `KernelRun/Lookup.lean` makes these copies of the text, which the kernel checks like any other definition.

Compiled programs select the constraints to store (`Around.lean`, and `CheckRun/AroundCells.lean` in the cell design's folder). Another, `Same.lean` with the cell design's `CheckRun/Stored.lean`, tests that they are among the exported ones and that each copy has all constraints of the check. It is trusted along with the exporter. `Refused.lean` contains two faulty circuits that the kernel's runs refuse. A satisfying assignment is shown in the kernel for P at depth 48 only; one is also tested for the cells and the clearing step, in the standard mode.

`Authority.lean` needs roughly eight minutes and 15 GB of memory to check, and each other file under two minutes and 8 GB. The circuits that verify proofs, and A of the standard-parts design, pass only in compiled runs.

Packed trees and products in GF($2^{64}$) recurse on a count, and `SealedCellSteps/StepBounds.lean` shows that it is enough (`pack_count`, `mul_count`).
