# Lean for the terminal block proof

These files go with [a short hash-based block proof that proves its openings](../../../notes/short-proofs/recursive-backend-block-proof.md). They prove soundness of single layers against classical attackers, at shapes with a numerical certificate, and contain an executable verifier. The results are separate, and are not composed into a theorem about a whole proof. Hiding is not treated.

Identifiers use the words of [the code](../../../code/short-proofs/recursive-backend-block-proof): `node` for the program layer, `row` for a constraint, `client` for a copy of a program, `image` for the circuit files and `coin` for a challenge.

The rounds of Lemma 2, the opening of Theorem 3 and other parts that several proofs share are in [flat-wallet-proof](../flat-wallet-proof), which this folder imports.

## The program layer

These theorems treat a layer as an interactive oracle proof, with uniform challenges and all messages sent. They take the front or its layout as a hypothesis, and none is instantiated at a measured program. Those that bound an error also take `s.Closed`, the soundness of the commitment at the shape `s`, which `Sh.closed` of the imported folder derives from numerical conditions on the shape (`Sh.ok`) and the conclusion of the page's test at its sizes. A numerical certificate gives that conclusion. They assume as well that the verifier's grinding thresholds are at most those in the table of each level's shape, and that these thresholds bring every round error of the front to at most 2^-132.

| Theorem | File | What it says |
|-|-|-|
| `blake3_gates` | `NodePrograms/BlakeAdderRows.lean` | A block whose 336 adders hold, and whose IV, counter, length and flag words are the verifier's constants, is a BLAKE3 call |
| `Lay.sat` | `NodePrograms/SingleClientGrid.lean` | The grid's relation gives the program's constraints and true calls |
| `Lay3.sat` | `NodePrograms/MultiClientAdderGrid.lean` | The same, with three-operand adders and several copies |
| `K3.three_adder_reduce` | `ThreeOperandAdderLayer.lean` | The three-operand front is sound, and is complete when the mask's term is zero |
| `K_prog` | `NodePrograms/ClosedProgramLayer.lean` | At a closed shape, a layer on a program has error 2^-132 per move |
| `three_adder_tree`, `twoLevel_prog` | `NodePrograms/MultiClientClosedLayer.lean` | The same round error with three-operand adders, in one level and in two |
| `twoLevel_top` | `NodePrograms/TwoLevelSoundness.lean` | The round errors of Theorem 3′, for an abstract linear code in which the encoding of a nonzero row vanishes at fewer than `k` points of the field (`k` is the first level's row length), any sound front, a closed second level and a first level that meets `JS.ok`. The first level's field has 2^128 elements, its code is read at distinct points, and its `kap` equals the second level's L·D. The first level's array is shown to exist, and is not decoded |

Lean's kernel checks the certificates for three program layers (`ProgramLayerCertificates.lean`) and for two last layers (`TowerLayerCertificate.lean` and `RecursiveLayerCertificate.lean`). It checks `JS.ok` as well, on the 17 two-level shapes in the code folder (`NodePrograms/JohnsonParameterRows.lean`).

`NodePrograms/LayoutInstances.lean` and `ProgramInstances.lean` give instances of the hypotheses.

- `lay3` and `lay1` are the two kinds of layout, for a program of one call and one constraint. `sat_P1` and `witness_P1` give words with a true BLAKE3 call that satisfy it exactly when the constraint holds.
- `levels_fit` concerns the two levels of the program layer in `shapes/tower-fast-512.txt`. The first meets `JS.ok`, the second meets `Sh.ok` and is closed, and the first level's parameter `kap` equals the second level's L·D, as `twoLevel_prog` requires.
- `Apart.thr` and `shapes_apart` show that at each of the three program layers a single function takes precisely the thresholds the tables list and those the verifier sets in the front of the compiled program, so that rounds of error 0 are not ground.
- `level_objects` shows that the fields, the domain and the points over which `s.Closed` ranges exist at the second level's sizes.

## Checkers on programs

Each of these theorems says that a program which passes a Boolean test has the intended meaning. The test's outcome is a hypothesis, and the parsers that read a program are not proved correct.

| Theorem | File in `NodePrograms` | What a witness of the program gives |
|-|-|-|
| `seal_circuit_import` | `ProgramSoundness.lean` | An assignment of the seal's circuit, as in Lemma 15(a) |
| `suffix_sat` | `SealSuffixRows.lean` | A passing run of the suffix rounds, against the values of the tables that the verifier puts on the public words |
| `sub_ok` | `SubprogramClient.lean` | An assignment that meets a given client program's constraints, with true calls |
| `client_list` | `ListLiftSlots.lean` | Words that form a slot for every entry of the list, from witnesses of all the copies that together meet the parity constraints |
| `client_slots` | `ClientSlotLink.lean` | Both together: the slots are those of the client's statement. This needs the test `link`, and a `#guard` in the file shows an empty program that passes `sub` without it |

All hypotheses of `sub_ok` hold together for the program of one call above (`sub_ok_P1`). `NodePrograms/Tests/CompiledPrograms.lean` finds hints and runs three tests as compiled code, with the output in [`lean-programs.out`](../../../code/short-proofs/recursive-backend-block-proof/lean-programs.out). The tests `implies` and `suffix` of the first two theorems pass on the cycle's program and on the recursive design's, with one hint `D` for the seal's words in both. The test `lift` of `client_list` passes on the tower's programs for 512 and 12,288 payments. With the same hints, each test fails when one of a few constraints that it reads is removed. Because the tests `sub` and `link` are not run on a compiled program, nothing here shows that the tower's program satisfies all hypotheses of `client_slots`.

Theorem 13(b) also needs the client's constraints to imply the batch check. That is `clientL` in [`shared/recursive-ledger`](../../shared/recursive-ledger), for a program that passes the test `checkL` and whose child verifier serves one registered format, and it is not joined to these theorems.

## The executable verifier

`Verifier/` is a verifier on bytes, whose entry point is `check` in `ProofChecker.lean`. It loads the tower's and the cycle's programs, and has no loader for the merged form. Its loops have fixed bounds, and it rejects when one runs out: for example, it makes at most 9,999 tries to draw distinct positions.

`Verifier/ProofLayers/` proves its last layer sound when that layer's part of BLAKE2b is a random function from points (a tag, a chain value and data) to cells, a cell being all the outputs that a point can give. The other parts, on which the hidden layers run, are any fixed function `H`. Take a closed shape that meets `Sh.ok` (`clsB` tests whether a statement's last layer has it), and a class of lists in which none is a proper prefix of another with the same number of whole 32-byte words (`Sep`). By `fin_step`, from an accepted run whose list is in the class and whose last layer has that shape, the extractor reads out of the log of queries true Keccak calls that satisfy the generated system, except with probability Q(2^-132 + 3p) + 2Q²p, for Q queries, the verifier's included, and p = 2^-256. The statement is written out at `Fits.fin_rom` in `RandomOracleChain.lean`. `tower_step` and `recursive_step` are its instances at the two certified shapes, and `towerLast_cls` gives a statement whose last layer has the first. They prove `Sep`, for lists of whole words (`sep32`) and for lists that pass the cycle's length test (`sepBundles`). The verifier's hidden layers and its completeness are not proved.

Some short results help to read that statement. What `check` accepts, the run `fin` of the theorem accepts (`check_fin`), and one function for all of BLAKE2b splits into the random part and the rest (`fin_join`). What the extractor reads is fixed by the transcript (`body_det`).

The conclusion `Goal` gives a solution of the system (`Goal.sat`); its clause on calls applies to every state (`lanes_ex`). Existence of a solution is weak evidence, since the hidden layers hand over systems with many more free bits than equations and digest bits, and such systems can be expected to have solutions regardless of the statement. The substance of `Goal` is its clause `Got`, which reads the solution from the committed columns. It requires `a` of them in the logged table (`Goal.slots`), 708 at one shape and 395 at the other, and fails on a table holding only the 8 or 7 columns that a run opens (`Goal.few`). It also fails on the system 0 = 1 (`Goal.not`), which no hidden layer hands over.

The step from random blocks to random cells is not in Lean. Since a cell's further outputs are BLAKE2b of blocks whose tag includes the output's number, two cells can share a block (`cells_overlap`), and independence of all cells does not follow from a random function on blocks. The last layer's code shows that it reads nothing beyond further outputs at its draws and the first output at calls of other kinds. Such outputs (`reads_tg`) correspond one to one to blocks (`blk_inj`, `blk_onto`), so a query for a block counts as one query for a cell.

`Verifier/Tests/` tests what is not proved. `HashesAndShapes.lean` evaluates BLAKE2b, BLAKE3 and the oracle's cells on reference values, and the shape tests on two shipped shapes. `CheckRun.lean` runs `check` on a proof made by the prototype. `ToyProgramRun.lean` runs the layers on the two proofs in `vectors/`, for a program of four calls under shapes of full strength, one of them with a hidden Keccak layer and a sorted tree. Both read standard input, which [`lean-input.sh`](../../../code/short-proofs/recursive-backend-block-proof/lean-input.sh) writes, and their output is in [`lean-input.out`](../../../code/short-proofs/recursive-backend-block-proof/lean-input.out). The loader for the cycle's programs is not covered.
