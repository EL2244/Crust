# Lean for the one-proof design: tests on the prototype's formats, and instances

The theorems that [the one-proof design](../../../notes/systems/one-proof-design.md) cites are in [`shared/recursive-ledger`](../../shared/recursive-ledger). Those on round errors and hiding hold for any program and any levels that meet listed conditions. This folder tests the conditions on the files that [the prototype](../../../code/systems/one-proof-design/steps) compiles, gives toy instances of the theorems on the ledger, and shows where the prototype's layout differs from the model's. The names are in the namespace `OneProof`.

## Tests on the formats

`FormatChecks.lean` reads a format from its record and its program file, and proves what the tests imply.

| Theorem | If the tests pass |
|-|-|
| `Step.plain` | An unmasked step meets the hypotheses of `safeQ`, with four extra bits of grinding, so that each round errs with probability at most $2^{-132}$ |
| `Step.masked` | The block proof meets those of `safeMX` in the same way, and the conclusion of `hides` holds for it |
| `Batch.safe` | Each round of a batch errs with probability at most $2^{-132}$, and each slot then holds true calls of Keccak-f that meet the rows of the wallet verifier's program on its item |

`Run.lean` runs the tests as compiled code, so it trusts the compiler. It finds the certificates of the levels and the places of the pads by searches that need no trust. It also recomputes each step's digest from the record and the program, and compares it with the digest that the step's verifier holds. [`lean.sh`](../../../code/systems/one-proof-design/steps/lean.sh) has the command, and [`lean.out`](../../../code/systems/one-proof-design/steps/lean.out) the result. Every format passes except the cover. Its certificates pass, but `safeQ` needs codes whose length is a power of two, and the cover's first code has length $48\cdot 2^{17}$. Nine altered formats and programs fail.

The tests of levels, which bound the error of each spot check, read only four fields of a format and also run in the kernel. `LevelTable.lean` lists these fields for the prototype's formats other than the cover, with a certificate per level, and `Levels.lean` evaluates the tests on the list (`shapes_pass`, `masked_passes`). So a format whose fields are listed passes them (`listed_ok`, `Step.levels_listed`, `Step.levelsM_listed`). `Run.lean` says whether each format is listed, and prints the list.

The tests neither read the wallet proof's circuit nor show that a program runs its child's verifier, or that Lean's verifiers are those of the prototype's code.

## Instances

`JudgeInstance.lean` shows that the hypotheses of `judge_end_bound` can hold together (`Toy.hyp`, `Toy.small`). Its registry has a step that lists one leaf, a cut and a top, with the model's layout of BLAKE3 calls. It is a toy: its link tests each step's rule directly on the calls that the handle lists, and no run that ends in an accepted payment is built. `RegistryInstance.lean` shows that this registry meets the conditions that `axK` and `mean_step` put on a registry, and applies the second to a step that lists one payment's cell.

`AcceptedChainInstance.lean` meets all hypotheses of `fit_anchored` on a chain with one payment, whose cell rests on an accepted cut, list and leaf (`Paid.paid`, `Paid.witnessed`). It is a toy too: the cipher and the signature check are toys, and each verifier takes its statement in clear, draws no coin and tests its rule on one fixed list of calls.

`JudgeGates.lean` shows, for any judge of `judge_end_bound`, that the BLAKE3 gates of a tagged vector carry the outputs of the ideal cipher (`tagged_ideal`). The round errors in the table above are for circuits that prove calls of the real hashes, so they do not discharge those that `judge_end_bound` assumes. No file joins them to those of `fit_anchored` either.

## Differences of layout

`CloseLayout.lean` has two of the differences between these registries and the prototype's close. Where hashes do not collide, a digest of bits and then a list's digest is the model's cut only if the list's digest begins with the first 128 of those bits (`Layout.cut_order`), and the inputs that the prototype hashes for a product over 4, 16 or 32 children, or for a block, are too short for the model's product (`Layout.product_short`). `Layout.met` satisfies the hypotheses of both.

`LeafLayout.lean` does the same for a cell, where hashes do not collide and no fact or trapdoor hashes to zero. In an item with the short field first, as the prototype and the rules hash it, the model reads half of each digest as the fact (`Layout.item_order`). So the item is not the model's unless these halves are the digest of an evaluated fact (`Layout.item_fails`, with the instance `Layout.item_met`). The prototype's fact is the model's only if the anchor begins with two zero words (`Layout.fact_order`), and its note only if the address has a zero word (`Layout.note_order`).
