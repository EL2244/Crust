# Lean for the logged ledger's assumptions

These files accompany Part 2 of [What the logged ledger's theorems assume, and how much of them Lean checks](../../../notes/systems/logged-design-premises.md). They import [the main development](../logged-ledger-theorems), which holds the bounds of Theorem A-L. Timing stays as it was at genesis, except in `Checks`, `Witness/Schedules.lean` and `Premises/CanonBranches.lean`.

| Result | What Lean proves | Names |
| --- | --- | --- |
| Theorem D-L | The collision finders win only with data that the decoders read from the runs, or with one fixed default, and any solver decodes the same witness | `LoggedLedger.dev_reads`, `LoggedLedger.col_reads`, `LoggedLedger.wide_reads`, `LoggedLedger.Game.head_reads`, `LoggedLedger.Kit.Built.dec_any` |
| Theorem T-L | A bound on theft without merge proofs, given bounds on three finders and on (Sc), up to three gaps left as symbols | `LoggedLedger.Frame.thief_bytes` |
| Theorem A-L(a), decoders fixed | The bounds for block proofs read from their cells, witnesses read by fixed forms of degree at most 4, and slices parsed from the word | `LoggedLedger.sealed_read`, `LoggedLedger.stage1_read`, `LoggedLedger.WideNodeRig.Rig.both_read` |
| Lemma G-L | The number of guesses for victims chosen adaptively | `WitnessLedger.Par.View.guess` |
| Theorem F-L | If devices write their own line only at a seat below the number of lines and test that the leaves increase, and honest members approve under the intended name only the intended $t$ and $N$, and only once each has confirmed the same roster digest at a seat of its own, they all stand in the roster so approved, and under the roster's own policy a spend needs $t-t'$ of them | `WitnessLedger.Par.Fnd.RunPress.founded`, `WitnessLedger.Par.Fnd.moves`, `WitnessLedger.Par.Fnd.change` |
| Theorem C-L | The supply, the ids and the ownership of transparent coins | `WitnessLedger.Par.Led.issued`, `WitnessLedger.Par.View.backed`, `WitnessLedger.Par.Pool.tr`, `WitnessLedger.Par.owned` |
| Theorem L-L | A wallet's trials pass on its payments (if Decaps is correct), its change and its mints | `WitnessLedger.Par.Wal.finds`, `WitnessLedger.Par.Wal.finds0`, `WitnessLedger.Par.Wal.findsM` |
| Theorem O-L | Paying once | `WitnessLedger.Par.once`, `WitnessLedger.Par.carried` |
| Theorem R-L | A restored wallet's sweep passes the modeled tests and, if its change and memo part 0 are built on the policy's keys, pays its owner the sum less the fee | `WitnessLedger.Par.sweep`, `WitnessLedger.Par.sweep_back` |

The last six have no probabilities. Their chains start empty, and collisions among listed calls, forgeries, theft and altered payments are excluded by hypothesis where needed.

The bounds hold for any sponge whose permutation the gates compute. `Marked.hB_turbo`, in `Checks/TurboShakeInstance.lean`, shows that TurboSHAKE256 of RFC 9861 in [note 000014](../../../../000014-standards) is one of them. `ReadForms.read_forms`, in `Checks/ReadForms.lean`, shows that forms of degree at most 4 give the four entries and the 19 siblings of a read of an epoch tree from the rows of its calls of Keccak-p[1600, 12]. In the group circuit these values have no fixed place but the inputs of calls; the input of a call is not affine in its first row (`input_not_affine`).

All instances of the hypotheses are toys:

- `GroupKit.paid_120`, in `PayingToy`, meets every hypothesis of the first stage's bound and, except with probability 2^-8, mines a payment. `MergedToy.paid_111`, in `MergedToy`, does the same for `both_tied`, with the payment under one merge proof of one slot, and `MergedToy.unsized_111` for `both_unsized`. In all three the witness is in the clear, the block proof tests each item by one public word, the hash is a toy function, and the log of approvals is empty. `Witness/MinedPremises.lean` shows that the second also meets the hypotheses of `both_mean` at one value of the constants (`mean_met`), and that some run of the first outputs an octet with a group present (`stage1_met`).
- `PaidCells.paid_read_120` and `MergedToy.OnCells.paid_read_111`, in `PaidCells`, mine such payments with the decoders fixed, except with probability 2^-8 and 2^-7: block proofs of one level are read from their cells, one toy sponge hashes throughout, and the witness comes through constant forms. `HashCheckShort.lean` and `HashCheckWide.lean` evaluate that sponge in the kernel, and need about 11 GB of memory each.
- `LoggedLedger.Read.read_met` meets the hypotheses with decoders fixed, and `Checks/RaidCases.lean` those on theft and on schedules. In `read_met` with merging, tops have types with climbs of 0, 2, 4 and 8 steps; the block proof accepts a top under a type with no climb and a head under a type with four names, on ports of four words. In all of these the parties are idle and V accepts no bundle.
- `LoggedLedger.toy_free` mines a spend of two groups, one under a merge proof and one shown in full, at toy sizes, although every first digest has two openings.
- `PaidTheft.spent_114` meets the hypotheses of `thief_bytes` and mines the spend of a named note under the device's approval. `PaidTheft.paid_114` mines a payment under an approval proof that the parties make. The limits are those of `paid_120`, with one request in the log. `Witness/BudgetPin.lean` pins the budget of queries. `Witness/LossPins.lean` restates what `stage1_tied` and `both_tied` count as a loss and as a query, and the rows behind their figures.
- `GroupKit.broke_120` and `PayingToy.theft_occurs`, in `Witness`, show that the events can occur: a program with no query brings about Sup on every table, and a payment with no logged approval is a theft. The first program knows a second opening of the minted note, at a higher value (`fake_cm`, `fake_sup`).

For the last six results, the instances and broken variants are in `Wallet` and `Witness`. Each instance states the hypotheses that it meets. `OnceHyp`, `SweepHyp` and `Owns` collect those of `once` (all but the wait), `sweep` and `owned`.

| Result | Instances | Broken variants |
| --- | --- | --- |
| G-L | `guess_met` | `guess_needs_apart`, `guess_exact` |
| F-L | `founded_met`, `two_rosters`, `Toy.named_met` | `two_rosters` (its second roster), `shared_seat`, `some_policy`, `own_policy`, `foreign_change` |
| C-L | `issued_met`, `backed_met`, `ids_met`, `pool_met`, `owned_met`, `signed_met` | `no_date`, `no_block_test`, `needs_pos`, `needs_one` |
| L-L | `finds_met`, `finds0_met`, `one0_met` | |
| O-L | `once_met`, `once_fork`, `once_at_size`; `kinds` for deposits and far plans | `not_once1`, `BlankRecord.needs_one` |
| R-L | `sweep_met`, `sweep_shared`, `kept_met` | |

Those in the namespace `MetInstances` use a hash that compresses to 61 bits. `finds_met` and `kept_met` hold for any hash, the variants on ids use none, and the others use an injective one. `one0_met` takes one trial twice. `Witness/Schedules.lean` has three schedules under the rules of Part 3, each at a point where one rule decides.

The sources use some names of their own. A *seal* is a block proof and a *closer* its prover, a *node* is a merge proof, a *sheaf* is an octet of groups, an *era* is an epoch, a *form* is a bundle, a `File` is a policy, a *place* is a seat, a *press* is a user's approval, and a *pair* is a collision.
