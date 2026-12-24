# The logged ledger in Lean

This folder models the ledger of [the logged design's theorems](../../../notes/systems/logged-ledger-theorems.md): its rules, its group, approval, merge and block proofs, and the extractor, against classical attackers with lazily sampled ideal oracles. [The list of assumptions](../../../notes/systems/logged-design-premises.md) compares the Lean statements with Theorem A clause by clause.

## Main statements

`Join/Statements.lean` lists them in the namespace `LoggedLedger.StatementIndex`.

| Subject | Statements |
| --- | --- |
| Supply integrity, double spends and altered payments | `both_tied`, `both_unsized`, `both_parsed`, `both_mean`, `sealed_tied`, `sealed_spec`, `spec_mean` |
| The same in the first stage | `stage1_tied`, `stage1_spec`, `stage1_mean` |
| The tied bounds, for an oracle that refuses more answers than grinding does | `both_refused`, `unsized_refused`, `sealed_refused`, `stage1_refused`, from `refused_same` |
| Theft, with the PRF and AES steps left as terms | `both_raid`, `raid_bytes` |
| Freezing, as far as the wallet's witnesses and the native rules and short of the proofs, as theft plus a term for repeated seeds and collisions | `raid_stuck`, `own_witness` |
| Pruning and upgrades | `pruning`, `pruning_trail`, `pruning_drops`, `branch_pruned`, `branch_spec`, `branch_theft`, `both_theft` |
| The merge proof and the tables of its slots | `wide_node_sound`, `lists_tabled`, `mixed_tabled` |
| The count behind the commitment's binding (Lemma 2) | `link_count`, an alias of `short_real` |
| The block proof's rounds, and its reader | `seal_steps`, `seal_gates`, `seal_entries`, `seal_reader`, `kappa_in_game` |
| The item types of heads, full items and tops | `seal_shape`, `seal_heads`, `seal_lows`, `seal_full`, `seal_tops` |

For pruning, `Witness/PruneMutants.lean` shows that the verdicts change if names, roots, frontiers or mints are dropped one block early (`names`, `roots`, `fronts`, `mints`). `Witness/SeamToy.lean` mines a spend across an upgrade that moves timing (`toy`, `run`), and shows that names and roots must be held back there (`seam_names`, `seam_roots`).

Knowledge for the approval proof is `LoggedLedger.ApprovalProof.Lay.knows`. The subfolder `one-oracle-approval`, which builds separately, restates that proof as an IOP with one oracle. In the namespace `LoggedLedger.ApprovalProof` it proves knowledge over uniform challenges (`Plan.iop_knows`), completeness (`Plan.iop_complete`) and simulation of the messages and opened columns for every fixed list of challenges (`Plan.iop_Z1`), for any hash and circuit, given a uniform tape.

## Hypotheses

The bounds assume that a group's constraints imply its clauses, that the approval proof's tables compute their maps, that block proofs run the stated protocol, that challenges are uniform, and that the collision finders succeed no more often than their work factors allow. Except for `both_unsized`, `unsized_refused`, `stage1_refused` and the first stage's three statements, they also assume at most 2^46 slots, groups, approval proofs and items. The premises of the bounds named `both_` can hold only at the [rows](#the-figures) for kits with merge proofs, and `sealed_tied` covers the other rows.

- **Time.** Lean counts queries, the links that they quote and reruns, each read as time T. It does not count calls of the hash, so T must also cover those of the validator and of the devices on logged requests, and 2^12 for each named opening.
- **The oracle.** `Spec` gives exactly uniform challenges, which no oracle on bytes can do. `Join/RefusedChallenges.lean` carries the tied bounds to an oracle `Loose`, which may refuse more, for block proofs whose format is `Blind` to the spare challenges. All other bounds are stated for `Spec`; `refused_same` applies to those on supply at one timing, and not to those on theft or across upgrades.
- **Decoders.** The bounds hold for any decoders of block proofs and witnesses, and the tied ones for any reader that is sound round by round. They bound the design only for decoders that read fixed cells, since one that ignored its input could hand a finder a collision. [The companion folder](../logged-design-premises) specializes them to decoders that read given cells, and read witnesses by given forms of degree at most 4 (`both_read`, `stage1_read`).
- **Instances.** Those in this folder have idle parties and statements of fee 0. The companion folder has the toys that mine a payment at 120 and 111 bits (`paid_120`, `paid_111`, `paid_read_120`, `paid_read_111`).

No definition under `stage1_tied`, `both_tied` or `both_unsized`, or under their forms with fixed decoders, has a bound on its steps. Each recursion on a number counts rounds, levels, reruns or bytes of a field.

## Witnesses

`Join/GamePins.lean` pins the games: each event can occur on a chain that passes the native rules, Sup with a surplus of one unit (`events`, `sup_one`), the budget counts every call (`costs_calls`), the oracle is a random function (`val_two`), and the rows have the figures below (`figures`).

`Witness/` and `fewer-rules/` test the statements against broken objects. The first four items concern `Fm.four`, through which the bounds go. It takes a chain that passes the native rules, has a witness for every group and shows no collision among the calls whose numbers fit their fields, and concludes that the chain has no inflation, double spend or altered payment, and no theft without a forged approval. On such a chain every leaf also has a path to the root, a step of the proof against freezing (`accepts_none`, `safe_none`).

- `RuleMutants.lean` removes one rule at a time from the ledger without upgrades. Each of 47 clauses has a toy chain that passes all the others and breaks one of these five properties (`needs`, and `Many.needs` in `ManyActions.lean` for the cap on actions, with 2^13 of them), while an honest chain passes every clause (`control`). Six of the chains use a number that loses its top at the width where the byte encoding loses it, and the others show no collision at all (`no_collision`). A clause with several parts is dropped as a unit, as are the byte format and the widths of a witness's fields. Three clauses recur in the byte format, which is dropped along with them. The bound on the fee is dropped with the bound on a group's w, which implies it (`Rel.fee1`).
- `BranchRuleMutants.lean` does the same across an upgrade that moves lag, life and depth. It has these 47 clauses and the four by which a bundle cites its anchor. Without the test of the branch or of the anchor's epoch a note is spent twice, and without the test of the height an output has no place in the tree (`needs`). The fourth exists for pruning and has no chain. Lean shows only that without it a bundle may cite a root that the validator has dropped, or holds at the old depth (`needs_alive`).
- `fewer-rules/`, which builds separately, proves `Fm.four` for both ledgers with eight further clauses deleted. They ask for two actions (one is enough for the proof), one name per group (the byte format repeats it), w below 2^51 (given the bound on the fee), an odd tm, a zero word on an unused port, mints listed inside the chain, a proof type with capacity for the anchor's epoch, and the tests left as a parameter. Capacity is what lets a circuit with a fixed number of reads satisfy the clause on reads. The folder holds copies of four files of each ledger, and `tools/fewer_rules.out` lists the lines that differ.
- The bounds on tm and on a mint's value and the device's tests have neither a chain nor such a proof. `Fm.four` reads them only to put calls in range, since it holds for any hash without collisions there, and no attack on the byte encoding without them was found. The ranges of named openings and policies and the format of logged requests are always kept.
- `TypedEmpty.lean` shows why the item types are named: a statement that some program and decoder exist is met by a program with no call (`typed_iff`), which no named type can have (`oracle_fails`).
- `Cheats.lean` has provers that pass once a test is dropped (`no_T2`, `no_c4`), shows that the approval proof's accepted views are no affine set (`test_not_affine`), and checks the merge proofs' first errors to one decimal (`first_errors`).
- `OpeningCalls.lean` counts what a named opening adds to the finders' lists: 2^10 names, and at most 2^12 calls in all (`opening_calls`, `branch_opening_calls`).
- `KeccakVector.lean` evaluates the rounds of the Keccak gates on the first test vector of RFC 9861.

## Instances

These files meet the hypotheses of the theorems at fixed sizes. All are toys. The kits among them have four types and the row of 111.1 bits, a group whose witness is one bit, and an approval circuit that is not tied to AES.

| File | What it meets |
| --- | --- |
| `Join/KitPartInstances.lean` | At j = 31, the premises of `node_four`, with a solution over four pairs of a group and its approval proof (`four_solved`), and of `drawn_named` (`drawn`). The approval's filling has honest tapes (`fill_tapes`), and zero words meet the rows of a pair's program (`laid_met`). |
| `Join/WideKitInstances.lean` | At j = 35, the premises of `both_tied`, `WideNodeRig.drawn_named` and `seal_tops` (`Fixed.tied_met`, `Fixed.named_met`, `Fixed.tops_met`, the last for tables with climbs of 0 to 8 steps and roots of depth 0). Each type accepts a body (`Fixed.passes`, by `Join/WideNodesProve.lean`); those of the group and the approval proof are zeros at chosen challenges. |
| `Join/NodeInstances.lean` | The premises of `node_one` at both sizes (`one_ok`, `one_okW`), of `mixed_tabled` (`mix_own`, `mix_low`) and of `seal_tops` at j = 31, for tables with climbs of 0 to 8 steps and roots of depth 0 (`tops_met`). |
| `Join/MixedKitInstance.lean` | The premises of `both_parsed` and `both_mean`, with merge proofs of both sizes in one kit and a block proof with no item type (`both_mixed`). A header at j = 35 takes a merge proof at j = 31 that passes Check (`mixed_nests`). |
| `Witness/RefusedMet.lean` | On an oracle of uniform bits, the premises of `both_refused` and `unsized_refused` (`refused_met`), and of `stage1_refused` and `sealed_refused` with no merge proof (`leaves_met`). The exact oracle of the first kit has no such instance (`exact_not_bits`). |
| `Witness/KitPartsMet.lean` | The parts of a kit (`kit_parts_met`, `slot_met`, `gated_met`). |
| `Witness/BranchKitMet.lean` | The premises of the bounds across upgrades, with a block proof that accepts a merge proof (`branch_met`). |
| `Witness/LaidApprovalMet.lean` | The premises of `Lay.hides`, `Lay.complete` and `Plan.hides` (`laid_met`). |
| `Witness/BlockProofAtSizes.lean` | A verifier built to each of the 105 entries over fields of 2^32 and 2^128 elements (`built_entries`), with accepted runs whose first oracle names a table (`built_names`). A plan on Keccak-p[1600, 12] has rows that one table meets and another breaks (`keccakPlan_steps`). |
| `Witness/FreezeInstances.lean` | On the seam toy, a group's relation (`rel_met`) and the premise of freezing: the job succeeds with distinct seeds and freezes with one (`succeeds`, `freezes`, `frz_applies`). |
| `MainLines/NodeOverLeafInstances.lean`, `Witness/MergeToyAtSizes.lean` | The hypotheses of the extractor's bound `main_theorem_form`, with a node over a leaf and injective hashes; the bound is at most 2^-115 (`main_met`, `toy_128`). |

## The figures

A numerical bound is a *row*: a number of bits, with the free parameters of the analysis that reach it. The scripts in `tools/` search for rows, and Lean's kernel checks each row that a theorem uses. `row_local.py` also tries figures that are out of reach, and marks those `False`.

In the capped reading the rows give Section 9's figures: 120.2 (`crows`), 114.2 (`trows`) and 111.1 (`srows`, merge proofs up to j = 35; 111.0 at j = 36). The first two come from the extractor of S9.2, which is made for chains with no merges. Theorem M's extractor on such chains gives 112.7 (`srows` again), against the page's 117.2, since in Lean it decodes approval proofs. In the full reading Lean's larger constant for clashes gives 123.9 and 116.3 against 124.0 and 116.4.

## Names

| In Lean | On the page |
| --- | --- |
| seal | block proof |
| node; a four | merge proof; one with four slots |
| sheaf | octet |
| era | epoch |
| `File` of keys | policy |
| press | approval |
| pair | a collision, or a group with its approval proof |
| coin | challenge |
| census | mechanical check of the circuits |
| digits | figures in bits |

The format and the hash calls are those defined in these files. The four-slot node has two layouts. The byte format's has the message lengths `ln4` of `Join/FourSlotNode.lean`. A simpler one on lists of symbols, in `Join/FourSlotCloses.lean`, serves the idle instances `all_met` and `seal_met`.
