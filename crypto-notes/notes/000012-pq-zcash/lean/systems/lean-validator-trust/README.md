# A validator in Lean, with its safety theorem

This folder holds a validator, a signing device and a payer for the first stage of the logged design, as Lean code that runs on bytes. [The accompanying page](../../../notes/systems/lean-validator-trust.md) explains the game, the bounds and their limits.

The main theorem is `ByteValidator.joined : Joined theZ`, in `Acceptance/Main.lean`. It is for classical attackers, a programmable random oracle and a chain that starts empty. The attacker picks the devices' matrix before it sees their public keys, and then the genesis record and the circuit files before it sees the validator's randomness, all with access to the oracle. The validator loads only files that name the matrix which the oracle gives. The devices' secrets are uniform and never revealed. The theorem says three things.

- Inflation, double spends and altered payments reduce to collisions on 255 output bits of TurboSHAKE256 (`nmf_bits`, in `Validator/NameBits.lean`) or on 480.
- Theft reduces to the same collisions, with four pseudorandomness terms (`gaps`) that the proofs leave unbounded, and a term accounting for the genesis records tried. `ByteValidator.gap_games` (stated in `Authority/GapGames.lean`) recasts the four terms as advantages in games that involve the hash and AES and nothing else.
- If the validator accepts the empty chain, the files pass `ready` and a wallet fits, one payment of that wallet, on a chain with no other, is accepted with probability at least 1/2 minus that of a collision (`Stall`). This holds for all but $2^{-110}$ of the validator's randomness, after a setup of at most $2^{40}$ queries, none for a challenge (`Takes`). The payer witnessing this conceals nothing and is too slow to execute, and for the block prover there is only an existence proof.

The collision finder and its decoders are defined as sets, and the page counts their time. The figures of 120.2 and 114.2 bits hold under `Priced`, a hypothesis on the cost of collisions. The second is for at most $2^{100}$ keys, and leaves `gaps` and the term for the genesis records to be added.

## What to read

The kernel checks the proofs. A reader has to check that these five files, all under `Validator/`, say what is meant.

| File | What it must say |
|-|-|
| `Prim.lean`, `Aes.lean` | `H` is TurboSHAKE256 and the cipher is AES-256, both taken from [note 000014](../../../../000014-standards/). `sponge` lists the permutation calls that absorb a string, and `xof_bit` in `ValidatorParts/Turbo.lean` shows that the output is read from its last state. A point of the oracle `G` is a call without its output counter. |
| `Spec.lean` | All of a chain's data come from its bytes. `Sup` (inflation), `Dbl` (a double spend), `Dev` (an altered payment), `Thf` (theft) and `Paid` are the intended events. |
| `ValidatorParts/Sig.lean` | `press` in mode 0 is the device's approval, and each later mode changes one thing from the mode before. The game reads a device's secrets only in `press` and for its public key. |
| `Statement.lean` | The game, who sees what, the reruns, the two collision events and the nine clauses of `Joined` are the intended ones. The sizes of the finder's lists rest on `Few` and `Always`, from which `Listed` follows (`listed`). |

Past these files and the definitions of note 000014, the statement reaches the instances on the proofs' field, some helper definitions and two tables.

The code of the validator and device also shapes the collision events and `gaps`. That code has no partial, opaque or unsafe definition. Its hash tables use the core library's opaque `mixHash`, and the theorems hold whatever that computes. Its check of SLH-DSA signatures comes from note 000014 (`ValidatorParts/Slh.lean`). Compiled programs run faster forms of the hash, the products of bytes and the signature check, each proved equal to its definition (`Turbo.lean`, `Fast.lean`, `AesRounds.lean`, `Slh.lean`).

## Layout

| Folder | Contents |
|-|-|
| `Validator/` | The statement, the validator's code (`ValidatorParts/`) and the soundness of its ledger rules and proofs |
| `Authority/` | The device, the tests of the approval circuit, and every clause but `Takes` |
| `Acceptance/` | The payer, `Takes` and the main theorem |
| `Planted/` | Deliberately bad validators and devices, which show what the statement does and does not exclude |
| `CodeScan/` | Scans that print what the code and the statement reach (`ScanRun.lean`, `Reach.lean`, tried on `PlantedFaultsBack.lean`), test vectors for AES and TurboSHAKE256, among them examples of FIPS 197 and RFC 9861, checked in the kernel (`AesVectors.lean`) and run by the interpreter (`AesRun.lean`, `PrimRun.lean`), the meaning of library notions (`LibraryNotions.lean`), and two special cases of the game |
| `Witness/` | Each way of altering a payment, and the repeated commitment, as a lemma (`Ways.lean`), the fields of forms and mints as read from example bytes (`Fields.lean`), a toy chain that the ledger rules accept, with a mint and a form that names the minted note (`LedgerRun.lean`), vectors for the hash at the lengths that framed strings have (`HashVectors.lean`), and the two tests that read no file (`Approval*.lean`, `Order*.lean`) |
| `one-branch-spends/` | A separate theorem, described below |

[The programs that run the validator](../../../code/systems/lean-validator-trust/) hand it the circuit files and blocks of our prototype chain.

The names in `Planted/` are in the namespace `ByteValidator.PlantedCases`. Facts about the hashes in explicit chains are computed in the kernel, with the tools of `KernelHash.lean`, `KernelAes.lean` and `KernelFacts.lean`.

| Case | Theorems |
|-|-|
| Fails the statement: a validator that reports no proofs and, whatever its randomness and the oracle's answers, accepts one of four explicit chains, with inflation, a double spend, a fee above a plan's cap or an unapproved spend | `mute_loses` |
| Fails: one that waives its checks on a value stored in the files | `file_loses` |
| Fails: one that loads files, lets them pass `ready` and accepts only the empty chain | `idle_loses` |
| Fails: a device that prints its key, with a validator that reports no proofs and always accepts, for each key, blocks made from it that spend from its account unapproved, if the blocks made from no key parse and come with no named account, and the terms for collisions and unshown digests sum to at most 1/2 | `leak_fails` |
| Fails: that device with one such validator, which accepts, under one genesis record, only one explicit chain for each key, carrying the key and spending from its account (`oL_thf`), if the thief presses once on another txid (one exists, `other_txid`) and, in mode 3, a query meets an unshown digest with probability at most 1/4 | `leak_loses` |
| Satisfies it, a limit of the statement: one that keeps the constants of a validator with `Few` and refuses everything | `none_logged` |
| Satisfies it: one with such constants that waives its checks on a fixed value of its own randomness, or of the oracle, and otherwise refuses | `coin_logged`, `lit_logged` |
| The hypothesis `Priced` holds for `theZ` on the empty chain, with no openings or approvals | `empty_holds` |

`CodeScan/FixedFiles.lean` has two special cases of the game. Files fixed before the oracle are almost never accepted (`fixed_game`), and `Broken` and `Thf` each have probability at most $2^{-512}$ on them, for attackers whose every query is one 128-byte call (`fixed_empty`). Files made by a setup that tries one genesis record get the bounds with $U/2^{119}$ for the matrix, where $U$ is the number of honest keys (`set_bounds`).

## Tests that read no file

Two of the code's tests read no circuit file; the kernel shows that both pass. Were the first to fail, the validator would refuse every file and the device would send nothing. If the second failed, no file would pass `ready` and `Takes` would be empty.

| Test | Theorems | File in `Witness/` |
|-|-|-|
| The approval circuit that the code generates passes the test that it computes AES, for every matrix | `ApTab.can_test`, `devOf_eq`; `test_ok` in `Authority/` says what the test gives | `ApprovalPasses.lean` |
| The bits that the payer defines can be ordered so that each depends on earlier ones only | `tri_steps` | `OrderPasses.lean` |

Both proofs use tables of hints, which compiled code prints when the files are built (`ApprovalForms.lean`, `OrderHints.lean`) and the kernel checks (`ApprovalFacts.lean`, `OrderFacts.lean`). The other tests read the files or the genesis record. Runs show our files passing them ([loading](../../../code/systems/lean-validator-trust/chains.out), [passing `ready`](../../../code/systems/lean-validator-trust/limits.out)).

## Bounds on steps

Most recursion on a number under `joined` counts rounds, levels or queries, or follows the length of its input. Each loop below has a bound instead; in none of them can reaching that bound hide a loss. Unless another file is named, the theorems are in `Validator/LoopCounts.lean` and `Validator/StepBounds.lean`.

| Loop | Bound | What holds | Theorems |
|-|-|-|-|
| Transactions of a block (`forms`) | the block's length | Every larger count gives the same chain. | `parse_count`, `rdBlk_count`, from `Validator/ParserCount.lean` |
| Numbers in base 128 (`leb`, `lebE`) | 5 bytes | A longer number does not parse, and accepted blocks that do not parse count as a loss. What parses is below $2^{35}$, and such a number is written in full and read back. | `leb_more`, `unparsed_lost`, `leb_lt`, `lebE_count`; `leb_app` in `Acceptance/` |
| The tree over a block's new notes (`ups` in `grow`) | 15 levels | They hold $2^{15}$ leaves. The rule on room, which caps a block's new notes, keeps them below $2^{14}$, by reading and not by a theorem. Later leaves would lie under no root, in the statement as well, and their notes would still count as unspent. | `leaves_fit` |
| The record of an epoch's nullifiers (`record`) | 19 and 9 levels | The record lists all nodes at level 19, where the statement's trees end. The root over them covers the first 512, and no claim reads it. | `ups_len` |
| Counts read from the files | caps such as 64 and 4,096 | The caps are part of how a file is read, for the tests and the verifier alike. | |
| Trees in a block proof's first step (`Tm.top`) | the number of leaves | Every larger count gives the same root. | `tree_count` |
| Sums of linear forms (`addF`) | the number of terms | Every larger count gives the same sum. | `addF_count` |
| Number of cross rounds (`halvings`) | 64 | It suffices for lengths up to $2^{64}$, and the rounds are sound for any number of them. | `halvings_count`, `halvings_reach`; `ok_cross` in `Validator/ValidatorProofs/` |
| Passes over the approval circuit (`known`, `run`) | 16 | The test of the circuit fails if a gate is not reached. Once it passes, further passes change no wire. The circuit that the validator asks for passes. | `wires_count`; `ApTab.can_test`, `ApTab.can_passes` in `Witness/` |
| Order of the payer's bits (`rank`) | depth 100,000 | The order is a hint, which `tri` tests. The bound suffices when chains of dependent bits are shorter, and the payer's list of bits passes the test. | `rank_count`; `tri_ok` in `Acceptance/`; `tri_steps` in `Witness/` |
| The verifier's search for a round's nonce (`grind`) | at most 64 values from the one sent, whose leading part is at most 511 | The proof is refused. A wider search finds the same answer. | `grind_out`, `grind_more` |
| Challenges drawn by rejection (`first4`) | 4 words | The proof is refused. `Takes` counts this chance. | `axis_law` in `Acceptance/` |
| The payer's search for a nonce (`tryQ`) | $2^{24}$ a round | The payer skips the round. `Takes` counts this chance as a failure. | `tries` in `Acceptance/` |

## Theft with files fixed before the oracle

`ByteValidator.spends`, in `one-branch-spends/`, bounds altered payments and theft for files fixed before the oracle, on a validator with one branch and one proof type. Its model and limits are those of [the supply reduction](../lean-supply-reduction/). Keys are uniform, fixed first and never revealed. The four pseudorandomness terms stay in the bound, with their games in its `Authority/GapGames.lean`, and the probability that the matrix fails to bind is bounded only on average over matrices. `ByteValidator.extraW` restates the supply part, and only that part, for an oracle on whole 128-byte calls.

Its `Authority/Planted/` has bad validators and devices. Some fail the statement: `skip_loses`, `cap_loses` for a validator that accepts one explicit chain on any oracle and reports no proofs, `leak_fails` if the other terms of the bound are small, and `nolink_fails` if the matrix rarely fails to bind and the thief's strings rarely collide. Others satisfy it (`none_spend`, `coin_spend`). `Blind.lean`, in the same folder, shows what each mode of the device leaves unread. `CodeScan/ModeChecks.lean` pins down the notions under the statement.

## Words in the code

| In the code | Meaning |
|-|-|
| net; files | the genesis record; the circuit files |
| form; name; era; size | a transaction; a nullifier; an epoch; a proof type |
| clear coin | a transparent coin |
| group, leaf; octet | a wallet's proof of two actions; up to eight of them on common challenges |
| seal; closer | a block proof; the block prover |
| press; mode | a device's approval; a step in the simulation of the device |
| link | the commitment to a device's public key, under the matrix `hm` |
| coin | a challenge, or a party's randomness |
| census | the validator's mechanical check of its constraint tables |
| pair | a collision on 255, 480 or 496 bits of `H` |
| warden | a validator together with its device and payer |
