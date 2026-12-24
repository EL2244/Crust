# Spending, hiding and upgrades on a validator in Lean

This folder builds on [the validator and its safety theorem](../lean-validator-trust/), whose README has a glossary of the words in the code. [The accompanying page](../../../notes/systems/validator-further-theorems.md) explains the results and their limits. The model is the safety theorem's: classical attackers, a programmable random oracle, and no running time. Each result about games is a reduction. Its bound adds small explicit terms to the chance of a collision on 255 or on 480 bits of the hash and, if devices or salts are simulated, to pseudorandomness terms that the proofs leave unbounded. Names below are relative to the namespace `ByteValidator`.

## The validator of the safety theorem

`all`, in `AllClaims.lean`, states these, but for the two on games, together with the safety theorem `joined`. The validator is `theZ`, the block builder (a `Host`) is `theH`, the provers and simulator are `theB`, and the block prover of `takesBy` is `closeZ`.

| Theorem | On the page | Statement | What it says |
|-|-|-|-|
| `thaws` | Theorem 1 | `NextBlock/NextBlockStatement.lean`, `NextBlock/Code/OwnerAsks.lean` | If the validator accepts the chain and the files pass `lim`, whoever holds enough keys can build a next block that makes an admissible payment, provided that no nullifier of its notes is recorded and the pool covers their value. |
| `frees` | Corollary 2 | `NextBlock/BoundsThaws.lean` | The same on a chain from the safety game, for notes whose nullifiers appear in no transaction with enough approvals, counting every key outside the honest ones as approving. A recorded nullifier or a short pool is then charged to the safety bounds. |
| `owned` | Theorem 3 | `ClearCoins/GrabStatement.lean`, `ClearCoins/ClearCoins.lean` | A transparent coin on an opened address moves only with a signature that passes the validator's check, or with enough approvals. |
| `hidden` | Theorem 4 | `Hiding/HidingStatement.lean`, `Hiding/GroupProver.lean` | For well-formed requests with valid witnesses, on files that pass the test `ok`, proofs can be simulated from their statements and *ports*, the values that a wallet's proof shares with the block proof, off chain. |
| `grab_games`, `hide_games` | After Theorems 3 and 4 | `ClearCoins/GrabGames.lean`, `Hiding/HideGames.lean` | The pseudorandomness terms of `owned` and `hidden`, as advantages in games on the hash and on AES alone. |
| `joins` | After Theorem 4 | `PrivacyJoin/JoinStatement.lean` | Lemmas L1 to L3 for the sketch of a privacy proof. |
| `both` | Corollaries | `NextBlock/TheftUnion.lean` | One bound on theft and the other failures together: 1/2 plus the pseudorandomness terms and the term for the genesis records tried. It needs `Priced`, the hypothesis on the cost of collisions, for both reductions, at most $2^{114.2}$ queries and at most $2^{100}$ honest keys. |
| `takesBy` | Corollaries | `NextBlock/CloserTakes.lean` | `Takes` with the block prover as code, for files that pass one more test (`coversBoth`), and with 3/4 in place of 1/2. |
| `onAll` | Corollaries | `NextBlock/WholeGame.lean` | A loss against a validator that sees the whole oracle is no likelier than in the safety game with the validator's queries added, for attackers that make whole 128-byte calls. |

The ports determine the witness, and time is not modeled, so `hidden` has content only for a named simulator that does not search. Ours is `simB`, under `Hiding/Code/`. `CodeScan/SimulatorScan.lean` shows that it reads the ports through one field element (`Mk.sim_ports`), and prints what its code reaches. Its code has to be read beside the statement, as do `owed` (the validator without the last block's proofs) and `lax` (the validator with few tests on that block besides its proofs). `joins` does not separate the last oracle queries of wallet proofs from those of approvals.

## The extended validator and the node

The subfolder `later-records/` holds the extended validator `theN`. Its genesis record may cap issuance, subsidy and fees, and it runs more tests when it loads files. If that record sets a *notice*, each block announces that many blocks ahead either a new branch or the *stop*, the height from which no block is accepted. The subfolder also holds a pruned node, `theNode`, that undoes blocks and tests records that arrive later. The genesis record and the files are held beside its state. A file here replaces the module of the same name in the folders that it builds on.

| Theorem | Statement | What it says |
|-|-|-|
| `loaded` (Theorem 5) | `Validator/FirmFiles.lean`, `Validator/Statement.lean`, `Validator/ValidatorParts/NodeMoves.lean` | The safety bounds and the cap reach the node's last chain, if each load or start is tested on true randomness drawn after it is chosen, and the last files name the matrix that the attacker fixed before the keys were made (`Late`). Files that pass are almost always *firm*, meaning that no verdict on them depends on the randomness of the tests (`Draw`), and while its files have been firm the node accepts a move exactly when the move is allowed and a replay from the start accepts (`Replay`). Its state is bounded (`Kept`) and holds what a later stage would need (`ByteValidator.Hand`), apart from coins' maturity, links and the last hash. |
| `sweeps` | `NextBlock/NextBlockStatement.lean` | While the epochs that the branch's proofs can cover last, and the next block is within the bounds on height and epoch, an unspent note that can pay the fee, whose value the pool covers, and whose account has a positive threshold t and at least t keys, has an admissible payment. |
| `rows_encrypt` | `Acceptance/ShortWitness.lean` | On files that load, the constraints force well-formed ports to encrypt a witness, apart from its Merkle paths. |
| `ByteValidator.other` | `UnprovedHeights/OtherStatement.lean` | What survives if no proofs are checked at chosen heights, with and without given witnesses. |
| `plainN`, `names_asked` | `Validator/Statement.lean` (`Plain`), `NodeStrings/LateClaim/NamesAsked.lean` | A branch's name fixes the parameters up to it, other than the stop, unless two of the oracle answers that the two runs ask for collide on 31 bytes. |
| `told` | `NodeStrings/LateClaim/NoticeAgreement.lean` | Validators with the same genesis parameters and a positive notice that accept one chain agree on names and the stop, as far ahead as the notice. |

This subfolder's `all`, in its own `AllClaims.lean`, states `loaded`, `sweeps`, `rows_encrypt` and `other` together with `thaws`, `frees`, `owned`, `hidden`, `joins`, `both` and `onAll` for `theN`, where `thaws` and `frees` also need a height before the stop. The theorem `games`, in `AllGames.lean`, restates the games for these definitions, and adds those of `other` (`other_games`).

## Bad code that tests the statements

The folders named `Plants` and `Planted` hold deliberately bad validators, builders, provers and nodes, which show what the statements do and do not exclude. No statement forces acceptance. Most names below are in `PlantedCases`. Facts about the hashes in explicit chains are computed in the kernel.

| Statement | Fails it | Satisfies it |
|-|-|-|
| `thaws` | a validator that halts (`halts`, `halts_after`), or one that takes no further payment on either of two explicit chains, with a builder that asks for no approval (`capped_loses`) | a builder whose `lim` always fails (`lim_none`), a validator that refuses everything (`none_thaws`) |
| `owned` | a validator that asks for no evidence (`grab_loses`) | |
| `hidden` | a prover whose messages no simulated proof shows (`Witness.prints'`), a validator that takes a payment with no proof (`stray_loses`) or refuses the sealed block (`mute`) | |
| `joins` | a list of owed statements with junk in it (`junk_fails`) | |
| `loaded` | issuance above the cap (`CapPlants.lean`), a node that takes every load (`LoadPlants.lean`), takes, on firm files, a load of files that the validator refuses or a load inside the notice (`refused` and `inside`, in `NoticePlants.lean`), refuses everything or wipes itself (`p_refuse`, `p_wipe`) | the clauses on chains and on the node, for a validator and node that both refuse everything (`q_void`) |
| `other` | leniency on the last block only (`last_fails`) | |

The reach of a case depends on its hypotheses. Some assume that the validator accepts a chain.

- `halts`, `capped_loses`, `grab_loses`, `stray_loses` and `mute` concern code that needs no answer from the oracle. Their hypotheses are met by small validators and provers, which accept one or two listed chains or, for `mute`, none (the theorems `_met`, in `Witness/PlantsMet.lean` and `ThawsPlantsMet.lean`). Because ours always call the oracle (`Witness.ours_call`, `check_calls`), these cases test the statements and say nothing about a variant of our code with the same fault.
- `halts_after` covers any validator that takes no chain above some height, if a program reaches an accepted chain of that height with probability above the bound of `thaws`, within that theorem's conditions on heights and files. Its instance is a small validator that makes one call (`after_met`).
- `Witness.prints'` assumes that `ok` passes on one list of sizes, that the prover's own tests are short, and that the terms for collisions and unshown digests are small. `prints_ours` and `prints_shown` apply it to our prover with each message replaced by one byte. Our check refuses messages of that length, so the first prover loses by aborting. The second, whose check passes everything, loses by showing the byte.

Three lemmas mark what `hidden` leaves to its terms and to the code. All modes are the same game if `ok` refuses all files (`ok_false`). Where a group's statement and ports determine what the prover computes for it, a simulator defined by search matches the prover of mode 2 exactly in a release of one group (`search`). Modes 1 and 2 differ only in the hashes of unopened leaves, under salts that mode 2 never reads (`gap12`).

`Witness/` shows that a request can meet the guard of `hidden` at any branch, step and capacity below 1,023 on which the prover's `ok` passes (`met`, in `GuardMet.lean`, here and in `later-records/`). For our prover on the prototype's files, [a test](../../../code/systems/validator-further-theorems/prover.out) shows that `ok` passes. The folder also shows that a payment made under `thaws` spends its notes and makes its outputs (`paid_spends` and `paid_pays`, in `PaidPins.lean`).

In `later-records/`, `node_keeps`, `Witness.node_broken_mean` and `Witness.node_thf_mean` read `loaded` at the node, with the price of collisions taken on average over the randomness of the loads. It cannot be assumed for each value, since some values spell a collision (`Witness.pair`). And `Planted/` (`GuardFamily.lean`, `Leak.lean`, `LeakInstance.lean`, `ReaderNotFree.lean`, `Facts.lean`) repeats the safety theorem's bad validators and devices for these definitions, on the clauses that `Joined` and `Loaded` share (`Core`).
