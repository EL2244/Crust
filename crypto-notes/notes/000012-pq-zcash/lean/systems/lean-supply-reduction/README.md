# Supply integrity for a validator written in Lean

This folder contains a validator for the first stage of the logged design, as Lean code that reads the bytes of blocks, and a reduction from its supply integrity to collisions on 255 or on 480 output bits of TurboSHAKE256. [The accompanying page](../../../notes/systems/lean-supply-reduction.md) explains the statement and the idea of the proof.

The validator replays a chain from genesis, with one type of wallet proof and no upgrades. Attackers are classical. The genesis record, the circuit files and the code are fixed before the random oracle is drawn. Lean counts queries and reruns, and the page counts time. The folder imports modules from `../lean-validator-trust` and from the other folders listed for it in [`builds.txt`](../../builds.txt).

## The theorems

Start with `Validator/Statement.lean`, which defines the game, the collision finder and the claim. The validator is `theV`, in `Validator/ValidatorParts/`. Names are in the namespace `ByteValidator`.

| Theorem | File in `Validator/` | What it says |
|-|-|-|
| `supply` | `Main.lean` | Except with small probability, an accepted chain that breaks supply integrity yields a collision among the strings that a rewinding finder collects (`Supply`). If each of the two collisions, on 255 and on 480 bits, costs about a birthday search, and $T$ covers both the queries and the time of one run of the finder, the bound is at most 1/2 up to $T=2^{120.2}$, for a finder allowed $2^{140}$ reruns (`Level`). |
| `listed` | `Lists.lean`, `ValidatorProofs/FinderList.lean` | The public strings are few, and without a collision so are the strings that the finder decodes. |
| `short_bits` | `ShortBits.lean` | The first of the two collisions is an agreement on bits 1 to 255 of the hash, counting from 0. |
| `extra` | `AddOns.lean` | The validator reads only those parts of an answer that are real 128-byte calls, the setup's queries may have any answers, and the game can be played on such calls. |
| `serial` | `Serial.lean` | The validator can be run as a program that makes one query after another. |
| `whole` | `Whole.lean` | The probability bound of `supply`, with one more term, holds for an oracle on 128-byte calls with given setup answers, in runs where the validator stays within a cap on its queries. |

## Faulty validators

`Validator/Planted/` tries the statement on validators that are wrong on purpose. None of them is `theV`. Names are in `ByteValidator.PlantedCases`.

These fail the statement:

- A toy that accepts everything (`all_fails`).
- Any validator that accepts one of the example chains that mint too much, deposit coins from nowhere or spend a transparent coin twice (`overs`, `twice`, `Over.fails`).
- Toys that ignore proofs or repeated nullifiers (`noProof_loses`, `noName_loses`). The proofs need the hashes in two explicit chains, which the kernel computes in `Facts.lean`.

The toys above report no block proofs to the finder. Reporting made-up ones does not save them (`mkV_seals_lose`). With our validator's error-correcting codes, a block proof with no queries behind it decodes only to the zero state, which spells no string.

These satisfy the statement, and so mark its limits:

- A validator that keeps our validator's constants and refuses every block (`none_supply`).
- One with those constants that refuses unless an oracle answer, or its own randomness, equals a stored value, and then skips the checks of proofs and nullifiers (`oracle_supply`, `coin_supply`). The theorem `hole_inflates` builds such a validator on our validator's error-correcting codes, and shows that it accepts an inflated chain when the value matches.

The hypotheses of `Level` hold for `theV` on the empty chain with no note revealed (`empty_level`), and on the example block of one mint, under any header, with its note revealed (`Witness.mint_any`, in `Witness/MintAnyHeader.lean`). `Validator/Planted/Unique.lean` shows that the choices in the finder's definition are not free: for any validator with short decoding lists (`Few`, a clause of `supply`), they leave few states for a block proof (`read_few`) and, barring a collision, few rows for a wallet proof (`row_few`).

The page describes the tests and the reading that set `theV` apart from the bad validators. Some files help with that reading, and the theorems do not depend on them. `CodeScan/CodeScanRun.lean` and `CodeScan/Reach.lean` print the constants that the validator's code and the statement reach, and `CodeScan/LibraryNotionsLemmas.lean` pins down the library notions under the statement.

## Bounds on steps

The loops under `supply` with a bound on their steps are `forms`, `leb` with `lebE`, the trees in `grow` and `record`, `Tm.top`, `halvings`, `grind` and `first4`. [The table for the second validator](../lean-validator-trust/README.md#bounds-on-steps) says what holds for each. `Validator/StepBounds.lean` checks the lemmas for this validator. For every larger count, the chain and the moves of transparent coins that the statement reads are the same (`parse_count`, `moves_count`, from `Validator/ParserCount.lean`). Accepted blocks that do not parse count as a loss (`unparsed_lost`). Because this validator does not limit the rule on room, which caps a block's new notes, a genesis record may allow blocks with more than $2^{15}$ of them. Notes beyond that number lie under no root but are counted as unspent.

## Names in the sources

| In Lean | On the page |
|-|-|
| net, `Cfg` | genesis record |
| seal | block proof |
| group, leaf proof | wallet proof, for two inputs and two outputs |
| octet | up to eight wallet proofs that share their challenges |
| form | one proved version of a transaction |
| name; era | nullifier; epoch |
| clear coin | transparent coin |
| coins | challenges, or the validator's own randomness (`Coin`) |
| claim (of the attacker) | revealed note |
| pair | collision on 255 or on 480 bits |
