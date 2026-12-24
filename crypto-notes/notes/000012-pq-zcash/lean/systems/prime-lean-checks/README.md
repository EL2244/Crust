# What Lean checks for the prime design

This folder models the prime design's proof steps, validator, coin set, pruned validator and signing device. Each is a program over an arbitrary hash, signature test and proof check, and every call to the first two is logged. [The accompanying page](../../../notes/systems/prime-lean-checks.md) explains the results. The page's privacy theorems are in [another folder](../../zero-knowledge/privacy-game-proofs/README.md).

## The theorems

`Proofs/MainTheorems.lean` imports them all and prints their axioms.

**`PrimeDesign.main`** is stated in `LedgerSpec/AllClaims.lean`. Its central part is `Safe`, in `LedgerSpec/Statement.lean`. Given a derivation of every accepted stamp (the hypothesis `Extracted`), no value is created, no note is spent twice and the devices' records are true, unless the log holds a collision or a zero output (`Pair`). Spend authority holds too, unless the log also holds a forged signature (`Forge`). A third exception, `Slip`, belongs to an optional randomized test of multisets. It cannot occur at the design's parameters, where the test is exact (`Calm`).

| Other parts of `main` | Subject |
| --- | --- |
| `Rare`, `Joined`, `Fair` | The probability of a collision or a `Slip`, when the hash is a random function |
| `Coined`, `Free` | The set of transparent coins, and issuance |
| `Unblocked` | Under the same hypothesis and exceptions, no outsider can block a new note that a device showed, for an account with fewer than $t$ keys lost |
| `Keys` | Upgrades to new circuits for the same steps |
| `PrunedValidator.Pruned`, `Joins`, `Stands` | Pruning, undoing blocks and joining the chain |
| `Live`, `Synced`, `Ready` | Unless the log holds a collision or a zero output, honest hosts can build derivations, and blocks that pass if the proof check accepts the stamps derived |
| `Witnessed` | That there are runs which meet the hypotheses of these claims (`LedgerSpec/Witnesses.lean`) |

**`PrimeDesign.screens`** is stated in `LedgerSpec/DeviceScreen.lean`. Under the same hypothesis and exceptions, each screen of the default device is true of the transaction mined on it, and a simplified scanner finds that transaction's notes of nonzero value if decapsulation is correct (`Seen`). Its parts `Takes` and `Lands` concern honest requests to that device.

**`PrimeDesign.CircuitLink.whole`** is stated in `LinkStatement/RowsToSafe.lean`. For circuit files that pass the mechanical check `thePass`, a chained list of satisfying tables can replace the derivations in `Safe`. The model's hash must agree with the files' on the calls that they make and on the one under the tag `hv`, which hashes an account's viewing root (`Frames`). Its signature test must accept whatever theirs does (`Scheme`), and the exceptions include collisions among the messages and headers that the tables hash (`Clash`, `Cross`, `Twin`). The check ignores the constraints that verify and accumulate child proofs. It recognizes one signature scheme, [the design's hash-based one](../../../notes/signing/recursive-hash-signer.md), whose verifier is in `LinkStatement/HashSignature.lean`. `PrimeDesign.CircuitLink.hollow`, in `LinkStatement/HollowCheck.lean`, shows that the other hypotheses can hold together and that the claim fails without the check.

The check takes the circuit files and the compression function as arguments. `tools/check-files.sh` runs it on the files of [our prover](../../../code/systems/prime-measured-costs/rows/), with BLAKE3 from `LinkTest/Blake3Steps.lean`, which [the hash vectors](../../shared/hash-vectors/README.md) test. Since the run is compiled code, a conclusion about those files trusts the Lean and C compilers.

**`PrimeDesign.dial`** is stated in `LedgerSpec/BuilderDials.lean`. It gives the ledger claims when builders index history by proofs. Notes still hash their txid, so it does not cover the builder variant's own rule for making notes unique. Nor does it cover pruning, joining or circuits, and it shows an old note to be spendable only if the index has room for the note's commitment and nullifiers.

**`PrimeDesign.fails`** is stated in `LedgerSpec/BrokenVariants.lean`. It lists 21 variants of the steps, the history, the validator, the coin set and the device, each with one test dropped or weakened, and gives for each a run on which `Safe`, the bound of `Coined` or `Seen` fails.

## Scope

The claims take witnesses as given, cover classical attackers, and bound neither running time nor the probability of forgery. `Safe` takes transparent inputs as transactions state them, and only `Coined` bounds issuance. The transparent pool, the txid, the memo and the KEM are simplified.

`Live`, `Synced`, `Sweeps` and `Takes` say that a host exists; at one fixed hash, a host holding a collision would satisfy them. Hence the hosts to read are the ones in the proofs: `host` over `hostFile` (for `dial`, `hostBuilder`), `planK` and `planS` in `HostPrograms`, and `sync0` in `Proofs/LiveSync.lean`.

The runs that meet the hypotheses (`Witnessed`, and `Paid`, `Wished` and `Landed` in `screens`) are evaluated by the kernel at the design's parameters, with a toy hash and tests of signatures and proofs that accept everything. The run in which the pruned validator drops records, the run for `dial` and the attacks are at small parameters. `ctx_met` reads the longest run as the structure `Ctx` on which the proofs of `Safe` rest. No kernel run has circuit files that pass `thePass`. The two largest runs, `Proofs/FarKernel.lean` and `LinkProofs/HollowCheck.lean`, each take about half a minute and 10 GB of memory.

## Step bounds

Some definitions of `thePass` recurse on a count. The theorems are in `LinkProofs/StepBounds.lean`.

| Where | Count | Why it is enough |
| --- | --- | --- |
| Normal forms (`nrm`) | first column plus one | Each step lowers the first column (`nrm_count`, `Lower.pass`, `lower_contexts`) |
| Passes over the rows | number of rows | Each pass but the last removes a row (`passes_count`, `under_count`) |
| Groups of eight | length of the list | Any larger count gives the same groups (`eights_count`) |
| Chains of rising bits | 700 | Chains of up to 700 bits are the same at larger counts (`chains_count`). The check selects chains by length, 512 at most by reading |
| Switching networks | 20 levels | Enough for $2^{21}$ words (`networks_count`). The check fixes sizes that are far smaller, by reading. Running out refuses |

## Layout

| Folder | Contents |
| --- | --- |
| `LedgerSpec` | The model, the statements on the ledger and the device, and the broken variants |
| `HostPrograms` | The honest hosts, and the runs and attacks that the kernel evaluates |
| `Proofs` | Proofs of the statements in `LedgerSpec` |
| `LinkStatement`, `LinkTest`, `LinkProofs` | The theorem on circuits: its statement, the mechanical check and the proof |
| `ExecutableRuns` | Tests, with toy signatures, KEM and proof check: honest chains (`Run`, `RealDials`), attacks (`NegativeVectors`), a lying host (`ScreenRuns`), the hosts of `Live` and `Synced` (`LiveService`), later keys, the scan and the coin set (`KeysScanCoinRuns`), pruned and joining validators (`PruneRun`, `JoinRun`), and the blocks of [the Rust ledger](../../../code/systems/prime-design-rules/) (`LedgerVectors`) |

In the sources, a *press* is an approval, a *row* is a constraint or a kind of step, *dials* are parameters, a *file* is an epoch tree or a circuit file, and the *link* is the theorem on circuits.
