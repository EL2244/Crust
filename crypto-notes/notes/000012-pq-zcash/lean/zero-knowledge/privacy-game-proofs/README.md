# The privacy game in Lean

These four developments go with [the proofs in the privacy game](../../../notes/zero-knowledge/privacy-game-proofs.md), whose Part IV says how the first two differ from the designs. Each bounds an attacker's advantage in [the game](../../../notes/zero-knowledge/privacy-game.md) against simplified models of a design, under that design's added clauses. There are eight models in all.

The attacker is a tree of classical calls, all hashes are one random function with values below $N$, and proofs are records in an ideal box. Wallets never use a sync service's answer. The signatures of the recursive models are assumed to be perfectly correct. The random function is uniform on a finite list of points and 0 elsewhere. Each upper bound holds for every list that contains some list $l_0$, which depends on the attacker.

Every model has these theorems. Names repeat from folder to folder, and each section below refers to those of its own folder.

| Theorem | What it says |
|-|-|
| `counted` | The advantage is at most $4QZ/N$, with $Q$ and $Z$ explicit in the number of wallets, the attacker's numbers of calls and queries, and the width of a query |
| `figure` | The value of that bound at $N=2^{256}$, for $2^{32}$ wallets, $2^{64}$ calls, $2^{30}$ queries and width $2^{12}$. It is a figure for the model, not for the design |
| `served_counted` | In the names of the game's moves, a seen Addr, Wake, Pay or Redo that passes the wallet's stated tests fails with probability at most $8QZ/N$, and so does a Build of kind none in the logged models and an Ask in the others. This rules out a wallet that hides by never paying, which fails such a query with probability 1 (`idle_caught`). Other Builds, Give and Block are tested only by example plays |
| `wide`, `uncut`, `spend_run` | Every query and call is allowed at a large enough width. On a toy oracle, a long play at toy sizes and a spend at the design's epoch and limits stay within the budgets and are answered |

Two kinds of play show that the game and its clauses have force. A *sure win* has advantage 1 on every oracle, with three wallets and within the other sizes of `figure`. In the logged models its minimum fee, unless a row says otherwise, is 20,000 units, roughly what a signed deposit with two actions and a memo pays at one unit per byte. An *example play* runs in Lean's kernel on one toy oracle, and so tests the definitions without bounding a probability. By `stronger`, a bound under some clauses holds under any clauses that refuse more.

## opaque

This folder has the game with opaque memos, generic in the scheme, and models of the recursive and logged designs with plain wallets.

| Theorem | What it says |
|-|-|
| `refused_iff` | Whether the game refuses a query is a function of the attacker's view |
| `late_matching` | If the counted queries meet the clauses J, their leak has the same distribution on both sides |
| `Recursive.counted`, with `X_plain` | The bound under One owner, Ground and Age, for the plain wallet. With a last epoch for approvals or a grid of anchors, the theorem adds a clause for each. Its `figure` is $2^{-100}$, for trees of depth 29 |
| `Logged.counted` | The bound for the plain wallet under One owner, Floor, Same anchor, Long window and Year 40. Its `figure` is $2^{-93}$ |
| `Recursive.plain`, `Logged.passes_plain` | The bound $2Q(Z_0+Z_1)/N$, on the hypothesis that $Q$ and the $Z_s$ bound the counters of a symbolic play |
| `Logged.floor_needed`, `Logged.year_needed` | Sure wins without Floor, for every minimum fee from 2 to $10^8$ units (`floor_at_size` is the case of 20,000), and without Year 40 when proof types end at height 1 |
| `ground_needed`, `loses` | At toy sizes and $N=2^{256}$, an attacker has advantage at least $1-2^{-218}$ against the recursive model without Ground, and so with no added clause. The proof uses `probe_served`: a deposit lands and the wallet answers a payment that spends its rest, except with probability $2^{-218}$ |
| `Logged.traffic_loses` | Plays of at most four queries that have advantage 1 against a wallet that sends a request with each payment, and one that resends when woken |

Example plays show that the models answer every kind of move that they serve (`long_run`), that each added clause is needed (`plain_rows`, `drop_owner`, `drop_ground`, `drop_age`), and that the game notices nullifiers that ignore the epoch, slots that are not shuffled and commitments without randomness (`planted`). In the logged model, the blinded keys and the pad on the encrypted witness are fresh names, so their secrecy is assumed.

The recursive figure takes trees of depth 29, where the design's block trees have depth 25. The model has one depth for a block's tree and an epoch's, and 29 is the least that its hypothesis `Params.Ok` allows for 4,096 blocks of $2^{16}$ leaves each.

In `lit_counted` the recursive model's plain wallet tests commitments as the design specifies, against an attacker without the records that model mints. The price is a collision term $2q^2/N$, in which the count $q$ of oracle points read is a hypothesis, so this variant gives no figure. The attacker's budgets must hold on every branch of its tree. `lit_plain` and `lit_bound` are its forms with hypotheses on counters. Example plays show that this wallet answers (`sound_run`), and that it loses if the records are allowed (`free_wins`).

## in-band

This folder has the game with memos in band, and the same two designs under ideal encryption. A memo cell is one word, which a hidden table opens under the key that it was made for. So secrecy, key privacy, robustness and correctness of the encryption are assumed. In the recursive model an honest cell is only a fresh name, bound by an added validity rule.

| Theorem | What it says |
|-|-|
| `Recursive.counted` | The bound for the plain wallet under Own inputs, Ground, Age and Shared keys, with address 0 refused. Its `figure` is $2^{-100}$ |
| `Logged.counted` | The bound for the plain wallet under the logged design's seven clauses, beside the game's own bound on the number of memo cells. Its `figure` is $2^{-93}$ |
| `take_dec` | At an ordinary address, neither a change address nor a zero one, a wallet accepts a note from a memo cell only if the decryption call opens that cell under a secret key. Each `counted` should be read with it |
| `passes`, `passes_w`, `passes_plain`, `served`, `served_w` | The bounds from hypotheses on counters |
| `Logged.floor_needed`, `Logged.text_needed`, `Logged.traffic_loses` | Sure wins without Floor, for the same minimum fees, and without Text, for a screen that refuses some text, and the plays against the two wallets above |

Example plays need each added clause (`plain_rows`, `drop_own`, `drop_ground`, `drop_age`, `drop_shared`), and beat models that encrypt under the wrong key (`rekey_loses`). This game shares names with the one for opaque memos, so the two cannot be imported together.

## prime-opaque

This folder has a simplified model of the prime design, which keeps Tachyon's layout on the recursive design's proofs, in the game with opaque memos. [That design's Lean checks](../../../notes/systems/prime-lean-checks.md) describe it. An anchor is just its height, devices enter only through their refusals, and wallets keep all their state. The counts of clauses on the game's page take all transparent inputs to be the attacker's.

| Theorem | What it says |
|-|-|
| `PrimeOpaque.counted` | The bound under clauses on owners, on proving again within the hidden last epoch, and on the capped fee note. On the chain's own clock the change must hash the epoch, and the clause `Lag` is added. Its `figure` is $2^{-101}$ |
| `X_foreign`, `Life_far`, `Cap_none`, `X_plain` | What the first clause says when all transparent inputs are the attacker's, and when the other two forbid nothing. In those three cases together, for a device that signs only whole payments and on the clock shifted by the lag, One owner is the only clause (`PrimeOpaque.X_plain`) |
| `PrimeOpaque.funder_counted` | The bound for such a device where honest wallets must sign transparent inputs, with One owner and Funder as the clauses on owners |
| `PrimeChange.counted` | The bound for a wallet that always adds a change output, with one fee, on the clock shifted by the lag. Its `figure` is $2^{-101}$ |
| `funder_needed`, `cap_wins`, `fee_wins` | Sure wins without Funder and without the clauses on fees |
| `derivable` | For every hash function, an honest payment's record in the box follows from the proof steps, if its inputs were taken and the policies of the wallets involved, and the payment's throwaway policy, can sign. The exception is that the word that ties one of them to the payment is 0, or is the same for two |
| `lands_if` | A payment that the wallet releases is valid in the next block if its anchor is live, it has not expired, its words are distinct and new, no word repeats in the blocks of this epoch and the one before, and the validator's other tests pass |
| `PrimeOpaque.Run.needed` | Each of 28 parts of the game's own clauses is needed, by an example play. The part that matches the number of slots is deleted together with the bijection between the two sides' slots |

The other example plays are `modes_need`, `last_needed`, `top_needed`, `cap_needed`, `fee_needed` and `three`, on the added clauses, and `hosts_lose` and `planted`, in which altered wallets and hashes lose.

## prime-in-band

This folder has the prime design's model with memos in band, under ideal encryption of one-word cells whose key is fixed by the address's number.

| Theorem | What it says |
|-|-|
| `PrimeInBand.counted`, with `PrimeInBand.Run.take_dec` | The bound under the clauses for opaque memos, and one more if addresses share keys (`Keys_fresh`, `keys_needed`, `PrimeInBand.X_plain`). Its `figure` is $2^{-93}$ |
| `PrimeChecked.counted`, with `PrimeChecked.Run.take_dec` | The bound for a simplified builder of memos that the device checks, with randomness derived from a shown word, on the shifted clock. It takes six added clauses (`six`), and an example play needs each (`PrimeChecked.Run.needed`). Its `figure` is $2^{-93}$ |
| `PrimeInBand.Run.needed` | As `PrimeOpaque.Run.needed`, for the 30 parts of the clauses of this game |
| `cap_wins`, `fee_wins`, `derivable`, `lands_if` | As above |

The builder does not pad, so two payees need four inputs, or three beside a transparent input. Altered models lose the example plays `mutants_lose`, `rekey_loses` and `hosts_lose` of `PrimeInBand.Run`, and `device_loses` and `planted` of `PrimeChecked.Run`.
