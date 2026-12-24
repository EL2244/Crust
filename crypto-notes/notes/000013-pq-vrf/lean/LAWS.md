# What the ties take as given

A [*tie*](TIES.md) is a proof that the portable build of a Rust crate, in its translation to Lean, computes the Lean definition of a scheme on which the security theorems are stated, its *model*. Each design's crate is [translated in two parts](TIES.md#how-a-tie-is-built), the *hash module*, which computes the hashes and in some crates the ciphers, and the rest. Where a theorem does not unfold a call, such as a call to that module or to a trait that the caller implements, a *law* says that the call returns, or returns a stated value. The ties ask 25 groups of such laws. Of these, 21 are proved, most of them by showing that the crate's own hash module, or the shared crate of primitives, meets them.

The rest of what the ties take as given falls into four sorts. Hashes and ciphers are ideal in the [*games*](README.md#how-a-statement-reads), the security experiments between a scheme and an attacker, which the ties play with the translated code, and hard problems keep their terms in the bounds. Callers supply uniform seeds and authentic public data. Fast backends, formatting, erasure and a few trait methods are tested rather than translated. For Rust's library we use the hand-written Lean versions of its calls from note 000001, which are also called models. As we read the code, it breaks no premise for any other reason.

The first table counts the rows of the later ones by their *kind* and by what stands behind them. Apart from laws, a *condition* says that inputs, states, sizes or the attacker are of a stated form, or that data of the code match data of the model. A row of kind *game* is a fact or an assumption on objects of the model alone. One of kind *model* says that a hand-written Lean version of a call gives the value of the Rust call wherever it returns, and one of kind *form* that the source as the translators read it gives what the build gives.

| Rows | proved | run | outside | read | none | all | of these ideal |
|---|--:|--:|--:|--:|--:|--:|--:|
| law | 21 | 0 | 1 | 3 | 0 | 25 | 1 |
| condition | 15 | 0 | 1 | 4 | 19 | 39 | 19 |
| game | 0 | 0 | 0 | 0 | 22 | 22 | 22 |
| model | 0 | 9 | 0 | 1 | 0 | 10 | 6 |
| form | 0 | 20 | 0 | 4 | 0 | 24 | 8 |

The tables have 120 rows, each of which is a premise or a group of similar premises. Kinds, classes, verdicts and the column *up to* follow [note 000001](../../000001-threshold-ml-dsa/lean/LAWS.md#how-the-table-is-made): a row is *proved* by a named theorem, *run* by a test or a script, *outside* if it concerns a standard library, only *read*, or *none* if it is an assumption or a duty; it *holds*, within the named scope if there is one, or is *ideal* up to the thing named. Here every game counts as ideal. Among that note's entries for *up to*, *tables* means that random or chosen tables stand for the hashes, *host* a duty of the host or the caller, and *build* that the clause is read in one build. To its entries we add *assumption*, a hard problem; *time*, the running time of a reduction or of the code; *game*, a condition of the model's game; and *cases*, the cases that a test runs.

Classes and verdicts are readings. [premises.txt](ties/test/premises.txt) lists the premises on calls that a program finds in the statements; the other rows, such as those on games, builds, callers and clones, come from reading the statements and the sources. Proved claims that *controls* take as premises have no row; a control is a theorem that shows a claim to fail for altered code, or without one of its premises or terms. No test shows that the tables are complete.

The column *folder* names a folder of [ties/VrfRefine](ties/VrfRefine). A name that ends in Hash is the tie of a hash module, and one that ends in Raw plays the games with SHAKE as a random oracle on strings. Names in code font are items of the crate or Lean definitions and theorems, most of them in the row's folder, where THEOREMS.md states each listed theorem in words. A *table* of the model's oracles fixes an answer for each point, and in each design's tie `Computes` says that the calls to the hash module return the answers of a given table. The *clauses* of such a definition are its fields. G denotes the random oracles on strings, and L the number of bytes in an answer.

`Caps` and `Meets`, from [note 000001's model of quantum attackers](../../000001-threshold-ml-dsa/lean/README.md#how-does-a-statement-read), bound an attacker's quantum queries, its rounds and its classical calls. [`Truth`](Vrf/Core/Statement/Scheme.lean) gives a true output for each string offered as a key and each input, as a function of the oracles' tables that draws no randomness. The games *under any key* read only the verifier, and in them the attacker makes every key. A *fork* is a pair of proofs for one key and input that are accepted with different outputs. A *witness* is an instance that meets the premises, and a *pin* of a tie is a theorem which shows that a game reads the translated calls. A *replay* is a run of a crate's test vectors on its translation.

Many rows lean on the tie of [`vrf-primitives`](../code/primitives/README.md), the crate of building blocks that the other five share, whose [statement](ties/VrfRefine/Primitives/Statement.lean) defines the following. `Took` says that a state of SHAKE has absorbed a given input, and `Gives` that a stream has given a stated number of its first bytes. `Permutes`, `Rounds` and `Lawful` are the laws of the crate's three traits: `Permute`, which is Keccak-f[1600] on eight states, `Block`, an AES block with its rounds, and `Lane`, one of the five lanes of Ascon's state read as 64 elements of a ring.

## All ties

Charon and Aeneas are the tools that translate Rust to Lean, and *the translator* is [the script of note 000001](../../000001-threshold-ml-dsa/code/tools/README.md) that runs them and edits their output. [Rust/Std](../../000001-threshold-ml-dsa/lean/ties/Rust/Std) is the folder of that note's ties that holds its models of Rust's library.

| Premise | Kind | Class | Verdict | Up to | What stands behind it |
|---|---|---|---|---|---|
| the translation means what the source means | form | run | holds | build | Charon, Aeneas and the translator are trusted; each crate's vectors are played on its translation |
| overflow checks on, debug assertions off, x86-64 | form | run | holds | build | no checked operation fails in a claim; `ties/test/release.sh` runs the tests in release builds |
| Aeneas's models of integers, arrays, slices, vectors and ranges | model | run | ideal | allocation, stack | note 000001's [library-run.sh](../../000001-threshold-ml-dsa/lean/ties/test/library-run.sh) plays part of them against Rust, and the runs on vectors play those that the crates call |
| values are not read after `Drop` erases them | form | read | holds |  | the borrow checker; the translations omit these calls, and a unit test for each type reads its fields after `erase`, which `Drop` calls in one line |
| `set_flags!`, which is empty in the translations, changes no value | form | run | holds | build | it writes only the register MXCSR, which integer code does not read; the vectors pass on the builds and on the translations |
| note 000001's models in Rust/Std | model | run | ideal | allocation | its crate [model-test](../../000001-threshold-ml-dsa/code/common/model-test), and the runs on vectors |

## Lattice VRF

These rows belong to [the tie of `lattice-vrf`](TIES.md#lattice-vrf). Theorems 4 and 5 of [the design's proofs](../designs/d-lattice/proofs.md#6-pseudorandomness) are on pseudorandomness and on altered proofs.

`Views` holds the clauses of `Computes`, one for each call of the hash module. The *leak* is what [the specification](../designs/d-lattice/SPEC.md#constant-time) lets a constant-time prover show, and the games on honest owners hand it to the attacker beside each proof. The theorem `anySeed` is uniqueness for the code when the attacker chooses the seed from which the key is made. `Cached` says that the cache of shared matrices returns what its initialiser returns, and `Wide` that words have 64 bits. `Precise` says that a rule for the steps of the prover's [walk](../designs/d-lattice/SPEC.md#7-proving), by which it builds its response, meets the precision of the specification, and `ProvesBy` that the code proves as the model does under that rule. `Ext` and `Cache` are the classes, in Models.lean and Models/Cache.lean of [the translation](ties/VrfRust/LatticeVrf), whose fields stand for the calls of the hash module and of the cache.

| Folder | Premise | Kind | Class | Verdict | Up to | What stands behind it |
|---|---|---|---|---|---|---|
| LatticeVrf | `Computes` (`Views`, 5 clauses), on calls | law | proved | holds |  | `joins`, at SHAKE128 |
| LatticeVrf | the five calls into `vrf-primitives`, under `Took` and `Gives` | law | proved | holds |  | `shake_refines` of the tie Primitives |
| LatticeVrf | `Computes` for every table, in the games | law | proved | ideal | tables | a witness for each table; SHAKE128 is one table |
| LatticeVrf | SHAKE128 is a random oracle, in the games | game | none | ideal | tables | the sponge's loss is left out; [proofs.md](../designs/d-lattice/proofs.md) bounds it by about 2^-4 after 2^64 proofs, against quantum calls to an ideal permutation |
| LatticeVrf | module-LWE, in Theorems 4 and 5 | game | none | ideal | assumption, time | named advantages at named reductions, whose calls are counted and whose time is not |
| LatticeVrf | `Caps`, `Meets`, `Truth`, and the leak beside each proof; in Theorems 4 and 5, at most 2^64 requests and no corruption | game | none | ideal | game, time | conditions of the model's games; no claim says that the code's timing shows no more |
| LatticeVrf | a seed is uniform and secret, but in `anySeed` and under any key | condition | none | ideal | host | the caller's duty |
| LatticeVrf | `Cached` | law | outside | holds |  | `LazyLock` returns what its initialiser returns; four lines of `cache.rs`, read |
| LatticeVrf | `Wide`, in the games | condition | outside | holds | build | 64-bit targets (`wide_iff`) |
| LatticeVrf | `Precise`, `ProvesBy`, in the games | condition | proved | holds |  | `proves` |
| LatticeVrf | `Ext` and `Cache` in Models | model | read | holds |  | each call is the field of its name |
| LatticeVrf | `black_box`, `reverse_bits`, `div_ceil` | model | run | holds |  | Rust/Std of note 000001; `ties/test/lattice-vrf-run.sh` runs them on the vectors |
| LatticeVrf | ranges, indexing, copies and clones of slices and vectors, bytes of integers, shifts, casts, wrapping and overflowing arithmetic | model | run | holds |  | Aeneas's library; the same replay, and `ties/test/library-run.sh` of note 000001 for some of them |
| LatticeVrf | `traits.rs`, `Clone` of keys, the derived `Debug` and `Hash` | form | run | holds | cases | `tests/api.rs`: a printed secret key shows eight bytes of the public key alone, and clones prove, evaluate and verify alike; the derived traits are read, and no translated call uses them |

## Table VRFs

[The tie of `table-vrf`](TIES.md#table-vrfs) covers three schemes on numbered inputs, the *slots*. Two are *the trees*, the Merkle table and the [chain tree](../designs/d-hash/README.md#1-the-chain-tree), and the third is the [spend-on-win lottery](../designs/d-hash/README.md#3-the-spend-on-win-lottery). The draws of the lottery hash a *beacon*, a public random value that comes after the key is registered. They mark some slots as *candidates* for a win, and on a candidate that wins the *owner*, who holds the secret key, makes a *claim*, an output with its proof. The *layout* is the chain tree's assignment of slots to positions on its hash chains. The *terms* are what the owner of a lottery registers before the beacons, namely its windows of slots and a cap on its rate of winning, and an *account* is an identity on a ledger that holds stake and registers a key. An encoded key binds none of the three, so the protocol must fix them.

`Spells` says that each point of the model's oracle is sent to the string that the crate hashes, and `IsTerms` and `IsRate` that terms and rates of the crate are those of the model. The *pin on claims* is [`lottery_calls`](ties/VrfRefine/TableVrf/Pins.lean#L134), which shows that the lottery's keys, claims and verdicts in the games are those that the crate's calls return. Among its premises, `Handed` says that the crate gets the beacons from the start up to a slot, and `Reaches` follows the owner's calls for the next candidate up to that slot.

| Folder | Premise | Kind | Class | Verdict | Up to | What stands behind it |
|---|---|---|---|---|---|---|
| TableVrf | `Computes` (15 clauses) | law | proved | holds |  | `TableVrfHash.joins`, with SHA-256 as the hash |
| TableVrf | SHA-256 is a random oracle, in the games | game | none | ideal | tables | [`met`](ties/VrfRefine/TableVrf/Witness.lean#L89) gives calls for every hash; forks of the trees also reduce to collisions at each fixed hash; no string of a scheme extends another, against length extension |
| TableVrf | a seed is uniform and serves one key, under the registered layout, terms and account | condition | none | ideal | host | the caller's duty |
| TableVrf | `Caps`, `Meets`, `Truth`: the counts of a quantum attacker, and a true output with no draw; no corruption in the lottery's game on pseudorandomness, and all keys before the beacons in its game on bias | game | none | ideal | game | conditions of the model's games on the attacker |
| TableVrf | `Spells`, and the map of the lottery's points | condition | proved | holds |  | [`spells`](ties/VrfRefine/TableVrf/Witness.lean#L103) |
| TableVrf | a slot is below 2^20; a proof has 20 or 10 siblings | condition | proved | holds |  | `slots`, the parsers and the provers give it; the fields are private |
| TableVrf | `IsTerms`, `IsRate` | condition | proved | holds |  | `Registers`: each constructor gives it; the fields are private |
| TableVrf | `Agrees`: the beacons handed over are those of the model | condition | none | ideal | host | [`supplied`](ties/VrfRefine/TableVrf/Witness.lean#L111) meets it; that beacons are authentic is the caller's duty, and the bound on bias has a term in the chance μ of a beacon's likeliest value |
| TableVrf | `Handed`, `Reaches`: the beacons and the run of an owner in the pin on claims | condition | proved | holds |  | [`reached`](ties/VrfRefine/TableVrf/Pins.lean#L159) |
| TableVrf | `Debug` and `Display`, `Hash` of slots, `==` and `Clone` of errors do what they say | form | run | holds |  | no translated call uses them; `tests/traits.rs` checks that seeds, secret keys and candidates print no secret in either form of `Debug`, and that values which differ print differently |
| TableVrf | with the feature `portable` the plain compression function stands for its builds for BMI2, AVX2 and AVX-512 | form | run | ideal | build | the same source under other target features; the test `every_version_agrees` runs each branch that the processor supports on 1,000 blocks |
| TableVrf | the features that pick a build are those of the processor | form | read | ideal | build | three calls of `is_x86_feature_detected` in `src/sha256/x86.rs` |
| TableVrf | `reserve`, `is_empty`, `black_box`, `ilog2`, `trailing_zeros`, `wrapping_neg` | model | run | ideal | allocation | the models of note 000001, with cases in its `model-test` |

## Ascon VRF

These rows belong to [the tie of `ascon-vrf`](TIES.md#ascon-vrf), whose hash module is called `oracle`. The crate hashes the leaf commitments of a proof in eight parts, each with a stream of SHAKE128 of its own, and these are the *lanes of SHAKE128*, which are not the lanes of Ascon's state. The [*listing game*](../designs/d-symmetric/proofs.md#4-the-ascon-and-aes-modes-on-ideal-primitives) is played on the keyed function alone, with no proofs. The attacker sees the public key and requests values, and it wins if the list that it hands in at the end holds the first 128 bits of the key, which are two 64-bit lanes, or if it guesses a value rightly before that value is shown. The theorems `hides` and `hidesAll` bound pseudorandomness for one user at one parameter set and for m users who prove under any of the crate's three, and the *tester* is the attacker in their games. `Wires` is the crate's lane with one element of GF(2^128) in place of each bit. `Fips204.Keccak` and `Faest.aes` are the adapters of notes [000001](../../000001-threshold-ml-dsa/lean/README.md) and [000006](../../000006-faest/lean/README.md) that call the SHAKE and AES of [note 000014](../../000014-standards/README.md).

| Folder | Premise | Kind | Class | Verdict | Up to | What stands behind it |
|---|---|---|---|---|---|---|
| AsconVrf | `Computes` (19 clauses) | law | proved | holds |  | `AsconVrfHash.oracles_join`, at the tables of FIPS 202 and FIPS 197 |
| AsconVrf | the uses of SHAKE256 and the lanes of SHAKE128 are independent random oracles, and AES-128 and AES-256 are ideal ciphers, in the games | game | none | ideal | tables | `Witness.computes_met` gives calls for all tables; `hashes_separate` and `Coded.OnBytes` keep the points apart; `AsconVrfRaw.carries` passes to whole streams |
| AsconVrf | the listing game on Ascon's permutation is hard, for pseudorandomness | game | none | ideal | assumption, time | `hides` and `hidesAll` (for m keys) reduce to it and count the values, guesses and list of the reduction, but not its own calls of hashes and ciphers |
| AsconVrf | a game runs at one parameter set | condition | none | ideal | host | `AsconVrfRaw.allSets` lifts this for wrong outputs and forks, and `hidesAll` for pseudorandomness |
| AsconVrf | no user is corrupted, for pseudorandomness | condition | none | ideal | host | the games of `hides` and `hidesAll` give no secret key to the tester |
| AsconVrf | the calls of `vrf-primitives` (Ascon's layers, lanes of words, the field product), and `Lawful` for `Wires` | law | proved | holds |  | `Primitives.ascon_refines` and `field_refines`, whose premises hold here too; `wires_lawful` in Proof/AsconWires.lean |
| AsconVrf | a key is made from 33 uniform bytes, used for that key alone | condition | none | ideal | host | the caller's duty |
| AsconVrf | the prover's key comes from `SecretKey::from_bytes` (`Made`) | condition | read | holds |  | the fields are private, and `try_from` calls it (`Generates`) |
| AsconVrf | a proof handed to `verify` comes from `Proof::from_bytes` or from the prover | condition | read | holds |  | the fields are private, and `reparses` joins the second case to the first |
| AsconVrf | the portable backend stands for the backend with AES-NI, PCLMULQDQ and SSE2 | form | run | ideal | build | the tests that compare both, and the vectors on both |
| AsconVrf | `Debug`, `Display`, `Hash` and `Error` are left out | form | run | holds |  | `tests/traits.rs` and a unit test in `src/vrf.rs` |
| AsconVrf | `BACKEND` names the backend, and is in no claim | form | read | holds |  | one string in each backend, which no other call of the crate reads |
| AsconVrf | `truncate`, `black_box`, `count_ones`, `trailing_zeros`, `wrapping_neg`, `div_ceil` | model | run | ideal | allocation | the models of note 000001, which the cases of its `model-test` play |
| AsconVrfHash | `Rounds`, for the crate's `Block` | law | proved | holds |  | `rounds` in Proof/Ciphers.lean |
| AsconVrfHash | a cipher state comes from `aes128` or `aes256` | condition | proved | holds |  | `Ciphers` speaks of the states that these calls return |
| AsconVrfHash | the calls of `vrf-primitives` meet their claims | law | proved | holds |  | VrfRefine.Primitives, whose premises hold here too |
| AsconVrfHash | `Fips204.Keccak` and `Faest.aes`, which call note 000014, are FIPS 202 and FIPS 197 | form | run | holds |  | the vectors of note 000014, `Witness.known_answers`, `Primitives.aes_vectors`, `Primitives.Witness.empty_digest` and `ties/test/primitives-run.sh` |
| AsconVrfHash | the module translated alone is the one that the other translation leaves out | form | run | holds |  | one source and one run of `translate.py`; `Witness.crate_reads` names each call of `crate`; `ties/test/ascon-vrf-run.sh` plays both together, joined in the same way |
| AsconVrfHash | the portable `Block` stands for the one with AES instructions | form | run | ideal | build | the tests that compare both backends |
| AsconVrfRaw | `Computes` at the tables of G | law | proved | holds |  | `standard` and `premises_met`: the crate's module meets it at the first L bytes of SHAKE |
| AsconVrfRaw | SHAKE256 and SHAKE128 are independent random oracles, and AES-128 and AES-256 are ideal ciphers | game | none | ideal | tables | the two share one permutation; [note 000001](../../000001-threshold-ml-dsa/proofs/sponge.md) puts the sponge's generic loss at about Q²/2^256 for Q classical calls, where SHAKE128 takes more than one block, as it does on the leaves' commitments, and [treats quantum ones apart](../../000001-threshold-ml-dsa/proofs/quantum-lift.md#7-what-does-not-lift) |
| AsconVrfRaw | the listing game is hard at the named reduction (`hides` and `hidesAll`) | game | none | ideal | assumption, time | as in AsconVrf: the reduction's own calls of hashes and ciphers are not counted |
| AsconVrfRaw | the caller's 33 bytes for a key are uniform | condition | none | ideal | host | key generation draws them outside G |
| AsconVrfRaw | the other premises of AsconVrf and AsconVrfHash | form | read | ideal | host, allocation, build | the games run the same calls, so the rows of those folders stand here with their verdicts |
| AsconVrfRaw | no user is corrupted (`hides` and `hidesAll`) | condition | none | ideal | host | as in AsconVrf |

## Ascon ring VRF

In [the tie of `ascon-ring-vrf`](TIES.md#ascon-ring-vrf), a proof hides its owner's key in a list of public keys, the *ring*, whose owners are the *members*. The code has two *suites*, which expand a proof's seed tree and challenges with SHAKE128 or with AES. *Ascon's mode* is the design's [keyed function](../designs/d-ring/README.md#2-the-function), whose key is two 64-bit lanes and a half lane k3, which the crate keeps in a 64-bit word. [Section 2 of the proofs](../designs/d-ring/proofs.md#2-theorem-1) defines what the rows call collisions, commitment and pseudorandomness of the mode. A collision is a pair of keys that take one value at one point, commitment binds a point and a value to one key, and pseudorandomness is that of a weak PRF. A *named program* is a reduction that the statement writes out, and a *request* is a call on an honest member for a value or a proof. The *work* of an attacker with c classical queries and q quantum ones in D rounds is (√c + 2√(qD))². `Loaded` says that a value of the crate holds a ring of 1,024 keys with its hash, `Family` that given calls meet `Computes` at every table, and `crate` puts the translated hash module in the place of such calls.

| Folder | Premise | Kind | Class | Verdict | Up to | What stands behind it |
|---|---|---|---|---|---|---|
| AsconRing | `Computes` (14 clauses) | law | proved | holds |  | `AsconRingHash.hashes_join`, in each suite |
| AsconRing | SHAKE128 is a random oracle on each string, in the games | game | none | ideal | tables | `family_met` gives calls for all tables; `calls_cut` names the strings, and `own` cuts the tables from them; AsconRingRaw plays the classical games of the SHAKE suite on strings |
| AsconRing | AES-128 and AES-256 are ideal ciphers, in the games of the AES suite | game | none | ideal | tables | `aesOwn` puts AES among the permutations; `drawn_met` gives calls for all draws |
| AsconRing | collisions, commitment and pseudorandomness of Ascon's mode, in the classical bounds of the SHAKE suite | game | none | ideal | time of the named programs | [proofs.md](../designs/d-ring/proofs.md), section 3; the reductions' time is argued, not proved, and their encoder is the crate's `to_bytes` |
| AsconRing | ε_twin and ε_tell of Ascon's mode, in the bounds against quantum queries and in all bounds of the AES suite but correctness | game | none | ideal | time of the named programs | [proofs.md](../designs/d-ring/proofs.md), section 5. ε_twin is for listing a value that two keys fit, which has no efficient test, and ε_tell is for pseudorandomness with tests of keys in superposition. The budgets count calls of hashes and ciphers and not evaluations of Ascon-p, so both terms are small only for attackers too slow to search the keys. [`LandsIdeal`](Vrf/Ring/Quantum/Statement/Headline.lean#L109) bounds both in the model for an ideal permutation, the second for 2^29 members and 2^65 requests. The classical bound of `aesAnyKey` counts the proof system's calls alone, and its program for ε_twin has a budget once all calls are counted (`figured`) |
| AsconRing | a key proves, and a verifier accepts, in one suite only | condition | none | ideal | host | the caller names the suite in each statement |
| AsconRing | members are fixed at the start and not corrupted, and a prover's error reads as the empty string | condition | none | ideal | game | the conditions of the model's theorems |
| AsconRing | at most 2^94 requests, and goals that more accepted outputs do not spoil (`Grows`), in the classical bounds of the SHAKE suite | condition | none | ideal | game | the conditions of the model's theorems |
| AsconRing | few requests, in the other bounds on honest members | condition | none | ideal | host | `figured` gives 2^-6 for hiding at 2^32 requests and the work 2^80, and 2^-20 at 2^20 and 2^64; left-or-right anonymity and pseudorandomness pay it twice; `hiding_ends` and `sides_end` show where it passes 1 |
| AsconRing | `Permutes` for the batch of Keccak states, `Lawful` for lanes over the field | law | proved | holds |  | `AsconRingHash/Proof/Batch.lean`, `AsconRing/Proof/Wires.lean`, on the tie of `vrf-primitives` |
| AsconRing | `crate` joins the two translations, type by type | form | run | holds |  | `ties/test/ascon-ring-run.sh` plays it |
| AsconRing | `Debug` and the derived `Clone`, `==` and `Hash` do what they say | form | run | holds |  | `tests/traits.rs` and a unit test of `keys.rs`, byte by byte |
| AsconRing | the hash module's calls of `vrf-primitives` | law | proved | holds |  | the tie of that crate, by `Primitives.Steps` |
| AsconRing | `Loaded` (`Parsed` in pins); the top half of k3 is zero; a proof is parsed or made by the prover | condition | proved | holds |  | `loads`, `parses` and `proves` give them; the fields are private |
| AsconRing | keys and coins are uniform bytes | condition | none | ideal | host | the caller supplies them |
| AsconRing | the feature `portable` stands for the x86 backend | form | run | ideal | build | the tests of `backend/` on each kernel that the processor has, and the vectors on both builds |
| AsconRing | `black_box`, `count_ones`, vectors that grow | model | run | ideal | allocation | the models of note 000001; `count_ones` is in its `model-test`, and the replay runs them all |
| AsconRingRaw | `Family`: the calls compute the tables of G | law | proved | holds |  | `Witness.crate_at_shake` at SHAKE128, from `AsconRingHash.hashes_join`; `family_met` for every G |
| AsconRingRaw | SHAKE128 is one random oracle on strings, in the games | game | none | ideal | tables | [note 000001](../../000001-threshold-ml-dsa/proofs/sponge.md#1-five-functions-on-one-permutation) puts the sponge's generic loss at about Q²/2^256 for Q classical calls of the permutation, which exceeds the smallest terms here. It counts all calls, also where a bound here counts one kind |
| AsconRingRaw | all members and verifiers use the SHAKE suite | condition | none | ideal | host | the crate accepts both suites under the same keys |
| AsconRingRaw | the 20 bytes of a key and the 60 bytes of coins are uniform and apart from G | condition | none | ideal | host | the caller supplies them |
| AsconRingRaw | `Cutter`: how outputs are cut into the model's answers | condition | proved | holds |  | the claims hold for all cutters, and one only moves bits (`cutter_exists`) |
| AsconRingRaw | the bounds on honest members are without corruption, for at most 2^94 requests, the goals in the bound on bias meet `Grows`, and a prover's error reads as the empty string | condition | none | ideal | game | as in AsconRing and in Vrf/Ring |
| AsconRingRaw | collisions, commitment and pseudorandomness of Ascon's mode | game | none | ideal | time of the named programs | as in AsconRing |

## Ascon rotation

[The tie of `rotatable-vrf`](TIES.md#ascon-rotation) is for [key transparency](../designs/d-sys-transparency/proofs.md). A server files entries for names in a Merkle prefix tree, the *directory*, each at a position called its *label*, which a keyed form of Ascon's permutation (Ascon-p), or its inverse, computes from the name. A *lookup* answers a client's query for a name. A *rotation* replaces the key and begins a new *generation*, and generations are numbered from 0. A *row* of a rotation pairs an old label with a new one, and is *true* if the new label is the one that the crate's call `relabel` computes from the old under the two keys. Keys have 128 bits, or 136 for *long keys*. The number `cap` is the length in bits of an answer in the model's table, and is unrelated to the cap of the lottery.

`Builds` says that the circuit of a rotation has the stated shape and accepts exactly the rows of [Lemma 1](../designs/d-sys-transparency/proofs.md#2-rotatable-permutations). `IsPub` and `IsSecret` match keys of the crate with those of the model, and `Keeps` says what the prover of a rotation keeps from one piece of the list of rows to the next. `Reads`, `Draws` and `Fails` describe the caller's inputs and its generator, which fills a buffer or returns an error, and `Rotates` says that the prover of a rotation returns the model's proof on true rows. `Complete` says that honest proofs are accepted unless the table *stalls*, that is, unless at some digest all 2^32 counters of the prover's search fail.

The other claims on games say, up to stated terms, that there are no forks (`Unique`), that two names share a label only if they share a hash (`Apart`), that no audited row holds one of a name's two labels without the other (`Moves`), that proofs hide the keys from a *client* that orders them (`Hidden`), and that the directory meets [Theorem 2](../designs/d-sys-transparency/proofs.md#2-rotatable-permutations), on privacy against an attacker, the *thief*, who may steal keys (`Private`). `InRom` states a claim for calls that compute each table, and `OnShake` at SHAKE with the crate's own module. Three quantities stay as terms: the chance that a reduction finds two keys that agree at the hash of a seed (`binds`), the chance that a query of the client holds the keys beside simulated proofs (`recovers`), and the advantages against keyed Ascon-p (`tells`). `Short` and `Fits` bound the strings that are hashed.

| Folder | Premise | Kind | Class | Verdict | Up to | What stands behind it |
|---|---|---|---|---|---|---|
| Rotatable | `Computes` (18 clauses) | law | proved | holds |  | `RotatableHash.joins` for the crate's own functions, and `served` for every table |
| Rotatable | `2 ^ 25 ≤ cap` | condition | proved | holds |  | SHAKE has answers of any length; direct proofs cover at most 2^16 labels |
| Rotatable | `Builds` | condition | proved | holds |  | `Vrf.Transparency.Bytes.builds` |
| Rotatable | `IsPub`, `IsSecret`, `Keeps` | condition | proved | holds |  | each constructor gives it and each call keeps it; the fields are private |
| Rotatable | `Reads`, `Draws` | law | read | holds |  | the caller's `AsRef` and `CryptoRng` return |
| Rotatable | `Fails` | law | read | holds |  | the caller's `CryptoRng` returns its error at the length that the crate asks for; `Witness.short_fails` |
| Rotatable | true rows (`Rotates`) | condition | read | holds |  | the caller relabels with `relabel`; `total` covers false rows |
| Rotatable | intrinsics equal the portable code | form | run | ideal | build | `arch::tests`, and all vectors under the three builds of the README, of which `release.sh` runs the native and the portable one |
| Rotatable | untranslated trait impls: derived `Debug`, `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Hash`; `Debug` of `SecretKey` and `Gf128`, `==` of `Gf128`, `Display` and `Error` of `Error` | form | run | holds |  | `tests/traits.rs` and `field::gf128::tests`, but for `Debug` of `Gf128`, which is read; no translated call uses them |
| Rotatable | `black_box`, `wrapping_neg`, `div_ceil`; `clear`, `pop`, `reserve`, `truncate` of `Vec`; `clone` of `Option` | model | run | ideal | allocation | Rust/Std of note 000001; `ties/test/rotatable-run.sh rotation` runs them |
| Rotatable | the feature `portable`, overflow checks on | form | run | holds | build | the tests pass in three builds |
| Rotatable | field and Ascon of `vrf-primitives` | law | proved | holds |  | `Primitives.field_refines`, `ascon_refines` |
| Rotatable | SHAKE128 and SHAKE256 as independent random oracles (`InRom`) | game | none | ideal | tables | `separates`: distinct calls have distinct pairs of function and text; RotatableRaw plays all games but `Private` on strings |
| Rotatable | `binds` is small | game | none | ideal | (q + 2)²/2^320, or /2^312 for long keys | q counts the evaluations of Ascon-p by the attacker and the extractor, and 4m² more for m proofs, which the games do not count; `Vrf.Transparency.Ideal.Binding` gives the figure for an ideal permutation, and no theorem applies it to `binds` |
| Rotatable | `recovers` is small | game | none | ideal | time | for clients that pass keys on unread; keys are hard to find from public keys and labels |
| Rotatable | `tells` is small | game | none | ideal | time | keyed Ascon-p as a weak PRF, for attackers with few evaluations of it, which the game does not count |
| Rotatable | a thief gets the key without its seed (`Private`) | condition | read | holds | one proof | the seed is public: a rotation shows it, and for generation 0 a lookup with no name |
| Rotatable | one size of key in a directory (`Unique`, `Apart`, `Moves`, `Private`) | condition | none | ideal | host | the 56 bytes of a public key omit the size, which the caller fixes |
| Rotatable | fresh uniform coins, and true rows (`Hidden`, `Private`); uniform bytes for keys (`Private`) | condition | none | ideal | host | the caller's generator and its use of `relabel` |
| Rotatable | SHAKE does not stall (`OnShake Complete`) | game | none | ideal | tables | as a random oracle: `seldom_all` and `Play.figure` give 2^-128 |
| RotatableHash | `Short`, `Fits` | condition | proved | holds | strings of 2^20 words | the callers' proofs give them |
| RotatableHash | SHAKE of `vrf-primitives` | law | proved | holds |  | `Primitives.shake_refines` |
| RotatableHash | `384 ≤ cap` | condition | proved | holds |  | the claims on the crate take 2^25 ≤ cap |
| RotatableRaw | SHAKE128 and SHAKE256 are two independent random oracles | game | none | ideal | tables | oracles from strings to L bytes, for any L with cap ≤ 8 L. Both functions run on one permutation, and the bounds leave out the sponge's generic loss, which [note 000001](../../000001-threshold-ml-dsa/proofs/sponge.md#1-five-functions-on-one-permutation) puts at about Q²/2^256 for Q classical calls of the permutation, where SHAKE128 takes more than one block, as it does on a rotation's rows |
| RotatableRaw | `Computes` at the table of each oracle | law | proved | holds |  | `premises_met`: met for every oracle, and by the crate's own functions at the first bytes of SHAKE |
| RotatableRaw | `2 ^ 25 ≤ cap ≤ 8 L` | condition | proved | holds |  | SHAKE has answers of any length; `short_fails` shows that the second bound is needed |
| RotatableRaw | the server draws uniform coins and proves true rotations alone (`code_hides`) | condition | none | ideal | host | as in Rotatable |
| RotatableRaw | `binds` and `recovers` are small at the reduction | game | none | ideal | assumption, time | as in Rotatable |

## Primitives

In [the tie of `vrf-primitives`](TIES.md#primitives), `Took8` and `Gives8` are `Took` and `Gives` for eight streams of SHAKE128 at once, `Keyed` says that round keys give a stated permutation, and `Sums` that an unreduced value holds a stated sum in GF(2^128). `Clones` says that the derived clones copy, where the clone of an entry does.

| Folder | Premise | Kind | Class | Verdict | Up to | What stands behind it |
|---|---|---|---|---|---|---|
| Primitives | `Permutes` | law | proved | holds |  | `Shake8.portable`, for `Portable`; the tie `AsconRingHash` proves it of its crate's portable build |
| Primitives | `Rounds` (5 clauses) | law | proved | holds |  | `Aes.portable`, for `u128`; `AsconVrfHash` likewise |
| Primitives | `Lawful` (5 clauses) | law | proved | holds |  | `Ascon.words`, for `u64`; `AsconRing` and `AsconVrf` prove it of their lanes over fields |
| Primitives | `Fips204.Keccak`, `Faest.aes` and `Vrf.Ascon`, which call note 000014 or are proved equal to it, are FIPS 202, FIPS 197 and the permutation of SP 800-232 | form | run | holds |  | the vectors of note 000014, `Witness.empty_digest`, `aes_vectors`, `ascon_vector` (one value) and `ties/test/primitives-run.sh` |
| Primitives | `Took`, `Gives`, `Took8`, `Gives8`, `Keyed`, `Sums` | condition | proved | holds |  | each constructor gives it and each call keeps it; the fields are private |
| Primitives | the clone of an entry copies, in `Clones` | law | proved | holds |  | `Clones.portableKeys` and `Clones.words`, for `u128` and `u64` |
| Primitives | the same, for the blocks and lanes of other crates | law | read | holds |  | each derives `Clone` with `Copy`; `Copy` alone does not give the law (`Witness.zero_clone_breaks`) |
| Primitives | the source that is read is the source of each build | form | run | holds |  | the crate has no condition on the build outside `mxcsr` (`ties/test/cfg-lean.py`, which `check.sh` compares with its list) |
| Primitives | the same source compiled with AVX2 or AVX-512 gives the same values | form | run | ideal | build | `ties/test/release.sh`, with all instructions of the processor; `ascon-ring-vrf`, which compiles `keccak8::permute` so, compares it with the plain build |
| Primitives | rotations, casts, indexing by ranges, `next` of ranges, clones of arrays, `assert!` | model | run | holds |  | Aeneas's library; the replay runs these models on the crate's vectors and refusals |
