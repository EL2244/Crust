# What five ledger designs assume, and what a payment costs in each

These notes try many replacements for the jobs that curves do in [Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, and assemble some of them into whole ledgers. What does such a ledger rest on, and what does a payment cost? This page answers for five of [our twelve designs](../../11-designs.md). It then takes the jobs one at a time, and prices the other constructions in these notes for each.

One choice divides the five. Three use recursive proofs, as Tachyon does, and assume that witnesses can be extracted from them. The other two keep the random oracle out of their circuits and prove extraction, against classical attackers. That earns them a concrete bound on counterfeiting, of 111 to 120 bits, from collision resistance and ideal oracles. It costs them 0.4–0.6 kB of digests on chain for every payment: [seven of 59 bytes](flat-parameter-set.md) in one, and [ten of 60](logged-design.md) in the other.

The totals differ less than one might expect. In a busy block, a payment with two inputs takes 0.47–1.03 kB, against [0.77–0.97 kB for Tachyon](../../conventions.md#tachyons-sizes). Add a *memo*, the encrypted message that tells the payee of their new coin, or *note*, and with ML-KEM-1024 all five come to 2.3–2.7 kB. In such a block the ciphertexts outweigh the proofs.

None of the five has all of [Tachyon's features](../../goals.md), and at the parameters priced here, none has a complete proof of privacy.

## The five designs

In every design, a small *device* holds the seed and approves a payment, and an untrusted *host* computer makes the *wallet proof*. One *block proof* then stands in for the wallet proofs in a block.

All five check sums and approvals inside these proofs. So an argument that no value is created must begin by *extracting* the witness, the notes and amounts behind each accepted proof. For a single hash-based proof, that is routine in the random-oracle model. But a proof that verifies another has to compute its Fiat–Shamir hash in a circuit, which leaves the model: [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that it has no general succinct argument for computations that call the oracle. The first three designs assume extraction, as is usual for [recursive proofs](../../07-recursion.md).

**[The recursive design](recursive-design.md)** uses hash-based proofs that anyone can merge. As in Tachyon, the *nullifier* that marks a note as spent changes with each *epoch* of the chain, so validators can prune old ones. Proofs can be *lifted* to a newer ledger state, and *rerandomized* so that they cannot be linked to the originals. We add a Merkle tree of notes. There is a 128 kB variant and an 81 kB variant, named for their mergeable proofs.

**[The prime design](prime-design.md)** keeps Tachyon's layout and most of its roles, on the recursive design's 128 kB proofs. The name is the prime mark, as in $x'$.

**[The lattice-node design](lattice-node-design.md)** follows Tachyon's architecture, and merges proofs with our Module-SIS folding scheme. The block proof is hash-based. Our figures are for [its prototype](lattice-folding-build.md).

**[The flat design](flat-design.md)** has no recursion. Each wallet proof leaves on chain the digests from which its challenges are derived. Validators ask the oracle themselves, and the block proof checks the rest, so no circuit calls an oracle. Our figures are for [its shorter proofs](../short-proofs/shorter-proofs-priced.md).

**[The logged design](logged-design.md)** extends the flat design in two stages. In the *first stage*, the device approves by proving that it knows an AES key. A one-way switch starts the *second stage*, in which proofs can be merged and each merge leaves its digests in a public log. Neither design can lift or rerandomize a proof.

## What each design rests on

A ledger must protect funds in two ways. *Supply integrity* means that no value is created. *Spend authority* means that only approved spends pass, and its failure is theft. The table gives the main assumptions. All five also assume *correct circuits*, whose constraints express the stated relation; we mostly test this rather than prove it.

| Design | Supply integrity rests on | Spend authority adds |
|-|-|-|
| [Recursive](recursive-safety-statements.md) | Extraction, the hashes, and that nobody finds the simulation trapdoor (below) | Our hash-based signature |
| [Prime](prime-design.md) | Extraction and the hashes | The same signature |
| [Lattice-node](lattice-folding-build.md) | Extraction, the hashes, Module-SIS, Ring-SIS for its digests of sets, and two assumptions on the block proof | Our variant of ML-DSA-87 |
| [Flat](flat-ledger-premises.md) | Ideal oracles and collision resistance | SLH-DSA |
| [Logged](logged-design-premises.md) | Ideal oracles and collision resistance | AES-256 and a pseudorandom function (PRF) |

The *transparent* coins, Zcash's public ones, must be sound too. The recursive and prime designs, for example, need the identifier of each transparent input to be used only once. In the logged design, the rules for a payment that uses only such coins are a sketch.

### Where extraction is assumed

The assumption is that an efficient extractor terminates and returns witnesses at any depth of recursion. It must do so without the honest devices' seeds, even when the attacker can ask those devices for signatures, and [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that in the standard model no succinct argument allows this for every signature scheme. In the recursive design it must also extract from the inner proofs that a wallet makes in a second proof system. Since the sums and signatures are inside the proofs, this is close to the conclusion. What the theorems add is that the ledger's rules fit together: given the witnesses, value balances and spends are signed, up to exceptions such as a hash collision. They give no figure in bits.

The recursive design makes two further assumptions. To argue privacy, it lets a simulator prove anything by showing a certain hash preimage, the *simulation trapdoor*. This is the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). The target is a public constant, hashed from the chain's identifier, since anyone free to pick it could plant a preimage. So nobody generates a secret, but whoever found a preimage could forge proofs.

The design's circuits, as priced here, also call BLAKE3 under public keys and counters, and we assume that [such calls](hash-modes.md) act as a random oracle. [Plain, unkeyed calls](../short-proofs/plain-hash-calls.md) replace that assumption in most uses by more familiar ones, and leave the proofs' sizes as they are. They take about a quarter more room in the circuits that check a note's history, and the Lean theorems on bytes do not cover them.

For the fold of the lattice-node design, as implemented, we prove on paper that one interactive step is sound, provided the circuit expresses the verifier's checks. The analysis of its block proof relies on two assumptions, one about how it maps onto the circuit and one about how it is compiled. We chose its Module-SIS parameters ourselves and sized them against the bare assumption, ignoring the losses incurred in the reductions.

These three designs also have limits outside their theorems.

- **Recursive.** The signature is secure only if every build of the firmware signs bit for bit alike. The design has that rule, which we can only test. Injected faults can get a refused payment signed, or expose the key. Founding a shared account rests on duties that nothing enforces, and gaps in the rules let a wallet *pay twice*, that is, settle one debt with two valid payments. Appendix I of [the specification](recursive-design-specification.md) lists these with the other faults of the rules.
- **Prime.** As in the recursive design, all builds must sign alike, and the members of a shared account must compare their seats at founding ([the device rules](prime-device-spec.md#attacks-that-shaped-the-rules) give the thefts that these rules answer). An owner who approves a replacement for a payment that the host withheld can pay twice, unless the screen names the same input both times.
- **Lattice-node.** In place of the design's rule for retries, the prototype ties a retry to the inputs of the first attempt, and a retry can still pay twice.

### Where extraction is proved

The flat and logged designs extract by rewinding the attacker, which roughly squares its work and yields either the witnesses or a hash collision. The hash is TurboSHAKE256, of [Bertoni et al.](https://eprint.iacr.org/2023/342) We assume that its collisions cost what the birthday bound says, up to $2^{240}$ for outputs of 60 bytes or more. The square root of that is about where the best figures below come from.

A figure of $n$ bits means that our bound on a classical attacker's success reaches 1/2 at $2^n$ work, assuming ideal oracles. The figures for theft also treat AES and the PRF as ideal. For the flat design we use Theorem 1 of [its parameter set](flat-parameter-set.md) on set A, with collisions of its 61-byte commitments capped at $2^{240}$ (at their full $2^{244}$ the figure is 122). For the logged design we use Theorem A of [its theorems](logged-ledger-theorems.md) and Lemma S9.2 of [their sequel](logged-ledger-theorems-stages.md). [A script](../../code/systems/design-premises-and-costs/bounds.py) gathers these numbers.

| Design | Supply integrity | Theft from victims fixed in advance | Theft from any of $2^{30}$ unshared accounts |
|-|-|-|-|
| Flat | 120 | no figure | no figure |
| Logged, first stage | 120 | 114 | 94 |
| Logged, second stage | 111 | 111 | 94 |

At these parameters, both designs build their oracles from [chained BLAKE2b calls](../quantum-proofs/chained-blake2b-oracles.md). In an ideal model of BLAKE2b's cipher, [each figure but the 94 falls by one bit](../../code/systems/logged-ledger-theorems-stages/bits/table.out).

These bounds allow only upgrades whose rules are fixed at genesis. In the flat design, and in the logged design on a schedule that changes timing, depth or room, the dates must be fixed in advance too. An upgrade that changes the ledger's timing, the depth of its trees or the room in a block must meet further conditions. With them the flat design keeps its classical bound (Lemma B(b) of [its supplement](flat-ledger-theorems-details.md), and Lemma 4 of its parameter set), and the logged design keeps the implication that Lean proves (Theorem A-L of [its assumptions](logged-design-premises.md), with `branch_spec` for supply integrity on such schedules), with 112 bits in place of the first stage's 120 for supply integrity and 114 for theft. In the logged design only the tree of notes may deepen, and the trees of closed epochs keep their shape. The flat design's signer, oracles and width of commitments stay as at genesis, as do its identifier, the devices' calls and other items that Lemma B(a) lists, and one type of wallet proof with short digests ends the bounds of its set A for all notes. The second stage also needs the date of its switch to be announced in time and never moved (line 18 of the logged design's assumptions).

The flat design's argument needs a bound on the block proof's error, and [each round has 133 bits](../../code/short-proofs/flat-block-proof/levels.out) in the shapes priced below. A shape that this output does not list needs its own computation.

The design's bound on theft covers any victim, but has a term for forging SLH-DSA, to which we give no value. The proof guesses the victim, so the term grows with the number $U$ of accounts. SLH-DSA-128f has 16-byte seeds, so the chance of a key search alone brings the term to 1/2 by about $2^{127}/U$ work, or [$2^{97}$ for $2^{30}$ accounts](../../code/systems/flat-ledger-theorems/many_users.out). Against quantum queries on a full chain, ideal values for the signer's hash make it [vacuous even for one account](../quantum-proofs/quantum-ledger-reductions-set.md). That notes stay spendable needs the further assumption that the next block can always be made. The design also has a known fault: if the chain splits in two under one identifier, the host chooses the half on which a payment is made.

The logged design's figures for theft have one more condition. The device's key is blinded with a matrix that is derived from the ledger's identifier, a hash of the choices made at genesis, and for each key a tiny fraction of matrices are bad. The table assumes that only one identifier was tried. With $M$ tries and $U$ keys, [the bound](lean-validator-trust.md) has a term $MU/2^{119}$, so with $2^{30}$ keys, and tries limited only by work, every figure for theft falls to 88 or less. A validator must also test that its circuit files hold the right matrix, as the one behind that bound does.

Against quantum queries, the bound on supply integrity reaches 1/2 at $2^{63}$ queries in the flat design on [set A](flat-parameter-set.md) ($2^{48}$ to $2^{55}$ [at its own sizes](../quantum-proofs/quantum-ledger-reductions.md), depending on the hash bound and the way to rewind) and in the first stage of the logged one, and the bound on theft from fixed victims at $2^{60}$ in that stage. These come from Theorem 2 of the flat design's parameter set, which is a sketch, and from Theorem S9.6 of the sequel, which has a proof for supply and a sketch for theft. Both adapt Theorem E of [the quantum ledger reductions](../quantum-proofs/quantum-ledger-reductions-set.md), which covers the flat design with larger proofs. They estimate running times, and take the oracles, the hash and AES as ideal. The step from BLAKE2b's cipher to such oracles is [open for quantum queries](../quantum-proofs/chained-blake2b-oracles.md#quantum-queries). Both reductions search for keys, so the ideal values for the hash's wide outputs are taken at more than $2^{129}$ calls, on quantum-addressable memory.

These figures count the signing, proving and checking of a full chain, and one step of the attacker for each query. Further classical work lowers them, whether it is the attacker's, the miners' or that of wallets scanning the chain. They are vacuous from about $2^{79}$ further steps [in the logged design](logged-ledger-theorems-stages.md#where-the-quantum-bound-stops). For work that asks neither oracle, the limit is $2^{80.5}$ there, and about $2^{80}$ [in the flat design](../quantum-proofs/flat-ledger-quantum-variants.md#how-much-the-honest-work-matters) with the larger proofs of Theorem E. Mining drops out of the count if the proof of work is ideal too, on the conditions of [Claim (mining)](../quantum-proofs/quantum-ledger-reductions-segments.md#scans-and-mining). The logged design's second stage has no quantum bound on funds, and its first block ends the first stage's, even for older notes.

### Privacy

At the parameters priced here no design has a proved figure in bits for privacy, and the arguments reach different distances.

| Design | What we have |
|-|-|
| Recursive | [A classical argument](recursive-design-end-to-end.md) for model wallets, partly sketched. It assumes that the 81 kB circuits extract and hide, unforgeable signatures, a randomly drawn trapdoor constant, PRFs and a KEM. Its game lets strangers prove a released payment again at another epoch or fee. It does not cover the 128 kB variant. |
| Prime | Theorem 4 of [the Lean checks](prime-lean-checks.md#privacy), for simplified models with ideal proofs, a random oracle and classical attackers under added restrictions (`PrimeOpaque.counted` and three variants). It covers neither the default device nor the real hash. |
| Lattice-node | Open, as Problem P in Appendix B of [the design](lattice-node-design.md). We sketch an argument, but its list of what leaks is too short. The prototype lacks the waits that hide timing. |
| Flat | A sketch for the parameters used here, following Theorem B of [the flat ledger's theorems](flat-ledger-theorems.md). It adds a PRF and anonymous memo encryption to the assumptions on funds. |
| Logged | A classical sketch, up to a list of leaks, from AES, a PRF and an anonymous KEM. [Its last step](../zero-knowledge/privacy-theorem-last-step.md) is proved on one branch, in a model of wallets and honest mergers. |

To compare the designs on equal terms, we wrote [one privacy game](../zero-knowledge/privacy-game.md) and counted the restrictions on the attacker that each design needs. For example, the attacker may have to be barred from asking for a payment that spends the notes of two owners. Each restriction concedes something, so fewer is better.

Take ideal proofs, classical attackers, notes delivered off chain, and a simplified wallet with one signer and no transparent coins. Shift the game's heights by the time in which an epoch settles, or for the prime design by the lag of a wallet's anchor. If approvals have no deadline and no fee cap, then one restriction suffices for the prime design, three for the recursive design and five for the logged design. Lean checks this in simplified models (`PrimeOpaque.counted` with `PrimeOpaque.X_plain`, `Recursive.counted` with `Recursive.X_plain`, and `Logged.counted`; see Appendix C of the game's page), and a sketch gives six for the flat design. With a deadline and a fee cap, Lean checks that three suffice for the prime design (`PrimeOpaque.counted`), which come to five once we count two kinds of service that it refuses. The recursive and logged designs then need at least five and seven, by [symbolic runs](../../code/zero-knowledge/privacy-game), and we have not proved that these suffice.

These restrictions are not enough for the wallets behind our cost figures, whose devices check memos and have further reasons to refuse a request. And the game does not look at the tree of merges, which the logged design's second stage makes public.

### What Lean checks about funds

- **Recursive** (`ReadStatement.mainClaim`, [source](../../lean/systems/recursive-design-theorem), [details](recursive-design-theorem.md)). Suppose that witnesses are handed over, and that the claims which recursion defers are true. Then inflation, a double spend, an altered payment or an unsigned spend, among the notes and accounts named, exhibits a hash collision, a zero hash or the trapdoor. The theorem reads the 128 kB variant's verifier, on keyed BLAKE3 and a test network. It gives no probability for a loss or a forgery, and takes issuance and deposits as the blocks state them. A second part bounds the probability that the verifier, on the attacker's queries alone, accepts one proof without a witness although a query reads the digest of its first commitment, for classical attackers, with an ideal cipher in BLAKE3 and a uniform key in place of the circuit files' digest. The two parts do not compose.
- **Prime** (`PrimeDesign.main` and `PrimeDesign.screens`, [source](../../lean/systems/prime-lean-checks), [details](prime-lean-checks.md)). Given witnesses, approvals that follow the device's rules, and transparent input identifiers that never recur, value balances against the stated transparent flows. Named, uncorrupted accounts lose at most what their screens showed. Collisions, zero hashes and forgeries are the exceptions. The theorems cover about half of the rules in full. A third, `PrimeDesign.CircuitLink.whole`, links the first to the constraints that express the steps (a quarter of those that connect the hash calls), in circuit files that pass a mechanical check, but not to proofs or transaction identifiers. The prototype's files pass in a run of compiled code.
- **Lattice-node** (`main_supply` and `main_authority`, [source](../../lean/systems/lattice-node-design), details at the end of Appendix B of [the design](lattice-node-design.md)). Given witnesses on one chain that has no upgrade, follows the validator's rules and records each value that it should exactly once, and with no collision or forgery, value balances against the public amounts as stated, and each spend from an honestly made account, with fewer keys leaked than its threshold, was shown with its transaction to an honest signer, who signed it. The hypotheses include distinct keys in an account, names that determine their sets, and a signed hash that validators compute from the transaction and that binds it. An instance over the design's field, with a table for the hash, meets the hypotheses (`pasta_instance`).
- **Flat** (`ledger_bound_real`, [source](../../lean/systems/flat-ledger-theorems), [details](flat-ledger-premises.md)). The bound on supply integrity is 112 bits, for a parameter set with larger proofs than those priced here. The block proof, the bounds on collisions, the formats and the transparent coins are hypotheses, and at real sizes they are met by a run with an accepted deposit and spend, with toys for the hash, the constraints and the signatures (`kit_paying`).
- **Logged** (`ByteValidator.joined`, [source](../../lean/systems/lean-validator-trust), [details](lean-validator-trust.md)). For the first stage, with an ideal oracle, inflation, altered payments and theft reduce from the bytes of blocks to hash collisions. Theft adds four advantages in pseudorandomness games on the hash and AES (`gap_games`), which Lean leaves unbounded, and the term for identifiers tried. The theorem has its own validator, device prover and byte format, runs from genesis with fixed timing, and leaves out deposits. What collisions cost is a hypothesis, and the collision finder's time is counted on paper.

## What a payment costs

The payment has two inputs, a payee and change. Blocks come every 75 seconds, so 75 payments per block is one per second, and we call 910 a full block. Sizes are measured on prototypes or computed from their parts, and [one script](../../code/systems/design-premises-and-costs/tables.py) gathers them from the designs' own programs. Timings follow [our conventions](../../conventions.md#costs): one core of a server with tuned code, and an emulated device.

### On chain

A payment leaves its own bytes on chain, plus its share of the block proof. In the recursive design's 128 kB variant, the payment itself takes 352 bytes and the block proof 107 kB. Shared among 16 payments, that comes to 7.1 kB each, and among 500 to 0.57 kB.

The logged design starts from about 850 bytes per payment, of which 600 are digests, ten of 60 bytes. (The flat design keeps seven of 59.) But its block proof shrinks with the block, in the first stage from 90 kB at 910 payments to 25 kB at one. So it takes fewer bytes than the recursive design in quiet blocks, and more in full ones.

The table gives the block proof, and then the on-chain bytes per payment for each size of block, all in kB. Only the last column includes the memo, though the lattice-node, flat and logged designs require one.

| Design | Block proof | Alone | 16 | 75 | 910 | 910, with memo |
|-|-|-|-|-|-|-|
| Recursive, 128 kB | 107 | 108 | 7.1 | 1.79 | 0.57† | 2.5† |
| Recursive, 81 kB | 60 | 60 | 4.1 | 1.15 | 0.47† | 2.4† |
| Prime | 107 | 108 | 7.2 | 1.93 | 0.62 | 2.3 |
| Lattice-node | 84 | 85 | 5.7 | 1.53 | 0.50 | 2.7 |
| Flat | 65–103 | 66 | 4.7 | 1.57 | 0.77 | 2.4 |
| Logged, first stage | 25–90 | 26 | 3.6 | 1.61 | 0.95 | 2.6 |
| Logged, second stage | 22–38 | 23 | 2.4–2.5 | 1.23–1.35 | 0.90–1.03 | 2.6–2.7 |

† At 500 payments per block, the most that this design's relay rule allows.

The second stage's bytes per payment include the log of merges, which takes 12–128 kB in a full block, depending on how many parties did the merging. The flat and logged block proofs are fitted to each load, though the flat design's smallest has room for 16 payments. If the load varies around a mean of 910, the flat design's 0.77 becomes 0.81, and the first stage's 0.95 becomes 0.97.

Each memo holds one ML-KEM-1024 ciphertext of 1,568 bytes, so that a *scanning wallet*, which remembers nothing and tries to decrypt every payment, can find its own. The last column falls by 0.48 kB with ML-KEM-768, and by 0.80 kB with ML-KEM-512, but the smaller sets fail to decrypt more often. At the rates that FIPS 203 estimates, the term for this in [the logged design's bound on lost payments](logged-ledger-theorems.md#9-figures-and-prototype) leaves 140, 130 and 104 bits for ML-KEM-1024, -768 and -512 with $2^{30}$ unshared accounts, or 86, 81 and 68 with shared ones. The lattice-node memo carries a longer text. With the recursive design's 64 bytes of text, its 2.7 would be 2.3.

### At the wallet

The proof that the wallet uploads is not posted on chain. The device's message to the host is called its *reply*. Each proving time is a median measured on a single server core, for notes that have just arrived. The waits include the device's own time, derived from its cycle counts on an emulated Cortex-M4 running at 64 MHz plus a 12% margin, for both fast and slow flash. They leave out the time on the cable. The lattice-node device's cycles are an estimate based on operation counts.

| Design | Upload, kB | Wallet proving, s | Device's reply, kB | From approval until ready, s |
|-|-|-|-|-|
| Recursive, 128 kB | 128 | 1.5 | 29 | 6–10 |
| Recursive, 81 kB | 81 | 0.67 | 29 | 6–9 |
| Prime | 128 | 0.79 | 29 | 6–10 |
| Lattice-node | 286 | 0.2 | 4.6, or 7.2 with the public key | 1–3 |
| Flat | 287 | 0.6 | 17 | 7–11 with SHA-2, 34–54 with SHAKE |
| Logged | 188, or 186 in the second stage | 0.33–0.37 | 30 | 3–5 |

Building Merkle paths is not included in the recursive, flat and logged times. The prime and lattice-node designs were timed on an older processor than the rest.

Given the paths, the flat and logged times hold for notes of any age, but in the other three designs old notes cost more. Two ten-year-old notes take [2.2 s](build-timings.md) to prove in the recursive design (1.2 in the 81 kB variant), and [20 s](prime-measured-costs.md) in the prime design. [The lattice-node prototype](lattice-folding-build.md#old-notes-and-joint-payments) first catches its notes up, which for a year in one batch takes 3.7 s per note, and 2.7 s more for steps that the notes share. Wallets in the four hash-based designs must also find the paths. At ten payments per second, sorting ten years of published values [takes](../../code/systems/prime-measured-costs/loads.out) 6 minutes in the recursive design and 17 in the prime design, apart from reading them, once for all of a wallet's notes. Appendix C of [the logged design](logged-design.md) prices its own ways to find them.

The size of a hash-based proof depends heavily on the Reed–Solomon bound that justifies it, since a stronger bound needs fewer openings. The 128 kB proofs use the cube-root bound, Lemma 4(i) of [the coding step of a self-verifying proof](../short-proofs/self-verifying-proof-coding.md), and the 81 kB ones use our [polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). The flat and logged designs draw on that test, our [random-modulus test](../short-proofs/random-modulus-rows.md) and, in their block proofs, our [projected-quotient test](../short-proofs/projected-quotient-testing.md). With only the half-distance bound of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654), we [compute](../../code/short-proofs/shorter-proofs-priced/flat-bytes/six_rounds.py) that the flat design would upload 757 kB instead of 287.

The flat and logged figures are for a chain 10 to 20 years old. A wallet proof there hides the age of a note by leaving room for every past epoch, so uploads grow with the chain, in the logged design from 156 to 249 kB. The circuits serve until year 40. A third input doubles the logged design's upload, and adds 330–490 bytes on chain at 75 to 910 payments per block, or 2.0–2.2 kB with memos.

### At miners and validators

Someone has to download all those proofs before a block can be proved. For a full block that is about 260 MB in the lattice-node and flat designs, and 171 MB in the logged design's first stage. The recursive design's 500 payments take 64 MB, or 40 MB in the 81 kB variant.

Merging can move this load away from the miner. One who is handed a finished merge takes in 0.3 MB in the recursive design, or 1.3–54 MB from mergers of its choice in the logged design's second stage. But we have [no good way to relay](../wallets/merged-proof-relay.md) the merges of *strangers*, who share no secret or session. Under the recursive design's relay rule the miner still fetches all 64 MB, and one cheap rival payment spoils a stranger's whole merge (Appendix D2 of [the design](recursive-design.md)).

Without merging, the miner proves the whole block. In the logged design's first stage, 910 payments take 42 core-seconds, and in the flat design 33, on [set A](flat-parameter-set.md). A miner proves its candidate block again as payments arrive, and so spends that two to five times over. With 4 MB blocks, the first stage keeps up with ten payments per second in [simulated runs](../wallets/pool-relay-flooding.md), with proving spread over three or six cores.

A miner that does all the merging itself spends [22 core-seconds](build-timings.md) on 500 payments in the recursive design (12 in the 81 kB variant), and [42](prime-measured-costs.md) on 910 in the prime design, apart from checking the uploads. In the lattice-node design, the steps for 910 payments [add up to](../../code/systems/design-premises-and-costs/tables.out) 74, checks included. The recursive design's cap of 500 payments per block is 6.7 per second.

Validators pay for proved extraction too, since they derive every payment's challenges. At ten payments per second, we compute 1,700 core-seconds per 4,096 blocks for the logged design's first stage, at 0.54 ms per payment (0.53 in the flat design). The prime design takes 114 core-seconds. The recursive design, if its relay rule allowed that rate, would take 91, or 135 with at most 500 payments to a block proof. Of these, 49 go to parsing and the consensus rules, in code that is not tuned.

A node that also relays payments checks every upload, which costs more than all of this. A check takes [2.5 ms](../../code/systems/logged-design/chain/times.out) in the logged design's first stage, [6.1](flat-parameter-set.md) in the flat design (17.5 if spam has filled its epoch trees), 11 in the recursive design (9 in the 81 kB variant), 17 in the prime design and 29 in the lattice-node design. Over those blocks that is 7,600 to 89,000 core-seconds, so for such a node the logged design's first stage, at 9,300 in all, is the cheapest of the five.

## Trade-offs between the designs

**Recursive or prime.** The prime design keeps Tachyon's layout and has no simulation trapdoor. The recursive design has smaller payments before memos, and proves the spending of old notes faster. Its validators also hold less recent history, 0.79 GB against 1.77 at ten payments per second.

**Hashes or lattices.** The lattice-node design has the shortest reply of the five, and the fastest wallet proving once its notes are caught up. It merges sets by multiplying polynomials, needs no simulation trapdoor, and runs both a payment by two payers and a *sync service*, which holds no keys and proves a wallet's notes unspent. In exchange it uploads more than twice as much as the recursive design, and rests on lattice problems at parameters of our own.

**Flat or logged.** The first stage has the same figure for supply integrity as the flat design, for 40–180 more bytes per payment at 75 to 910 per block. It adds [signing and proving in either order](../../goals.md#r6), shared accounts (a threshold above two shows), and a Lean reduction from the bytes of blocks. It needs AES, a device that can prove, and about 30% more block proving for a full block, and its bound on theft has the conditions above. It also gives up the flat design's standard signature and its optional *stateful wallet*, which relies on its files to avoid scanning.

**Assumed or proved extraction.** Against the recursive and prime designs, the logged design's first stage has faster wallet proofs, a shorter wait and smaller lone payments. It has larger uploads, more bytes in a full block and far more work for validators that do not relay, and it cannot lift or rerandomize.

Some or all of the five also lose outsourced sync, payments with several payers, fresh addresses, throughput and light wallets. Those losses come mostly from our design choices.

## Alternatives for each job

The nicest replacement for a curve would be another group in which keys can be shifted and commitments added, exactly and without limit. [Alamati, Montgomery and Patranabis](https://eprint.iacr.org/2019/608) show that a quantum computer inverts any exactly homomorphic one-way function between finite abelian groups with unique encodings and known generators. We infer that this rules out such keys, and Theorem K5 of [release, then absorb](../recursion/release-then-absorb.md) is the counterpart for commitments. Lattice schemes with a bounded number of additions lie outside these statements, as do group actions.

So each job needs an answer of its own. The constructions below were priced on different prototypes or on paper, and most have not been combined, so their prices do not simply add.

### A short block proof

Tachyon's proof of a merged block takes [17.7 kB](../../conventions.md#tachyons-sizes). Our five designs take 22–107 kB for a full block or less, and no result in these notes [forces the gap](../../06-short-proofs.md). For a start, a Reed–Solomon bound at the Johnson radius, such as that of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), in place of the cube-root bound, [takes the recursive design's 107 kB to 66](../short-proofs/self-verifying-proof-coding.md), made in 1.65 s instead of 1.1.

The proofs in the table go further, and pay in assumptions and mostly in time. All rest on the projected-quotient test, and the first also on the polynomial-multiplier test. The first keeps the flat design's classical theorems on funds, by a proof on paper, given parameters for every list of payments that a block has room for. Ours are for [set W](../quantum-proofs/quantum-ledger-reductions-set.md) and one type of payment. Those for the recursive design reach its theorems on funds through further heuristics, on chains that span no upgrade, and the 28–31 kB proof reaches only the one on supply integrity. Their figures are for the 81 kB variant.

| kB | Construction | Price |
|-|-|-|
| 32–36 | [Hide the openings](../short-proofs/hidden-opening-block-proofs.md) of the flat design's block proof. On set W, a payment in a block of 910 then takes 0.71 kB instead of 0.79. | Computed sizes. The 120 bits need collisions to cost $2^{252}$. No quantum bound. |
| 28–31 | [A second proof system](../short-proofs/commit-first-block-proof.md), on the same hash, replaces the recursive design's 60 kB proof. | Twice the proving time at 31 kB, and five times at 29. |
| 19–22 | [Layers that are opened only inside the next layer](../zero-knowledge/hidden-proof-layers.md), on the tower design, which stacks four fixed levels of proof. | 11–115 core-seconds, and no ledger theorem. |
| 15–18 | [Two or three such layers](../short-proofs/recursive-backend-block-proof.md), in place of [the 60 kB proof](../short-proofs/short-hash-proofs.md). | Four to fourteen times the proving time, and two more hash functions. Two to four more uses of the heuristic that a hash computed in a circuit acts as an oracle, an assumption on challenges, and a wider assumption of extraction. The analysis also assumes, without proof, that the verifier's circuit files describe the protocols. |
| 10–12 | Such layers with [Merkle trees on twelve-round Keccak](../short-proofs/short-hash-proofs.md), TurboSHAKE's permutation. | At 10 kB, about 2,000 core-seconds, and 128 bits per round instead of 132. |

A ledger can also do without a block proof, and keep each wallet proof on chain. [An unmerged ledger](unmerged-ledger.md) of ours takes 22 kB per payment. At that size validators keep every nullifier, and the device must prove.

[Feed-forward notes](feed-forward-notes.md) and [a hash-based ring signature](../keys/hash-ring-signature.md) reach 10–14 kB, if each key is used only 8 to 16 times and the payee issues an invoice for each note. A cloned wallet then exposes its spends and allows forgery. Signatures stop the forgery, and bring the first to 30 kB with SLH-DSA-128s and the second to 25 kB with ML-DSA-87. Someone also reads a table that grows with the chain, which takes 0.5 s in the first and 1.1 s in the second when it holds about 5 GB.

### Merging proofs

A Tachyon wallet sends a proof of 6.2 kB, which an aggregator verifies inside its own. Merging between aggregators needs the uncompressed proof, of 145 MB. Our mergeable proofs are the uploads above. Merging two takes about 1.6 s in the recursive design's 128 kB variant, and about 0.2 s in the lattice-node design. The logged design's second stage merges up to 16 levels deep.

The alternatives all try to avoid assuming extraction at unbounded depth.

- [A log of digests at any depth](../recursion/merging-cutting-proofs.md) has extraction proved against classical attackers, with ideal oracles and under declared caps, given [its wallet and final proofs](../recursion/merging-cutting-proofs-instance.md) and the assumption that constraints of the size we counted express a real spend (Assumption P, in Section 6 of the first page). A payment takes 1.7 kB of a full block, before its memo. [As built](../recursion/merging-cutting-proofs.md#the-prototypes-ledger), notes can be spent for only days, the tree is public, and there is no relay rule.
- [Blind logs](../recursion/blind-log-rewinding.md) allow rewinding a classical attacker without seeing the tree. Each step takes eight round trips to a shared clock, and the verifier reads the whole log. The soundness property that the steps need is proved, and a short final proof given, for a merge proof on Keccak that can check its own kind; for proofs that also hide, both are assumed.
- With [the depth capped](../recursion/bounded-depth-merging.md), whether two proofs can merge depends on how many payments each covers, and about six in ten pairs of sizes cannot. In the recursive design's [bounded-depth variant](recursive-design-specification.md), strangers cannot merge, apart from an optional back end that lets them merge two deep.
- [A low-degree oracle](../recursion/low-degree-oracle-pcd.md) allows recursion at any depth, but only as an ideal model.

[The page on exchanged parts](recursive-design-exchanged-parts.md#lattice-folding) sizes what a published lattice fold would pass from one prover to the next.

### Rerandomizing proofs

In Tachyon, anyone can [make a proof unlinkable](../../goals.md#r18) to the one it came from. The recursive and prime designs do this by [proving it again](../zero-knowledge/unlinkable-reproofs.md). Our theorem on [what such a step hides](../zero-knowledge/proof-cycle-node-hiding.md) holds for any hash, but makes assumptions on the circuits and needs true randomness. It is stated for the 81 kB variant, and Proposition B of [the coding step](../short-proofs/self-verifying-proof-coding.md) carries it to the 128 kB one. With randomness expanded from a fresh secret seed, the hiding is computational. For the lattice-node design we [prove on paper](lattice-folding-build.md) that a released proof hides its witness, refusals apart, given true randomness, accurate samplers, true claims by the prover, timing that nobody sees and three tested facts about the circuit. The prototype's samplers do not meet the first two.

For the logged design, [one more masked proof per block](../zero-knowledge/logged-design-hiding.md) would [hide the tree of merges](../zero-knowledge/masked-merge-tree.md), among the trees that fit the posted sizes of its batches. This holds only against those who read finished blocks, and needs honest mergers and an honest block prover. [A prototype](../../code/zero-knowledge/masked-merge-tree/cap) makes that proof in 3–5 core-seconds for a full block, and we compute up to 32 more for the mergers.

### Adding values

Tachyon's 32-byte value commitments add, so validators can check a balance to which several provers contributed. Our designs check the sum inside the proofs, which is simplest when one party builds the whole transaction. We have three ways to bring in others.

- With [committed pads](../commitments/masked-sum-balance.md), each party masks its value, and the masks sum to zero. The pads are opened inside the proofs and add 40–152 bytes for 2 to 16 parties, who need a KEM and must keep state. Separately, we compute 4.4 kB and 16–22 s for [a joint payment](../wallets/co-funded-bundles.md) on the recursive design.
- [A commitment from SIS](../commitments/lattice-value-commitment.md) adds a bounded number of terms: with our parameters, 594 bytes allow 7 terms and 882 bytes allow 15. A further proof closes the sum, which takes 38–42 kB in our prototype for the smaller set. Its prover sees each party's net value.
- [A lattice protocol for balance among strangers](../commitments/field-challenge-stateless-balance.md) takes 6.4–9.4 kB per party with our parameters, beside the parties' own proofs, and 0.3–0.5 s for 2 to 16 parties. The verifier must check the shape of every message, or value can be minted. A party whose partners are all fake reveals its value to them. Related protocols [use hashes](../commitments/stateless-sums-balance.md), or [approve the spend in the same answer](../signing/authority-balance-answer.md).

### Committing to sets

Tachyon commits to a set of published values in 32 bytes. The four hash-based designs here sort each closed epoch's values into a Merkle tree. The lattice-node design keeps sets as the roots of polynomials, and names each by 32 bytes over a folded commitment.

- Unpaid builders can index the history by proofs, in place of validators sorting it (option 1 of [the prime design](prime-design.md)).
- [A hash-based sync service](../sets/absence-proof-merging.md) saves an estimated 8–10% of what a wallet reads after a year asleep, nearly all of it by being shown the expired nullifiers.
- [Lattice digests that strangers merge by addition](../sets/blind-set-digests.md) take 2.3–3.8 kB with our parameters. They do not hide the set, and they assume a recursive proof system.
- [Carrying set polynomials from step to step](../sets/row-carry-set-polynomials.md) inside hash-based proofs takes 1.4–1.5 MB for two sets.

### The device's reply

In Tachyon the device returns 64 bytes per spend. If the signature is checked inside the wallet proof, it never reaches the chain, so a long one is tolerable. The catch is that some proving must follow the reply.

| Signature | Reply, kB | Use and limits |
|-|-|-|
| [Our SPHINCS+C variant](../signing/recursive-hash-signer.md) | 29 | The recursive and prime designs. It is sized for $2^{64}$ signatures and takes 6–9 s. It does not resist faults. One that its recomputation misses opens it to the forgery of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102), and 256 placed ones give the seed on the emulator. |
| SLH-DSA-128f | 17 | The flat design. It [also fits the recursive design](recursive-design-exchanged-parts.md), where its bound on theft is a sketch. |
| Our ML-DSA-87 variant | 7.2 with its key | The lattice-node design. |
| [Standard ML-DSA](../signing/stock-mldsa-proof.md) | 7.3 with key and salt | Built for ML-DSA-87; ML-DSA-65 and -44 would take 5.3 and 3.8. As built, supply integrity also rests on new circuit logic and new validator code, which check the proofs of ring arithmetic. [Folding those proofs' claims in a separate sumcheck](recursive-lattice-authority.md), with typed outputs, keeps a bug in that code from creating money (argued on paper from extraction, the correctness of the other circuits and their evaluation, and ledger theorems that hold for any signature test; tested on a model). |
| [Our AES proof signature](../signing/aes-proof-signature.md) | 7.1–7.8 | The device proves. Emulated faults reveal our signer's key; [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) study faults in Fiat–Shamir signatures. |
| [Walk signatures](../signing/walk-signatures.md) | 6.3 | A few-time hash-based scheme, whose uses must be counted. The host adds 0.2 kB to complete the signature. |

[Chapter 4](../../04-signing.md) sets these beside published signatures.

### Shifting keys, and signing in either order

Tachyon signs under a randomly shifted copy of the account's key, and key and signature take 96 bytes per *action*, a spend or an output. The proof ties the shifted key to the account without reading the signature, so the device can sign before the host proves, or after.

Of our five designs, only the logged one has such a key. Its device proves, in 30 kB, and the order is free once the transaction's identifier and its signers are fixed. The lattice-node design frees the order in part, since a proof still follows approval.

One alternative keeps a short lattice signature in the clear. [Shifting after signing](../keys/shift-after-sign-signature.md) and [list rejection](../keys/list-rejection-signature.md) give fully hidden keys from 2.9 kB per action with our parameters, or 11–14 kB per payment. The host must count the replies under each key and keep its requests secret, and we have not proved that the signatures can be dropped once a block proof has checked them.

The others are meant to [ride beside the wallet proof](../keys/deferred-authorization-debts.md) until a recursive proof checks and drops them. Their unforgeability is then an assumption, stated as a game on the real hash.

| Key | kB | Limits |
|-|-|-|
| A blinded [hash key](../keys/hash-key-blinding.md) or [AES key](../signing/aes-proof-signature-quorums.md) | 9–12 | The device proves. On the recursive design, the host's proof waits for the transaction's identifier, and merges take up to twice as long. [The hash construction](../signing/signer-proof-payments.md) is sized by the polynomial-multiplier test; we compute 15.6 kB on published bounds. |
| [A shifted ML-DSA-87 key](../keys/stock-verifier-key-shift.md), under the standard verifier | 7.2 | Each shifted key gets one reply, and all keys share one matrix. |
| [A lattice key that signs many messages](../keys/rerandomisable-lattice-signatures.md) | 8 per signer | It uses Module-LWE, Module-SIS with our parameters and true randomness, bounds forgery by classical hosts, and assumes the proof that links it to the account. The theorems cover only signatures in the clear. |
| [A key shifted twice](../keys/either-order-under-recursion.md), at ML-DSA-87's dimensions | 14.5 | It allows at most two signers, and hiding the key rests on Module-LWE. |

With our shifted ML-DSA-87 signer, replaying a request with one fault can reveal the key, as in the attack of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) on deterministic lattice signatures.

A wallet that keeps files can instead hold a stock of keys made in advance, at 3.1–16.8 kB by the choice of signature (Section 3 of [the options for stateful wallets](../wallets/wallet-options.md)). That frees the order but saves very little time. A protocol that leaves the payee free, and stops theft even when the payer's and payee's hosts collude, is a signature scheme in disguise under the conditions of Lemma 4.1 there, which exclude a clock, proof of work, a helper's secret and a channel that bypasses the hosts. Section 4 there sketches approval by a token of 416 bytes, for a payee fixed in advance.

### One signature for a quorum

We infer that Tachyon's signatures [can be made jointly by several devices](../../goals.md#r12). None of our five designs allows this. In the recursive and logged designs, a quorum of $t$ sends $t$ replies of 29–30 kB each.

- [Threshold walk signatures](../signing/threshold-walk-signatures.md) give one signature, but the signers need state and a count.
- We sketch [a shared AES proof](../signing/aes-proof-signature-quorums.md) in 20 rounds. Three members must sign, where two could take the key.
- A threshold ML-DSA, such as Mithril by [Celi et al.](https://eprint.iacr.org/2026/013) or a design of [note 000001](../../../000001-threshold-ml-dsa/README.md), could [stand in for one of an account's keys](../signing/stock-mldsa-proof.md). That needs a format for such accounts and a security game of its own.

### Encrypting to the payee

Tachyon sends an ML-KEM ciphertext once per sender. Our scanning wallets need one in every payment. They also reuse a few KEM keys across their addresses, and addresses that share a key can be linked. [Our stateful wallets](../wallets/file-keeping-wallet.md) send a ciphertext only at first contact.

- [A diversified KEM](../delivery/diversified-kem.md) gives one key any number of unlinkable addresses, with ciphertexts of 1,584 bytes against ML-KEM-1024's 1,568. It rests on Module-LWE with many samples, and its composition with a wallet is unproved. [A Gaussian parameter set of ours](../delivery/lwe-diversified-addresses.md), L34, takes 1,488 bytes.
- [Many keys on one matrix](../delivery/delivery-and-authority.md) take 1,424 bytes. With $g$ keys, two addresses link with probability $1/g$. Appendix B.5 there proves privacy from Module-LWE, for classical attackers in the random-oracle model.
- A KEM of our own cuts a ciphertext from 1,568 bytes to 1,280, or from 1,088 to 960 (Section 1 of [the options for stateful wallets](../wallets/wallet-options.md)).
- [Packing many ciphertexts together](../delivery/lattice-building-blocks.md) leaves 239–282 bytes to read for each, in batches of 4,096. Addresses grow to 24 kB or more, and a payment needs a second message, for which three key holders can stand in when a wallet is catching up.

### Finding payments

Tachyon's wallets [find their payments by tags](../../goals.md#r28) under a shared key. At ten payments per second, [we compute](daily-reads.md) that this flow would read 5–10 MB per day on our ledger, by the layout of the servers' tables and before padding. A scanning wallet reads about 2 GB per day with ML-KEM-1024. [The prime design's](../wallets/prime-wallets.md) reads 1.2 GB with ML-KEM-512, and can leave small notes uncredited if its seed also belongs to a shared account.

- The stateful wallets that we price for the recursive and flat designs would read 9–12 MB per day, apart from audits, and the logged design's second stage could adopt [the first](../wallets/stateful-light-wallet.md). These wallets are designs on paper, and believe their servers. They fall short of [our requirements](../wallets/file-keeping-wallet.md), under which lost files may cost a resync or a stated leak, but may not allow theft or destroy funds.
- [The prime design's two lookup wallets](../wallets/prime-wallets.md) read an estimated 16 and 18 MB per day with 30 contacts, and 58 and 48 MB with 365. Both can link payments after losing their files, and the evidence that their notes are unspent takes 249–359 MB more, unless it comes from a server, which then sees the notes asked about.
- [A stateless wallet can avoid the scan](../wallets/seed-chain-payment-recovery.md) with private reads and a helper's proofs. Without that helper it reads 290 MB more per day, and junk payments can force it back to scanning.
- [Invoices](cell-design.md#finding-payments), a sketch, let a payee look up the payments that it asked for. They need files, and other payments must still be found by scanning.
- A server can detect payments for the wallet. Each scheme that [we priced](prime-design.md) shows arrivals to the server, has a stated miss rate, or takes 500 or more cores for a million wallets.

### Transparent spends

Zcash's transparent coins are spent with a curve signature. In [the prime design](prime-transparent-spec.md) its replacement stays on chain, and takes 8–17 kB with SLH-DSA. With ML-DSA-44, -65 or -87 it takes 3.8, 5.3 or 7.3 kB, including the key.

### Hiring a prover

As in Tachyon, a wallet can [hire out its proving](../../goals.md#r4), but in the recursive and prime designs the prover can then link the wallet's addresses. Here are two ways to hide the witness from it.

- [Share the witness between two servers](../short-proofs/deal-leave-batching.md), under a KEM. The wallet uploads 0.5–1.7 MB, and the proof takes 10–22 kB per wallet, for a demonstration statement rather than a payment. Cloning the honest server leaks the witnesses.
- [Let one server compute under homomorphic encryption](../zero-knowledge/private-server-proving.md), perhaps [proving its run](../zero-knowledge/encrypted-run-proofs.md). For a chain of 500 hashes rather than a spend, we estimate thousands of core-seconds or more, and the server's side is not built. A spend is too deep for that proof of the run, and the server can link sessions.

## What remains open

No construction here restores keys, value commitments or signatures of 32 to 64 bytes that validators check directly. None lets a quorum of $t$ signers make one signature while keeping no state and no count, if fewer than $t$ must be unable to take the key.

And as priced here, none of the five designs is shown to reach [128 bits](../../goals.md#r10), to pass the privacy game, or to have a figure against quantum attackers that needs no estimate of running times. None has a relay rule that is shown to withstand floods, and in each of them a wallet that has lost its files can [pay twice](../../10-wallets.md).
