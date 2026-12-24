# A shielded ledger on hashes, rule by rule: the recursive design in full

[Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, lets validators forget old data, and lets anyone merge the proofs of many payments into one. Can a ledger do both if its consensus has only hash functions to work with? The *recursive design* is our attempt. Curves let a validator check in public that amounts cancel and that the owner signed. We put both facts under a hash, and check them inside a hash-based proof.

Pruning and merging carry over, on the assumption that witnesses can be extracted from proofs nested to any depth. Three conveniences do not. A signature grows from 64 bytes to 29 kB, although it never reaches the chain. A block's proof grows from [17.7 kB in Tachyon](../../conventions.md#tachyons-sizes), as of December 2026, to 60 kB. And a proof must follow the signature, so we lose [signing and proving in either order](../../goals.md#r6).

[The short account of the design](recursive-design.md) is the one to read first. This page is the reference, with the rules, the theorems about them, the costs and the limits. Its figures are for the design's *81 kB variant*, named for the size of the proof that a wallet uploads.

## The idea

**One hash, opened by two proofs.** A payment is a *bundle* of *actions*, each of which spends or creates a note, that is, a private coin. We take the actions in *groups* of four. In place of value commitments, keys and signatures, a group publishes one 32-byte *word*, its *descriptor*. This is a blinded hash of the group's notes and of the payer's keys.

Two statements are proved about each descriptor. $V$ covers the ledger's facts, such as that the inputs exist and the amounts balance. $S$ says that the account behind the keys signed the transaction's identifier, its txid. Short of a collision, the two open the descriptor to the same keys. Since $V$ reads no signature, it can be proved before the user approves. Since $S$ reads nothing of the chain's state, $V$ can be proved again without a new signature.

**A ring of sums.** Hashes do not add, so each descriptor also hides a running total. Each group's $V$ opens the previous descriptor, adds its own inputs and subtracts its own outputs. The first group opens the last, which closes a *ring*.

Suppose that group 0 brings in 30, and group 1 pays out 28 and sets 2 aside for the fee. The payer picks a random mask $m$, and puts $m + 30$ in the first descriptor and $m$ in the second. Group 0 goes from $m$ to $m + 30$, and group 1 comes back to $m$. Had group 1 paid out 29, its descriptor would have to open to both $m$ and $m - 1$.

**A nonce that descends from an input.** Spending a note reveals *nullifiers*, pseudorandom words that expose a second spend. If a payer could give two notes the same nullifiers, the payee could spend only one of them, an attack known as Faerie Gold. So each note has a nonce $\psi$, which must never repeat, although validators do not remember old nonces. Following Orchard, we derive it from something that can be used only once: $\psi$ is a blinded hash of one of the bundle's inputs. The price is that every bundle needs an input.

**Dated words.** Time is divided into *epochs* of 4,096 blocks, and a note has a different nullifier $`\mathsf{nf}_e`$ in each epoch $e$, as [Bowe and Miers](https://eprint.iacr.org/2025/2031) propose. As in Tachyon, every action publishes two words, its *tachygrams*. A spend made for epoch 7 shows $`(\mathsf{nf}_7, \mathsf{nf}_8)`$, and can be mined in epoch 7 or 8.

Say that it is mined in epoch 7. Validators store $`\mathsf{nf}_7`$ until the end of epoch 8. By then they have sorted the words of epoch 7 into a Merkle tree, the *epoch tree*, and need only a hash of it. A second spend made for epoch 6 or 7 shows $`\mathsf{nf}_7`$ while it is still stored. One made for a later epoch must prove that $`\mathsf{nf}_7`$ falls strictly between two neighbors in that tree, which it does not. These proofs of absence, one for each closed epoch of a note's life, make up the *history proof*, which is verified within $V$.

**Proofs that anyone can merge.** $V$ is proved against an *anchor*, a hash of the chain's state after some block. A *stamp* is a proof together with the bundles that it covers. Its proof comes from *the cycle*, a fixed set of circuits whose proofs verify one another to any depth. So a *stranger*, who shares no secret with the payers, can *lift* a stamp to a newer anchor, merge two stamps, or *cut* bundles out of one, and the result is another *mergeable proof* of 81 kB. At the end a *block prover* wraps it in a *block proof* of 60 kB, which cannot be merged again.

![The device signs and the host proves. The history proof feeds V, which is joined with S. Strangers merge the result, a miner puts it in a block, validators check the stamp and the payee scans the memos.](figures/recursive-design-specification-1.svg)

The figure follows one payment. The *device* holds the seed, and signs once the user gives an *approval* on its screen. The *host* is the untrusted computer that drives the device and makes the three proofs in blue. The payee learns of the new note from an encrypted *memo* in the bundle.

## What becomes of each job that curves do

| Job | With curves | Here | Price |
|-|-|-|-|
| Authorize a spend | A rerandomized key and a signature | A hash-based signature, checked in the proof | The device sends 29 kB. A proof follows, and its prover can link the account's addresses. |
| Balance | Value commitments | The ring of sums | Balance rests on the recursion, and amounts are no longer perfectly hidden. One account funds each bundle. |
| Prove a block | 17.7 kB | Hash-based recursion | The proof takes 60 kB. |
| Commit to sets | Set commitments | A tree of notes, and epoch trees | Validators sort. A *sync service*, which proves absence for a wallet, saves at best [6 to 9%](../../code/systems/recursive-design-specification/channel_costs.py) of what the wallet reads after a long sleep. |
| Address a payee | Diffie–Hellman in Sapling and Orchard (Tachyon uses a KEM) | ML-KEM | A wallet keeps state, or its addresses can be linked. |
| Share custody | Threshold signatures (FROST) | Several signatures | A quorum of $t \ge 2$ signers takes $\max(3, t)$ proving steps, where one signer takes one. |

We can show only a few of these prices to be forced, and none of the barriers below rules out a construction from lattices. [The lattice-node design](lattice-node-design.md) tries that route, with uploads of 286 kB.

- **Signatures** built from a random oracle at polynomial cost must be long, asymptotically and against forgers with unlimited computation, in two models. [Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) treat non-adaptive verifiers and a forger who may resample the oracle's answers. We treat ordinary unforgeability, for stateless schemes whose deterministic verifier makes [fixed queries](../signing/plain-signature-floors.md) or [few of them](../signing/plain-signature-floors-adaptive.md). Neither forces 29 kB. [Our signer with 16-byte hashes](../signing/stateless-hash-signer.md) takes 17 kB, [Abri and Katz](https://eprint.iacr.org/2025/2069) reach 14.5 kB with fast-signing parameters that are not sized for circuits, and [ML-DSA inside the proof](../signing/stock-mldsa-proof.md) needs 3.8 to 7.3 kB, by parameter set.
- **The signing order** is not known to be forced. [The logged design](logged-design.md) frees it, without recursion, once the txid and the signers are fixed. There the device proves knowledge of an AES key.
- **Value commitments** have no exact replacement. If a publicly computable commitment compresses, has unique fixed-length encodings and adds without bound over known generators, with every preimage a valid opening, a quantum attacker breaks its binding or its hiding. This is Theorem K5 of [our study of merging proofs](../recursion/release-then-absorb.md), and [Alamati, Montgomery and Patranabis](https://eprint.iacr.org/2019/608) prove a related barrier. That one account funds each bundle is [our own choice](../wallets/co-funded-bundles.md).
- **Block proofs** meet no lower bound that we know at these sizes, since that of [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) is asymptotic. Appendix H reaches 29 and 15 kB on further assumptions.
- **The sync service** is weak partly by choice. [A stronger one](../sets/absence-proof-merging.md) extends and merges proofs of absence, which mainly saves reads.
- **Addresses** should be [unlimited, unlinkable and free of state](../../goals.md#r41). That goal meets [a barrier in an oracle model](../delivery/blind-address-issue.md) of hashes and black-box KEMs, and outside that model we have not shown the price to be forced. [Our diversified KEM](../delivery/diversified-kem.md) gets many addresses from one Module-LWE key, although we only sketch [its privacy in a wallet](../delivery/one-key-kem-wallets.md).
- **Threshold signing** of the standard hash-based schemes, with no dealer and the hash as a black box, meets the barrier of [Kondi and Kumar](https://eprint.iacr.org/2026/2194).

The upload is a loss too. A Tachyon wallet sends a proof of 6.2 kB, whether or not it is to be merged, and ours is 13 times that.

The size of 81 kB rests on our [polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) for Reed–Solomon codes. Published coding bounds give the same proofs a much weaker guarantee (Appendix A, *Parameters*). [Three variants that avoid the test](../short-proofs/self-verifying-proof-coding.md) take 104, 128 and 270 kB. The 128 kB variant has a block proof of 107 kB, and its wallet [proves a payment](build-timings.md) in 1.5 s, against 0.67 s here.

## Two wallets and a bounded-depth variant

We specify three configurations. The first two are different wallets on the cycle.

- **The scanning wallet** treats its files as a cache, with the aim that losing or copying them does no harm. It finds its notes by trying to decrypt every memo, and uses no sync service. Each payee costs about 2 kB of memo. We give an account eight ML-KEM-1024 keys, which its addresses share, so addresses can be linked.
- **The channel wallet** relies on its files. It gives each payer an address, keeps a counter for each such channel, and posts its state on chain as a backup. It fetches its notes by *private reads*, that is, by private information retrieval (PIR).
- **The bounded-depth variant** keeps the scanning wallet, and replaces the cycle by three fixed layers of proof. Its block proof, the *seal*, verifies the wallets' proofs directly, and strangers cannot merge them on the way.

Narrow tables call them B, C and A. Here are the bytes for a payment with two inputs, a payee, change and a memo.

| | Scanning (B) | Channel (C) | Bounded-depth (A) |
|-|-|-|-|
| Proof uploaded | 81 kB | 81 kB | 158 kB |
| Block proof | 60 kB | 60 kB | 85 to 152 kB |
| On chain per payment, at 10 per block | 8.3 kB | 7.3 kB | 10.7 kB |
| On chain per payment, at 500 per block | 2.4 kB | 1.5 kB | 2.6 kB |
| [Download per day](daily-reads.md), at ten payments per second | 2 GB | 18 to 53 MB | 2 GB |
| Restoring from the seed, per year of chain at one payment per second | 72 GB, without proofs | At worst a full scan | 72 GB, without proofs |

[A script](../../code/systems/recursive-design-specification/bytes.py) computes the on-chain bytes and the scans from the sizes of bodies and proofs. For the channel wallet it assumes that one payment in five opens a channel, and one post for every 30 payments. That wallet's download is [our estimate](../../code/wallets/file-keeping-wallet/channel_wallet_reads.py) for 12 to 377 notes. Our relay rules stop honest blocks at 500 such payments, or 6.7 per second, so ten per second is an extrapolation. Appendix F has the proving times, and compares the bytes with Tachyon's.

## What is proved, and where it stops

Attackers are classical unless a result says otherwise. Appendix D has the theorems, and Appendix I lists what each property rests on.

**The ledger is safe given witnesses,** that is, if the witness of each accepted proof is handed over. Lean then checks that the shielded pool creates no value, that no note is spent twice or has its nullifier shown without being spent, that no transaction is replayed, and that every spend carries its account's signatures (Theorems 1 to 3). These results hold up to a hash collision or a preimage of zero. They assume that upgrades are trusted, and that the identifiers of transparent (public) inputs never recur, which we prove for our transparent pool given its own checks and issuance rules. For the scanning wallet, a mined payment also pays the shielded outputs that the device showed (Theorem 6). That needs correct decapsulation, no forgeries or lost keys, a fault-free device whose table of branches agrees with the chain's, and a user who reads its screen.

**Getting the witnesses is assumed.** A circuit that computes its own challenge hash leaves the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728)), so we assume extraction at any depth, as recursive designs usually do. ([Paneth and Pass](https://eprint.iacr.org/2023/1394) get recursion from LWE, but for deterministic computations.) The assumption is close to the conclusion, and gives no figure for security. What Theorem 5 adds is that a verifier written in Lean, the circuits and the ledger's rules fit together. Our Rust verifier is only [tested](../../code/systems/recursive-machine-checks/agree.out) against that one. The theorem covers one chain from genesis, with constant issuance and no forks or upgrades. It takes as a hypothesis a mechanical check of the circuit files and the table of branches. Run as compiled Lean, which we trust for this, the check [passes](../../code/systems/recursive-machine-checks/instance.out) on the files that [our prover](../../code/shared/recursive-proof/) has for one network, with a table of one branch. Each chain and each branch needs a run of its own.

The bounded-depth variant assumes one step of extraction for each layer instead, and together these are also close to the conclusion. Only claims about public words and approved payments survive those steps, so the balance of a single transaction, non-malleability and liveness do not carry over. Its proofs and the history proof leave some wires uncommitted, like the protocols that [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack. We have not shown that they, or the cycle's proofs, escape that attack.

For zero knowledge, the cycle uses the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a proof also passes if its prover knows a hash preimage of a public constant. Nobody generates this *simulation trapdoor*. We assume that nobody finds one, since whoever did could forge proofs.

**Privacy is proved only for simpler models.** Mergeable proofs [hide how they were made](../zero-knowledge/proof-cycle-node-hiding.md), under unproved hypotheses about the circuits and provers, if the proofs that went in were checked and no inner prover aborts. With true randomness the hiding is statistical. A prover that expands its randomness from a seed, as ours is specified to, hides only computationally, and zero knowledge would also need the trapdoor's constant to be drawn at random. The block proof is not masked, and hides only if its prover first takes a fresh step, which consensus cannot test.

For the ledger, Theorem 8 takes proofs, signatures, memos, private reads and the shuffling of actions as ideal and, for the most part, hashes as symbols. It covers narrow classes of runs, and one move outside a class voids the claim for the whole run. [A separate argument](../zero-knowledge/recursive-privacy-liveness.md) treats encrypted memos and active attackers, but on a simplified ledger and under [extraction and further assumptions](recursive-design-end-to-end.md). Neither covers the wallets of Appendix A. All three configurations reveal more than the target that we set in Appendix C, and Appendix H lists the leaks that we know.

**The wallet has the weakest guarantees.** Appendix B draws thirty games for a ledger from [our goals](../../goals.md). It adds nine for a wallet, which we shaped around what we could prove. With ideal proofs and mostly symbolic hashes, models of the three configurations meet 25 to 28 of the thirty (Theorem 7). The models keep no plans on disk, and have neither the device's pages nor the channel wallet's state. With ideal proofs and signatures, valid blocks and the other hypotheses of Appendix D, the scanning wallet's logic meets six of the nine. Those six are safety properties, and the one about paying once excuses lost state and assumes a user who never repeats a payment that was mined. The wallet loses two games, among them liveness, and the ninth is assumed. The channel wallet has no such theorem, and loses three of the games, one of them to a malicious host that hides a payment.

Either wallet can *pay twice*, which means settling one debt with two valid payments. For example, a wallet restored from its seed knows nothing of a payment still waiting to be mined. If the user tries again and the wallet picks other notes, both payments go through. A lying server can also bring about a second payment, with ten forged blocks if the host checks no proofs, as in our wallet program, and with ten valid blocks mined in private even if it does.

Appendix I gives these and other ways to pay twice as attacks on the rules. It also covers the founding of shared accounts, which rests on duties that nothing enforces, and devices, which are assumed to be free of faults, since one skipped instruction can get a refused payment signed.

## Appendix A. The design in full

### A walk through the design

Alice pays Bob from the scanning wallet.

1. **Her host makes a *plan*,** the payment laid out for approval. Two spends, Bob's output and her change fill one group, and a *fee note* beside them sets money aside for the fee. A third input or a second payee would add a group, of 2.1 kB. The anchor lies 10 to 17 blocks deep, on a grid of 8 blocks, and the payment expires 56 blocks above it.
2. **It proves $V$,** taking Merkle paths and proofs of absence from the blocks that it has scanned. The older the notes, the longer this takes.
3. **Her device signs.** It recomputes the descriptor and the memo, shows every effect of the payment, and waits for her approval. Its *reply* is a 29 kB signature in [our SPHINCS+C variant](../signing/recursive-hash-signer.md).
4. **The host proves $S$,** in one step. To hide its timing, it sends 45 to 105 s after the approval. It relays 352 bytes of transaction, 1,920 bytes of memo and 81 kB of proof.
5. **Strangers lift and merge** her stamp with others. A miner proves the merged list afresh and wraps it in the block proof.
6. **Bob finds the note.** His wallet, or a copy restored from his seed, tries to decrypt every memo. It then tests that the note is in the tree and unspent.

For new notes the two proofs take [0.67 s](../../code/systems/build-timings/seeded.out) on one warm core of a server. From the cycle counts of emulated firmware, we estimate 6 to 9 s for the device's work, without the time on the wire (Appendix F).

One history proof has room for inputs whose ages sum to 160 years. The bounded-depth variant's circuits force this cap on each group. On the cycle, history proofs can be chained past it, but the wallet's rules count a whole payment and stop there.

The channel wallet differs at both ends. It keeps a history proof and extends it, and it finds incoming payments by looking up tags derived from its counters. By default its payments have no expiry height, only a distant last epoch, so it spends only notes that are 100 blocks deep, and change waits two hours. A second payment to Bob waits at least until an anchor covers the first, [8 to 15 blocks](../../code/systems/recursive-design-specification/channel_costs.out) after it is mined.

The design also asks a good deal of Alice.

- She reads every page on the device, and takes her own addresses from it. She compares each payee's *fingerprint*, a hash of the address, in full with one that did not pass through her host.
- She makes one payment at a time and tells the wallet when she is retrying, since a second approval is a second payment. She may also check that a retry spends the first attempt's first input (§7), although that stalls a retry whose input has gone into another payment.
- She heeds the wallet when it asks whether to go on despite an earlier attempt. A yes can pay twice, as can repeating a payment that the history omits. The question also comes up with no attacker, after payments that she dropped, so habit may blunt it.
- She approves each start of the host, and installs new firmware at each upgrade.
- She keeps a 256-bit seed and a *birthday*, a height at least 100 blocks before the wallet's first use. She keeps the host's disk while a payment is open. With the channel wallet she keeps all its state, compares two servers, and sweeps up the change from fee notes.
- For a *shared account*, one that needs several signers, she keeps a secret copy of the member list with its transparent keys. She boots from that copy on another host before funding the account, and compares the account's name and the inputs' names at each approval.

### The two wallets on one chain

The two wallets run under the same consensus rules, so a chain need not choose between them. The circuits, parameters, header, transparent pool and relay rules are the same, and of a memo a validator reads only its length and Merkle root. This follows from comparing the rules, and no theorem covers a chain with both wallets. The formats of seeds, keys and lookup tags must be fixed at genesis for both (Appendix H).

The channel wallet brings three things of its own. It needs circuits for its cached history proof and its sync service. These belong to the cycle, so everyone's supply integrity rests on them, although the scanning wallet never runs them. It needs lookup tables, to which no header commits. It therefore compares two servers, and two liars can hide entries or stall it. And it has its own *memo version*, the number that names a memo's format. This number is kept out of the list of live versions, since our device would otherwise treat it as a default memo. So no upgrade can retire it.

On a mixed chain a bundle's memo version, shape and expiry show which wallet made it, so the anonymity set splits in two. An account must keep to one kind of wallet, or its host could send change where its own reader does not look. Transparent payments and mints (§2) cross between the kinds in the clear, but these rules give shielded payments no way to cross. A scanning wallet would have to open a new channel for each payment, and the openings' first tag would link them. The other direction needs another table.

### The core's rules

The *core* is the ledger that all three configurations share. Its rules (§0 to §20) and the rest of this appendix, apart from *The channel wallet*, follow [one Lean program](../../lean/shared/recursive-ledger/) clause by clause, except where † marks a rule outside the program.

A label in square brackets, such as [p0] or [77], names the check that follows it. The names are the program's, although it makes the checks [72] and [80] to [86] without naming them. For most labels of §1 to §15, switching the check off lets an attack succeed on the model, and §19 lists the others. Four parts of the core are *slots*, which an upgrade can replace (§15). One slot is for *virtual actions*, valueless actions that a later payment protocol might use, and it is empty at genesis. A *branch* is the set of rules in force between two upgrades, and the *branch table* has a row for each.

#### 0. Notation

A *word* is 32 bytes, compared as a little-endian integer. We write $\langle a, b, c, d \rangle$ for the word with these 64-bit limbs, lowest first, where missing limbs are 0. Bits that are read as a number also come lowest first. Inside the statements, numbers have 64 bits, sums are modulo $2^{64}$ and comparisons are unsigned. Validators and devices compute in the integers, with $\mathsf{vbal}$ (§5) signed.

Each use of the hash has a tag $t$, whose number is in *Names in Lean and tags*:

```math
H_t(x_1, \dots, x_k) = \text{BLAKE3-256}\big(\langle \mathsf{prefix}, 0, t, \mathsf{network} \rangle \Vert \mathsf{chainid} \Vert x_1 \Vert \dots \Vert x_k\big).
```

The prefix is the eight bytes `pq-hash\0`, and $\mathsf{chainid}$ and all other constants are in §16. We assume that nobody finds a collision, within or across tags, or a preimage of the word of all zeros or all ones. We also assume that $H$ is a PRF when any one of its input words is secret, as an ideal hash would be.

The Merkle root $`\mathsf{root}_t^d(l)`$ of a list $l$ is 0 if the list is empty, and otherwise its first member if $d = 0$. In all other cases it is $H_t$ of two roots of depth $d - 1$: that of the first $2^{d-1}$ members and that of the rest. We write $`\mathsf{tree}_t(l)`$ for the root at the least $d$ with $\lvert l \rvert \le 2^d$. A path lists pairs (bit, sibling) from the leaf upward. To follow it, $`\mathsf{climb}_t(x, \mathsf{path})`$ steps from $x$ to $H_t(x, \text{sibling})$ on bit 0, and to $H_t(\text{sibling}, x)$ on bit 1.

#### 1. Keys

An address holds a blinded hash of one account key, so it needs neither a curve nor a signing key of its own.

An account's seed $\mathsf{sk}$ (§7) gives the *account key* $\mathsf{avk}$, a hash of its signing policy (§15). It also gives the *view root* $`\mathsf{vr} = H_{\mathsf{key}}(\mathsf{sk}, \langle 4 \rangle, 0)`$, which a shared account derives as in §7 instead. The address with index $j$, a word, has

```math
\beta = H_{\mathsf{key}}(\mathsf{vr}, \langle 1 \rangle, j), \qquad \mathsf{nk} = H_{\mathsf{key}}(\mathsf{vr}, \langle 2 \rangle, j),
```

```math
\mathsf{ak} = H_{\mathsf{ak}}(\mathsf{avk}, \beta), \qquad \mathsf{pk} = H_{\mathsf{pk}}(\mathsf{ak}, H_{\mathsf{nk}}(\mathsf{nk})).
```

The proofs do not check how $\beta$ and $\mathsf{nk}$ were derived.

| Key | Held by | Allows |
|-|-|-|
| $\mathsf{sk}$ | The device | Approving |
| $\mathsf{avk}$ | The host, the account's members, the prover of $S$ | Checking approvals. It names the account. |
| $(\mathsf{avk}, \mathsf{vr})$, the full viewing key | The host and members | Issuing addresses, seeing everything and proving $V$ |
| $\mathsf{pak} = (\mathsf{ak}, \mathsf{nk})$ | The host, the prover of $V$ | Proving spends of the notes handed over with it |
| $\mathsf{pk}$ | Payers | Paying. An address adds a KEM key of 1.6 kB. |

The core derives three more keys from the view root. The key $`\mathsf{hk} = H_{\mathsf{key}}(\mathsf{vr}, \langle 3 \rangle, 0)`$ is hashed into a plan's randomness, as a hedge against a poor generator. With $\langle 8 \rangle$ for $\langle 3 \rangle$ we get $\mathsf{hp}$†, which does the same for proofs, and with $\langle 7 \rangle$ the root of the transparent addresses.

The payment protocol (*Memo*, below) derives an incoming and an outgoing viewing key from $\mathsf{vr}$. The incoming key sees receipts only, and its holders can fake receipts to one another. A payer can disclose one payment by revealing three words.

#### 2. Notes

A note is $(\mathsf{pk}, v, \psi, \mathsf{rcm})$: its owner, its value, a nonce and a blinding word. It is committed in two stages, so that an output's prover needs only $\kappa$, and not the owner:

```math
\kappa = H_{\mathsf{own}}(\mathsf{rcm}, \mathsf{pk}), \qquad \mathsf{cm} = H_{\mathsf{cm}}(\kappa, \psi, \langle v \rangle).
```

A wallet [whose files are only a cache](../../goals.md#r39) cannot be asked to remember the nonces that it has seen, so [consensus makes them unique](../../goals.md#r42). Orchard does so by taking a note's nonce from the nullifier spent in the same action. Here notes arise in three ways.

- An output takes its pad (§4) as $\psi$.
- The change from a fee note takes the descriptor of the bundle's last group (§6).
- A *mint* $(\mathsf{id}, \kappa, v)$, a note that the transparent pool creates in the clear, takes $`H_{\mathsf{mint}}(\mathsf{id})`$.

#### 3. Nullifiers

Each note has a key $\mathsf{mk}$, which gives its nullifier in every epoch $e$:

```math
\mathsf{mk} = H_{\mathsf{mk}}(\mathsf{nk}, \mathsf{ak}, \mathsf{rcm}, \psi), \qquad \mathsf{nf}_e = H_{\mathsf{nf}}(\mathsf{mk}, 0, \langle e \rangle).
```

Of the four inputs of $\mathsf{mk}$, only $\psi$ is public. The zero word fills a BLAKE3 block, so that the history proof can reuse the work before $e$ (§13).

#### 4. Tachygrams

A bundle has one epoch $e$. Each action shows an ordered *pair* of tachygrams $`(\mathsf{tg}_0, \mathsf{tg}_1)`$, of which $`\mathsf{tg}_0`$ is *dated* $e$ and $`\mathsf{tg}_1`$ is dated $e + 1$. The dates let a validator store only one word of each pair (§13).

A spend shows $`(\mathsf{nf}_e, \mathsf{nf}_{e+1})`$. An output shows $(\mathsf{cm}, \psi)$. Its second word, the *pad*, is

```math
\psi = H_{\mathsf{pad}}(\rho, s),
```

where $s$ is fresh and $\rho$ descends from an input (§5). The secret $\kappa$ hides the relation between an output's two words.

#### 5. Actions and bundle

A bundle's $n$ actions fill $c = \lceil n/C \rceil$ groups of $C = 4$ *positions*, in their order on the wire. An action is fixed by a word $\alpha$, which is $`H_{\mathsf{spend}}(\theta, \mathsf{cm})`$ or $`H_{\mathsf{output}}(\theta, \mathsf{cm})`$ for a fresh $\theta$. Group $j$, for $`0 \le j < c`$, publishes the descriptor $A_j$:

```math
\begin{aligned} A_j &= H_{\mathsf{cell}}(\mathsf{rk}, \mathsf{rest}), \\ \mathsf{rk} &= H_{\mathsf{rk}}(\gamma, \mathsf{ak}_1, \dots, \mathsf{ak}_C), \\ \mathsf{rest} &= H_{\mathsf{link}}(B, \rho, \langle \sigma, \mathsf{owed}, e_{\max} \rangle), \\ B &= H_{\mathsf{acts}}(\alpha_1, \dots, \alpha_C, \alpha_{\mathsf{fee}}). \end{aligned}
```

Despite its name, $\mathsf{rk}$ is a commitment. It covers the keys of all $C$ positions, under a blinding word $\gamma$. In $B$ an unused position has $\alpha_i = 0$, and $V$ also takes $`\alpha_{\mathsf{fee}} = 0`$ (§6) in every group but the last. The number $`e_{\max}`$ is a hidden bound on the bundle's epoch.

The *opening* of $A_j$ is $`(\mathsf{rk}, B, \rho, \sigma, \mathsf{owed}, e_{\max})`$. Each group's proof also opens its predecessor's descriptor. Group 0 opens that of group $c - 1$, which is its own if $c = 1$. Two things travel around this ring.

**Balance.** The running total $\sigma$ starts from a uniform mask, and adds inputs less outputs. Group 0 also subtracts $\mathsf{vbal}$, the public value that the bundle sends to the transparent pool, which is negative if it takes value from there. The last group subtracts $w$, the value of the fee note (§6). Around the ring,

```math
\text{inputs} - \text{outputs} - w = \mathsf{vbal}.
```

This holds in the integers as well as modulo $2^{64}$, because there are at most $`n_{\max}`$ actions, no amount exceeds $\mathsf{MAX}$ in size, and $`(n_{\max} + 2) \cdot \mathsf{MAX} < 2^{64}`$.

**Uniqueness.** The source of nonces is $`\rho = H_{\mathsf{rho}}(\tau, g)`$, for a fresh $\tau$. The *ground* $g$ is something that only one bundle can use. It is either the $\mathsf{cm}$ of a note that the bundle spends, or $`u = H_{\mathsf{lane}}(\mathsf{id})`$ for the single-use identifier $\mathsf{id}$ of a transparent input. A bundle with no transparent input has $\mathsf{id} = u = 0$.

A group that makes outputs may not be the one that spends the ground, so the bit $\mathsf{owed}$ carries the debt forward. A group either keeps its predecessor's $\rho$ or, if the predecessor owes nothing, starts a new one. From then on $\mathsf{owed}$ is 1 until some group shows the ground. Group 0 must start a new $\rho$. So the last group owes nothing, and every bundle has a ground.

**The bundle.** Its *effecting data*, which the signature covers, are $n$, $\mathsf{vbal}$, the branch, the expiry height, $\mathsf{id}$, the *transparent digest* (a hash of its transparent section, §15.1), the descriptors and the memo. To consensus the memo is a list of opaque words. Its *proving data* are $e$, the pairs, $\mathsf{fee}$ and $`\mathsf{cm}_{\mathsf{chg}}`$ (§6). One choice of proving data is a *version* of the transaction, and both kinds of data together are its *body*.

#### 6. Fee

The user signs a cap $\mathsf{feemax}$, and the host picks the fee later. The fee comes from a *fee note* of value $w \ge \mathsf{feemax}$, and what is left becomes a new note $`\mathsf{cm}_{\mathsf{chg}}`$. Since $w$ may exceed the cap, a wallet can fold its ordinary change into this note. With $`\kappa_{\mathsf{chg}}`$ for the note's $\kappa$,

```math
\alpha_{\mathsf{fee}} = H_{\mathsf{fee}}(\kappa_{\mathsf{chg}}, \langle w, \mathsf{feemax} \rangle), \qquad \mathsf{cm}_{\mathsf{chg}} = H_{\mathsf{cm}}(\kappa_{\mathsf{chg}}, A_{c-1}, \langle w - \mathsf{fee} \rangle).
```

In all, $\mathsf{vbal} + \mathsf{fee}$ leaves the shielded pool. Only the relay rules set a least fee.

#### 7. Authorization and device

Hash-based signatures are long and do not rerandomize, so a bundle is authorized once, by signatures hidden inside the proof. All the $`\mathsf{ak}_i`$ of group $j$ must open to one account key $\mathsf{avk}$. That account signs $`\mathsf{msg} = H_{\mathsf{msg}}(\mathsf{txid}, \langle \mathsf{lo}, \mathsf{hi} \rangle)`$, for a *range* of groups with $`\mathsf{lo} \le j < \mathsf{hi}`$.

The device is a function of its seed, its branch table and the request. It has no state, clock or randomness, and makes no proof (but see the option in *The cycle, and either order*).

**Signing a bundle.** The request holds the effecting data, $\mathsf{lo}$, and $\mathsf{hi} - \mathsf{lo}$ groups. For each group it gives the actions (kind, note, $\theta$), the words $\beta_1, \dots, \beta_C$, a random word $\zeta$, and $\rho$, $\sigma$, $\mathsf{owed}$ and $`e_{\max}`$. A group may also have a fee note $(\mathsf{pk}, \mathsf{rcm}, w, \mathsf{feemax})$, which gives $`\alpha_{\mathsf{fee}}`$. The host may put a one-time key $\mathsf{avk}'$ of its own in place of $\mathsf{avk}$.

The device refuses an unknown branch, and it refuses unless all of these hold.

- [dSome] $`\mathsf{lo} < \mathsf{hi}`$, and each group has $C$ words $\beta$. [dLen] There are fewer than $2^{16}$ descriptors, and fewer than $2^{16}$ words of memo.
- [dCell] Each $A_j$ of the range is what the device recomputes, with $`\mathsf{ak}_i = H_{\mathsf{ak}}(\mathsf{avk}, \beta_i)`$ and $`\gamma = H_{\mathsf{range}}(\zeta, \langle \mathsf{lo}, \mathsf{hi} \rangle)`$. So a group lies in only one signed range.
- [dTmp] Under $\mathsf{avk}'$, every action is an output.
- [77] The approval ends: $\mathsf{expiry} \ne 0$, or some group has $`e_{\max} \ne 2^{64} - 1`$.
- [78] The account's threshold $t$ fits the $r$ signature checks that $S$ has per group (§15). That is, $`t \le t_{\max}`$, and either $t \le r$, or the range is whole and $t \le rc$.
- [80] The range is *whole*, meaning $\mathsf{lo} = 0$ and $\mathsf{hi} = c$. So a bundle has one account, although a later branch may allow joint bundles (Appendix H).
- [dNet] The *net* value, inputs less outputs less $w$, equals $\mathsf{vbal}$. Here $w$ comes from the fee note of group $\mathsf{hi} - 1$.
- [75] The *count not shown* is 0. This count is $n$ less the number of actions in the request, or 0 if that is negative, plus 1 if there is no fee note.
- [86] $n = Cc$, and the memo has exactly the length that the payment protocol prescribes.
- [dVirt] The payment protocol's check passes, and no action is virtual while the slot for virtual actions (§15) is empty. [71] That check gives one *line* for each output and for the fee note. A line holds an address fingerprint, a text, and two bits: that the note goes to someone else, and that it is *kept* as the account's own.
- [81] At most four of the new notes that return to the account have nonzero value, counting the fee note at $w - \mathsf{feemax}$, and at most two transparent outputs are kept.

The device then derives the txid, which it does not display, and the fee note's change at fee 0, with $`\psi = A_{\mathsf{hi}-1}`$. It draws the payment protocol's pages and, on approval, signs $\mathsf{msg}$. Under $\mathsf{avk}'$ the host signs instead.

**One gate.** The device answers ten kinds of request. It signs a bundle, or a transparent section alone. It shows a shielded, mint or transparent address. It exports the full viewing key (for a single account, with the token key and the transparent key), a member's pair, or a member's part. And it enrolls a single or a shared account. Each request draws one screen, with its kind, any account and the words to compare. Nothing leaves the device unless the user finds there what was meant.

A signing screen names the inputs: first $`H_{\mathsf{inputs}}(\mathsf{id})`$ if $\mathsf{id} \ne 0$, and then $`H_{\mathsf{inputs}}(0, \mathsf{cm})`$ for each note. Two transactions that share an input cannot both be mined on one chain, so these names guard against paying twice. On a retry, a user may look for the first name of the first attempt. In a shared account, every member who might approve the payment, and not only one quorum, must agree on one name, by a route that avoids the host.

Of a transparent section, the screen shows the value of the inputs, the value kept, the payouts, the surplus, the expiry (which is not 0), the memo and the policy (§15.1).

**Accounts.** An account is a quorum, $t$ of a list of up to 16 keys (§15), and a key's position in the list is its *seat*. A *single* account has one key. The number of the signature scheme is $\mathsf{alg} = 1$, in $\mathsf{avk}$ and in every branch row. Account secrets come from

```math
\mathsf{sub}(k, \dots) = H_{\mathsf{acct}}(\mathsf{seed}', \langle k \rangle, \dots),
```

where $\mathsf{seed}' = T_{303}(\mathsf{seed})$ is a child of the device's 32-byte seed under the tagged SHA-256 of §15.1. Each $\mathsf{sk}$ gives a signing key, generated from $`H_{\mathsf{key}}(\mathsf{sk}, \langle 5 \rangle, \langle \mathsf{alg} \rangle)`$. Beside it stands a *token key* $\mathsf{tk}$, which *The cycle, and either order* defines and uses. A member's *pair* is $(\mathsf{key}, \mathsf{tk})$.

The word $\mathsf{lz}$ is a digest of a shared account's transparent keys and their *terms*. The terms are $t$ and, optionally, a lower threshold $t' > 1$ that applies from some height. From then on $t'$ of the same keys can spend the account's transparent coins, which so stay spendable when members drop out. Notes always need $t$, and our wallet sets no $t'$.

- *A single account* has a number $`i < 8`$. (That limit is the payment protocol's. The device's own test at enrollment is [67] $`i < 256`$.) Its label is $\langle i \rangle$, and it has $\mathsf{sk} = \mathsf{sub}(0, \mathsf{label})$, $\mathsf{lz} = \langle \mathsf{alg} \rangle$, $t = \mathsf{members} = 1$ and seat 0.
- *A shared account* has a label whose low byte is $\mathsf{alg}$, a threshold $t$, and a pair and a *part* from each member. A member has $\mathsf{sk} = \mathsf{sub}(1, \mathsf{label})$. Its part is $\mathsf{sub}(2, \mathsf{label}, \mathsf{lz}, \langle t \rangle, \text{leaves})$, with the leaves of §15. The view root is $`\mathsf{vr} = H_{\mathsf{vr}}(\mathsf{label}, \mathsf{lz}, \text{parts})`$.

To enroll a shared account, the device shows the whole of $\mathsf{avk}$, for the members to compare by a route that avoids the host. It tests the following.

- [83] $`1 < t`$. [65] $`t \le t_{\max}`$ on every branch, $t \le \mathsf{members} \le 2^d$, and each member has one part.
- [66] The keys are in rising order and the token keys are distinct. [68] The device's own part stands at the seat of its own pair.
- [74] Either $\mathsf{lz} = 0$, or it opens under the transparent pool's rules to these terms and to distinct keys, one for each member, with the device's own at that seat.

The device cannot remember an enrollment, so it hands the host a MAC of it:

```math
\mathsf{tag} = H_{\mathsf{acct}}\big(\mathsf{sub}(3), \langle 3 \rangle, \langle 1 \text{ if single} \rangle, \mathsf{avk}, \mathsf{label}, \langle \mathsf{members} \rangle, \langle \mathsf{place} \rangle, \mathsf{key}, \mathsf{lz}\big).
```

Here $\mathsf{place}$ is the number of its seat. Later requests for the account carry this tag, which is valid forever, and its fields. In place of $\mathsf{avk}$ they carry what it is computed from: $t$, the root of §15 and, if shared, $\mathsf{vr}$. Four more rules apply to them.

- [69] The tag is right. [72] The device derives the key again, and for a single account the root, and they match.
- [84] $\mathsf{alg}$ equals a single account's $\mathsf{lz}$, or the low byte of a shared account's label. A shared account has $t > 1$. Both $\mathsf{members}$ and $\mathsf{place}$ are below 256.
- [70] If $\mathsf{id} \ne 0$ or $\mathsf{avk}'$ is used, a note is shown as kept only if the account is single and is the one whose transparent key is asked to sign.

The pairs and parts of a shared account, together with the opening of $\mathsf{lz}$, must be backed up. The duties of making and keeping that backup are set out in part 5 of *Wallet and policy*, and they are not enforced.

#### 8. Transaction identifiers

The txid covers the effecting data, and the wtxid adds the proving data. Both are built from trees, so that a light wallet can check one group or one chunk of memo by a path.

```math
\mathsf{txid} = H_{\mathsf{txid}}\big(\langle n, \mathsf{vbal}, \mathsf{branch}, \mathsf{expiry} \rangle, \langle c, \text{memo length} \rangle, \mathsf{id}, \text{transparent digest}, \mathsf{tree}_{\mathsf{memo}}(\text{chunks}), \mathsf{tree}_{\mathsf{cells}}(A_0, \dots, A_{c-1})\big)
```

The memo's length is counted in words. Its chunks are $`H_{\mathsf{chunk}}`$ of each 8 words in turn, and the last may be short.

```math
\mathsf{wtxid} = H_{\mathsf{wtxid}}\big(\langle e, \mathsf{fee} \rangle, \mathsf{cm}_{\mathsf{chg}}, \text{stamp digest}, \mathsf{txid}, \mathsf{tree}_{\mathsf{proving}}(\text{groups})\big)
```

Here a group enters as $`H_{\mathsf{pairs}}`$ of its used tachygrams. For a byte string $y$, let $\mathsf{words}(y)$ be $\langle \text{byte length} \rangle$ followed by $y$ in zero-padded words. The *stamp digest* is $`H_{\mathsf{stamp}}(\langle \text{count} \rangle, \mathsf{words}(\text{flag byte}, \text{anchors}, \text{evidence}))`$, on the fields of §17 and without the evidence's length field. A body that is mined or stripped (§11) takes 0 instead. In the mempool, a version with a nonempty transparent witness $y$ takes $`H_{\mathsf{witness}}(\text{stamp digest}, \mathsf{words}(y))`$.

**The header** has a fixed size†. It holds the parent, the time, the work and the branch†, which validators must test. It also holds the new anchor, a digest of the transparent pool's bytes, and

```math
H_{\mathsf{head}}\big(\langle \lvert W \rvert, \lvert R \rvert, \text{number of leaves} \rangle, \mathsf{tree}_{\mathsf{block}}(W \Vert R)\big).
```

Here $W$ lists the wtxids, $R$ lists the stamp digests and then the mints' $\mathsf{cm}$, and the leaves are the block's (§9).

#### 9. Anchor and trees

An anchor binds three things: the tree of notes, the chain of epoch trees, and a tree of recent anchors. So membership, absence and lifting are all proved by hash paths.

Block $h$, counted from 0 at genesis, lies in epoch $\lfloor h/E \rfloor$, where $E = 2^{\mathsf{lgE}}$. A chain of $\ell$ blocks has

```math
\mathsf{anchor}_\ell = H_{\mathsf{anchor}}(\langle x \rangle, \mathsf{rt}, \mathsf{hist}, \mathsf{span}), \qquad x = \mathsf{ep}(\ell) = \lfloor \max(\ell - 1 - \mathsf{lag}, 0)/E \rfloor.
```

The anchor's epoch $x$ trails the blocks' by $\mathsf{lag}$ blocks, which lets an epoch settle before anyone proves against its tree. In $`\mathsf{anchor}_0`$ the three words are 0.

- $\mathsf{rt}$ is $`\mathsf{root}_{\mathsf{node}}^{\mathsf{dH}}`$ of the blocks' roots, where an empty block contributes 0. A block's root is $`\mathsf{root}_{\mathsf{node}}^{\mathsf{dI}}`$ of its leaves. These are, bundle by bundle, every action's $`\mathsf{tg}_0`$ and then $`\mathsf{cm}_{\mathsf{chg}}`$, with the mints' $\mathsf{cm}$ at the end. A path has $\mathsf{dI} + \mathsf{dH}$ steps, and its bits from $\mathsf{dI} + \mathsf{lgE}$ upward spell the note's *birth epoch* $b$.
- $\mathsf{hist}$ commits to the trees of all epochs before $x$ (§13).
- $\mathsf{span}$ is $`H_{\mathsf{span}}`$ of two roots, each a $`\mathsf{root}_{\mathsf{span}}^{\mathsf{lgE}+1}`$: that of all anchors of epoch $x - 1$, and that of the earlier anchors of epoch $x$.

#### 10. Statements

Each group has two statements, so that whoever proves $V$ sees $\mathsf{pak}$ and not the account key. Neither statement verifies another group's proof.

**The statement $V_j$.** Its public inputs are:

- the anchor, $e$, $u$, $`A_{j-1}`$ and $A_j$;
- the bits $\mathsf{first} = (j = 0)$, $\mathsf{last} = (j = c - 1)$ and $\mathsf{hasU} = (\mathsf{id} \ne 0)$;
- $\mathsf{vbal}$, taken as 0 unless first, and $\mathsf{fee}$ and $`\mathsf{cm}_{\mathsf{chg}}`$, taken as 0 unless last;
- for each position, a bit $\mathsf{on}$ that says whether it is used, and $`\mathsf{tg}_0`$ and $`\mathsf{tg}_1`$, all 0 if it is not.

Its witness has a fixed shape:

- the anchor's opening $e'$, $\mathsf{rt}$, $\mathsf{hist}$, $\mathsf{span}$, and the predecessor's opening $\mathsf{prev}$;
- $\gamma$, $\rho$, $\tau$, $g$ and $`e_{\max}`$, with bits $\mathsf{new}$ (the group starts a new $\rho$) and $\mathsf{byU}$ (the ground is $u$);
- $`\kappa_{\mathsf{chg}}`$, $w$ and $\mathsf{feemax}$, and the history evidence of §13;
- for each position, bits $\mathsf{spend}$, $\mathsf{byCm}$ (this note is the ground) and $\mathsf{virt}$, then $v$, $\mathsf{ak}$, $\theta$, a path and three *wires*. A spend's wires are $(\mathsf{nk}, \psi, \mathsf{rcm})$, and an output uses the first two for $(s, \kappa)$.

From these the statement computes each position's $\mathsf{cm}$, $\alpha$, pad and nullifiers at $e'$, as in §1 to §5. It computes $\mathsf{mk}$ and $b$ from the wires and the path whatever the action's kind. The bit $\mathsf{clear}$, which says that the group shows the ground, is set if $\mathsf{byU}$ is, or if some position has $\mathsf{on}$, $\mathsf{spend}$ and $\mathsf{byCm}$. Then

```math
\mathsf{owed} = (\mathsf{new} \vee \mathsf{prev.owed}) \wedge \neg\,\mathsf{clear},
```

```math
\sigma = \mathsf{prev}.\sigma - \mathsf{vbal} + \text{used spends} - \text{other used positions} - \mathsf{last} \cdot w.
```

The checks are these.

- *Openings.* [anc] The anchor is $`H_{\mathsf{anchor}}(\langle e' \rangle, \mathsf{rt}, \mathsf{hist}, \mathsf{span})`$. [xe] $e = e'$. [link] $\mathsf{prev}$ opens $`A_{j-1}`$. [cell] $A_j$ is the descriptor of this witness.
- *The source of nonces.* [new1] If first, then new. [newOk] If new, the predecessor owes nothing. [keep] If not new, $\rho = \mathsf{prev}.\rho$.
- *The ground.* [rho] If clear, $`\rho = H_{\mathsf{rho}}(\tau, g)`$. If $\mathsf{byU}$, then [clrU] $g = u$ and [hasU] the bit $\mathsf{hasU}$ is set. [clr] A used spend with $\mathsf{byCm}$ has $g = \mathsf{cm}$.
- *Ranges.* [x1] $`e' \le e_{\max}`$. [wmax] $w \le \mathsf{MAX}$. [capw] $\mathsf{feemax} \le w$. [fee] $\mathsf{fee} \le \mathsf{feemax}$. [rng] Every position has $v \le \mathsf{MAX}$.
- *Public words.* [cmF] If last, $`\mathsf{cm}_{\mathsf{chg}}`$ is as in §6. At a used position, [g0] $`\mathsf{tg}_0`$ and [g1] $`\mathsf{tg}_1`$ are as in §4.
- *Virtual actions.* A position with $\mathsf{virt}$ [kind] is no spend and [vzero] has $v = 0$.
- *Membership.* [path] A used spend has $`\mathsf{climb}_{\mathsf{node}}(\mathsf{cm}, \mathsf{path}) = \mathsf{rt}`$.
- *Absence.* The history check of §13 passes on $\mathsf{hist}$, $e'$ and each position's $(\mathsf{on} \wedge \mathsf{spend}, \mathsf{mk}, b)$.

**The statement $S_j$.** Its public inputs are $A_j$, $j$, the txid and $`A_{j-1}`$. Its witness is $\mathsf{avk}$, $\gamma$, $\mathsf{rest}$, $\beta_1, \dots, \beta_C$, $\mathsf{lo}$, $\mathsf{hi}$ and the data of the signature checks (§15).

- [sOpen] $`A_j = H_{\mathsf{cell}}(H_{\mathsf{rk}}(\gamma, \mathsf{ak}_1, \dots, \mathsf{ak}_C), \mathsf{rest})`$, where $`\mathsf{ak}_i = H_{\mathsf{ak}}(\mathsf{avk}, \beta_i)`$.
- [sLo] $\mathsf{lo} \le j$. [sHi] $`j < \mathsf{hi}`$. [sSig] The policy of $\mathsf{avk}$ signed $\mathsf{msg}$.

$S$ reads no anchor, so it outlives new proofs of $V$. And $V$ reads no txid, so it may precede the approval.

**Lifting.** $V$ also counts as true at an anchor $a$ if it is true at an anchor $a'$ in the span of $a$. That is, [liftAn] $`a = H_{\mathsf{anchor}}(\langle e'' \rangle, \mathsf{rt}'', \mathsf{hist}'', \mathsf{span}'')`$, and [liftIn] $`\mathsf{climb}_{\mathsf{span}}(a', \mathsf{path}) = \mathsf{span}''`$ for a path of $\mathsf{lgE} + 2$ steps. Lifts can be chained.

**Items.** The proof system sees a statement as one word, its *item*. Let $X(k)$ list the words $\langle \text{bits}, k, \mathsf{vbal}, \mathsf{fee} \rangle$, $`A_{j-1}`$, $A_j$, $u$, $`\mathsf{cm}_{\mathsf{chg}}`$, $\langle e \rangle$ and all $2C$ tachygrams, where the bits are $`(\mathsf{first}, \mathsf{last}, \mathsf{hasU}, \mathsf{on}_1, \dots, \mathsf{on}_C)`$. The items of $V_j$ and $S_j$ are

```math
H_{\mathsf{item}}(H_V(X(0)), \mathsf{anchor}) \qquad \text{and} \qquad H_S(A_j, \mathsf{txid}, \langle j \rangle, A_{j-1}).
```

A proof system that joins them into one statement uses the single item $`H_{\mathsf{item}}(H_{\mathsf{VS}}(\mathsf{txid}, X(j)), \mathsf{anchor})`$.

**Labels of hash inputs.** The Lean program can switch off some inputs of the hashes above, as it can checks.

| In | Labeled inputs |
|-|-|
| Keys and nullifiers | [i_pk_o] $\mathsf{ak}$ in $\mathsf{pk}$; [i_mk_nk] $\mathsf{nk}$ and [i_mk_psi] $\psi$ in $\mathsf{mk}$; [i_nf_j] $e$ in $`\mathsf{nf}_e`$ |
| An action | [i_pad_rho] $\rho$ in the pad; [i_psi] the pad as $\psi$; [i_a] $\mathsf{cm}$ and [i_a_kind] the kind in $\alpha$ |
| A descriptor | [i_rk_o] the $`\mathsf{ak}_i`$; [i_L_rho] $\rho$; [i_L_s] $\sigma$; [i_L_owed] $\mathsf{owed}$; [i_L_x] $`e_{\max}`$ |
| The fee note | [i_f_k] $`\kappa_{\mathsf{chg}}`$, [i_f_w] $w$ and [i_f_cap] the cap in $`\alpha_{\mathsf{fee}}`$; [i_cmF_A] $`A_{c-1}`$ in $`\mathsf{cm}_{\mathsf{chg}}`$ |
| Signing | the range, [i_msg_rng] in $\mathsf{msg}$ and [i_al_rng] in $\gamma$ |
| The txid | [i_m_n] $n$; [i_m_vbal] $\mathsf{vbal}$; [i_m_ctx] the branch, expiry and $\mathsf{id}$; [i_m_lane] the transparent digest; [i_m_memo] the memo |
| An anchor | [i_an_e] its epoch |

#### 11. Stamps and aggregation

A stamp holds bodies and *evidence* for their items, taken group by group and $V$ before $S$. The evidence stands beside the bodies on the wire (§17), so the rules that tie stamps to bodies hold by the encoding alone. On the cycle, a block holds a hash of each proof in its place (*The cycle, and either order*).

As far as the back end allows (§20), anyone may change a stamp in four ways, none of which changes a body.

- *Lift* all its bodies to one later anchor, of the same epoch or the next.
- *Merge* two stamps into their sorted union. The lifts that this needs may wait for the block.
- *Cut* it down to a sublist.
- *Strip* its evidence, leaving the bodies.

#### 12. Consensus rules

The central rule is that no action may show a word that is already stored under that word's date. Write $F_f$ for the set of stored words dated $f$, and $\mathsf{exp}(e)$ for the last height at which a bundle of epoch $e$ can be mined (§13).

Bytes that do not parse (§17), or that do not match the header's digests, are not this block, and do not make its header invalid. Block $h$ must name, by their chain lengths, only anchors that the validator holds. Its evidence and the shielded pool's remaining bytes, lengths included, must each fit a size limit. [1] It must be sorted, which hides the order of merges: txids rise strictly within a stamp, and first txids across stamps.

The validator then runs five steps, each over the whole block.

1. [mint] Every mint has $v \le \mathsf{MAX}$. [room] $`h + 1 < 2^{\mathsf{dH}}`$, and the block has at most $\mathsf{room}$ leaves. [one] Each stamp names one anchor.
2. Each bundle passes these tests.
   - [count] $`1 \le n \le n_{\max}`$, with $n$ pairs and $c$ descriptors (§17).
   - [nodup] Its tachygrams and $`\mathsf{cm}_{\mathsf{chg}}`$ are all distinct. [vbal] $\lvert \mathsf{vbal} \rvert \le \mathsf{MAX}$.
   - [branch] Its branch is current. [expiry] $\mathsf{expiry} = 0$ or $h \le \mathsf{expiry}$. [age] $h \le \mathsf{exp}(e)$.
   - [idx] $e \le \mathsf{ep}(\ell)$, where $\ell$ is its anchor's chain length. [known] That anchor is held.
3. Action by action, [p0] $`\mathsf{tg}_0 \notin F_e`$ and [p1] $`\mathsf{tg}_1 \notin F_{e+1}`$, and then one of the two words is stored (§13). Neither $`\mathsf{cm}_{\mathsf{chg}}`$ nor a mint is stored.
4. The proof system's $\mathsf{Check}(\text{items}, \text{evidence})$ passes on every stamp, so each group has [coverV] its $V$ and [coverS] its $S$. The header's anchor is the one that the block gives.
5. The transparent pool (§15.1) accepts $h$, its own bytes, which it caps, each bundle's txid, transparent digest, $\mathsf{id}$, $\mathsf{vbal}$ and fee, and the mints. [85] The branch's caps on stamps and groups hold.

Last, the validator adds $`\mathsf{anchor}_{h+1}`$ and prunes. It drops the anchors $\ell$ with $\mathsf{exp}(\mathsf{ep}(\ell)) \le h$, and the sets $F_f$ with $\mathsf{exp}(f) \le h$. Besides what remains, it holds the trees' frontiers, the root of the last epoch's anchors, the last epoch records of §13, and data to undo blocks. It checks every stamp since genesis, a trusted checkpoint or its own last block.

**One spend, one nonce.** Here is why these rules suffice, given witnesses and single-use transparent ids, and up to a collision. A spend mined in epoch $y \ge b$ stores $`\mathsf{nf}_y`$. If a later spend of the same note has $e > y$, it must prove that $`\mathsf{nf}_y`$ is absent from $F_y$. Otherwise $e \le y \le e + 1$, and it shows $`\mathsf{nf}_y`$ while $F_y$ is still held. Either way it fails.

Equal nonces in two bundles would mean that a ground or an id was used twice. So a txid is mined at most once. With no virtual action, it also follows that nobody can burn a note by showing its nullifier, or block a bundle by showing one of its tachygrams, without spending that note or one of that bundle's inputs. Theorems 1 and 2 in Appendix D give the proofs, which Lean checks (`hQuad_once`, `Fam.Ok.ledger`, `Fam.Ok.noBurn`, `Fam.Ok.noRoadblock`).

#### 13. History evidence and sync

By default a wallet proves absence by itself, from the trees of closed epochs. So no list of nullifiers leaves it, and it keeps no proof between payments.

**The window.** A bundle of epoch $e$ can be mined up to height $\mathsf{exp}(e) = (e + 2)E - 1$. Of an action's two words, a validator stores only the one dated with the epoch of its block. That is four words for a default payment, held for at most two epochs. Counted from its anchor, and apart from its own expiry, a version anchored past block $\mathsf{lag}$ lives between $E - \mathsf{lag}$ and $2E - \mathsf{lag} - 1$ blocks.

**Epoch trees.** Each leaf holds four consecutive words of the sorted set, and shares its last word with the next leaf. So every gap between neighbors lies within one leaf. For the set 12, 30, 41, 77, the leaves are $(0, 12, 30, 41)$ and $(41, 77, \infty, \infty)$. To show that 50 is absent, open the second leaf and point to $`41 < 50 < 77`$.

These trees use TurboSHAKE128, the twelve-round Keccak hash of [Bertoni et al.](https://eprint.iacr.org/2023/342) For a word $k$, four words $Q$ and a 7-byte number $p$, let $`H_{\mathsf{ts}}(k, Q, p, \delta)`$ be 32 bytes of TurboSHAKE128 on $k \Vert Q \Vert p$, with domain byte $\delta$. We assume that nobody finds a collision of $`H_{\mathsf{ts}}`$ or a preimage of 0. Put

```math
\begin{aligned} H_{\mathsf{leaf}}(Q) &= H_{\mathsf{ts}}(\mathsf{chainid}, Q, 4 \cdot 2^{48}, \mathtt{0x2B}), \\ H_{\mathsf{quad}}(Q) &= H_{\mathsf{ts}}(\mathsf{chainid}, Q, 5 \cdot 2^{48}, \mathtt{0x2B}), \\ H_{\mathsf{record}}(k, f, \mathsf{lo}, \mathsf{fmt}, Q) &= H_{\mathsf{ts}}(k, Q, f + 2^{24} \mathsf{lo} + 2^{48} \mathsf{fmt}, \mathtt{0x2C}). \end{aligned}
```

Once $F_f$ is complete, sort it as $z_1, \dots, z_s$. Put $z_0 = 0$ and $z_i = 2^{256} - 1$ for $i > s$, and let $s' = \lfloor s/3 \rfloor$. Node $a$ of level $l$ is $N(l, a) = 0$ if $a \cdot 4^l > s'$. Otherwise

```math
N(0, a) = H_{\mathsf{leaf}}(z_{3a}, \dots, z_{3a+3}), \qquad N(l + 1, a) = H_{\mathsf{quad}}(N(l, 4a), \dots, N(l, 4a + 3)).
```

Let $\lambda$ be the least level with $`s' < 4^{\lambda + 1}`$. The *epoch record* $c_f$ hashes the four nodes of that level onto the record before it, starting from $`c_{-1} = 0`$:

```math
c_f = H_{\mathsf{record}}\big(c_{f-1}, f, f, 0, (N(\lambda, 0), \dots, N(\lambda, 3))\big).
```

Anchors of epoch $x$ have $`\mathsf{hist} = c_{x-1}`$.

**The history check.** A *read* opens one epoch record, descends to a leaf, and finds the note's nullifier for that epoch in a gap. A run of reads walks back along the chain of records, from $\mathsf{hist}$ to the note's birth. Its result is posted at a *port*, where $V$ picks it up. The evidence always has $K$ reads, which the group's spends share, and those not needed are idle.

Each read needs a nullifier, so we *split* that hash in two. Let $`H_{\mathsf{ka}}(\mathsf{mk})`$ be the chaining value of $`H_{\mathsf{nf}}`$ after $(\mathsf{mk}, 0)$, and $`H_{\mathsf{fin}}`$ the rest of the computation. Then $`\mathsf{nf}_f = H_{\mathsf{fin}}(\mathsf{ka}, f)`$ for $`\mathsf{ka} = H_{\mathsf{ka}}(\mathsf{mk})`$.

There are $m$ ports $(\mathsf{ka}, \mathsf{lo}, \mathsf{use})$. A port in use claims that the nullifiers under $\mathsf{ka}$ are absent from every epoch back to $\mathsf{lo}$. Each position has $m$ bits with which to pick ports.

- [cover] A used spend with $`b < e'`$ picks a port.
- A picked port [16] is in use, and has [17] $`\mathsf{ka} = H_{\mathsf{ka}}(\mathsf{mk})`$ and [18] $\mathsf{lo} \le b$.

A read holds a key $\mathsf{ka}$ and a record's fields $\mathsf{prev}$, $f$, $\mathsf{lo}$ and $\mathsf{fmt}$. It has blocks $`Q_0, \dots, Q_{D+1}`$ of four words, from the leaf up to the record, and indices $`q_0, \dots, q_D < 4`$ for the path through them. An index $u$ picks the gap. It is given by two bits, and is 2 if the second is set and otherwise equals the first. The remaining bits are $\mathsf{live}$ (the read is not idle), $\mathsf{go}$ (it continues a run), $`\mathsf{out}_1, \dots, \mathsf{out}_m`$ (it feeds that port), and $`\mathsf{pass}_1, \dots, \mathsf{pass}_D`$, which skip levels of a shallow tree. We take $`\mathsf{pass}_0 = 0`$.

- [19] $`f < 2^{24}`$, $`\mathsf{lo} < 2^{24}`$ and $`\mathsf{fmt} < 2^8`$.
- If $\mathsf{go}$, the read before [11] is live and [gapMk] has the same $\mathsf{ka}$. Before the first read, everything is taken as 0.
- If live, [gapAt] $`H_{\mathsf{record}}(\mathsf{prev}, f, \mathsf{lo}, \mathsf{fmt}, Q_{D+1})`$ is the $\mathsf{prev}$ of the read before if $\mathsf{go}$, and otherwise $\mathsf{hist}$.
- If live, $`H_{\mathsf{fin}}(\mathsf{ka}, f)`$ is [gapLo] greater than word $u$ of $Q_0$ and [gapHi] less than word $u + 1$.
- For $l = 0, \dots, D$: [gapIn] if live and not $`\mathsf{pass}_l`$, the hash of $Q_l$ is word $q_l$ of $`Q_{l+1}`$. That hash is $`H_{\mathsf{leaf}}`$ for $l = 0$, and otherwise $`H_{\mathsf{quad}}`$. [10] If $`\mathsf{pass}_l`$, live or not, then $`Q_{l+1} = Q_l`$.
- For each port $j$: [12] if it is in use, some read has $`\mathsf{out}_j`$. Every read with $`\mathsf{out}_j`$ [13] is live, and has the port's [14] $\mathsf{ka}$ and [15] $\mathsf{lo}$.

So a port in use ends a run of absences from $\mathsf{hist}$ back to $\mathsf{lo}$. The reads are proved by one non-recursive [history proof](../short-proofs/recursive-inner-proofs.md), which $V$ verifies. As long as a group's reads fit and the proof of $V$ hides, the idle reads keep the notes' ages out of the bytes. The ages still show in the proving time.

**Sync.** The scanning wallet downloads every body, which it needs for the memos anyway. It builds the note tree, the epoch trees and the records itself, and tests them against each anchor. Its paths and reads are only a cache. Other wallets can fetch them by lattice-based PIR, as Appendix G sketches. Old bodies have to come from archives, which the design does not pay.

#### 14. Wallet

Each step of the wallet is a function of its keys, the request, fresh randomness and the chain. The aim is that a wallet can be cloned, restored or rolled back with no state to get wrong. *Wallet and policy*, below, gives the bytes and the timing.

- *Plan* fixes the effecting data. Its random words are $`H_{\mathsf{coin}}(\mathsf{ck}, \cdot)`$, where $`\mathsf{ck} = H_{\mathsf{ck}}(\mathsf{hk}, \text{a fresh word}, H_{\mathsf{view}}(\text{parameters}, \text{request}, \text{epoch}))`$. An output has $`\mathsf{rcm} = H_{\mathsf{rcm}}(\mathsf{seed}, \psi)`$, with a seed from the request. By default $w = \mathsf{feemax}$.
- *Prove* makes a version, at any epoch and fee that the plan allows. It needs the plan, $\mathsf{nk}$, and either the signature or a kept proof of $S$. A *delegate*, who proves $V$ for the wallet, gets the witnesses of $V$.
- *Accept* credits a delivered note exactly when [wPk] its $\mathsf{pk}$ is the address's, [wLeaf] its $\mathsf{cm}$ is a leaf, and [wSpent] no mined bundle shows $`\mathsf{tg}_0 = \mathsf{nf}_e`$ for that bundle's $e$. A wallet that does not hold every body tests the path, the history check, [p0] and [p1] at the tip's anchor instead. Delivery is the payment protocol's job, also for change, for mints and after a restore.

By default an approval ends at a public expiry about 40 blocks ahead. The anchor is a function of that expiry, and $`e_{\max} = 2^{64} - 1`$.

Where the aim fails is in knowing that a payment is already on its way. The host locks the payment's inputs, but the locks are only a cache. So a restored host can pay twice until the first payment expires. That is about an hour by default, and up to two weeks if the user chose a long approval. It can also pay twice later, after a fork, whether the fork is real or only shown to it by a server.

#### 15. Slots and what each owes

An upgrade can replace the back end and four slots: authority, history, virtual actions and the transparent pool. The rest of the core relies only on what each of them promises.

**Authority** gives the account key $\mathsf{avk}$, stateless signing of many messages, and checks in $S$ which imply that the policy of $\mathsf{avk}$ signed $\mathsf{msg}$. Whatever $S$ a branch admits can open every account, so upgrades are trusted.

Our policy is a *quorum*, $t$ of up to $2^d$ keys. Each member has the leaf $`H_{\mathsf{keyleaf}}(\mathsf{key}, \mathsf{tk})`$, and $`\mathsf{root} = \mathsf{root}_{\mathsf{member}}^d(\text{leaves})`$. The statement $S$ has $r$ signature checks, numbered from 0, and counts distinct signers by making their seats rise.

- [57] $`\mathsf{avk} = H_{\mathsf{policy}}(\langle t, \mathsf{alg}, d \rangle, \mathsf{root}, H_{\mathsf{hv}}(\mathsf{vr}))`$.
- [58] Each check has a signature on $\mathsf{msg}$, under a key whose leaf climbs to the root. The path's bits spell the key's seat. The token key $\mathsf{tk}$ may be any word.
- [59] For $`0 < k < t`$, check $k$ has a higher seat than check $k - 1$. Later checks may repeat a seat.
- [60] $t \le r$.

**Spread** lifts the limit [60] by sharing the signers among a bundle's groups. With $r = 2$, five signers need three groups. Each group's $S$ is proved alone, so something must stop a member from being counted in two of them. We hide a *bound* in each descriptor: the group uses seats up to its own bound and above its predecessor's. With bounds 1 and 4, group 0 takes seats 0 and 1, group 1 takes two of the seats 2 to 4, and group 2 takes one above 4. The bounds are fixed with the plan, so they limit who can sign it.

In full, when $t > r$, check $i$ of group $j$ has the number $k = rj + i$. The witness of $S$ gains a word $z$ and the bound $b$, and the predecessor's $z'$, $b'$, $\mathsf{rest}'$, $\beta'$ and $`\mathsf{ak}'_2, \dots, \mathsf{ak}'_C`$. Put

```math
g(z, j, b) = H_{\mathsf{range}}\big(H_{\mathsf{spread}}(z, \langle j, b, r \rangle), \langle \mathsf{lo}, \mathsf{hi} \rangle\big).
```

- [62] $\gamma = g(z, j, b)$.
- [63] $`A_{j-1} = H_{\mathsf{cell}}\big(H_{\mathsf{rk}}(g(z', j - 1, b'), H_{\mathsf{ak}}(\mathsf{avk}, \beta'), \mathsf{ak}'_2, \dots, \mathsf{ak}'_C), \mathsf{rest}'\big)`$, where $\mathsf{hi} - 1$ stands for $j - 1$ if $j = 0$.
- [64] $t \le r \cdot \mathsf{hi}$.
- [61] If $`0 < rj < t`$, the group's first seat exceeds $b'$. [59] Within the group, seats rise as before, going by the numbers $k$.
- [60] In place of $t \le r$: if $`rj + r < t`$, the group's last seat is at most $b$.

So $t$ seats rise around one signed range.

**The other replaceable parts.**

- *History* is §13, and *the transparent pool* is §15.1.
- *Virtual actions* are positions without value, for a payment protocol to use. The slot is empty at genesis, where $\mathsf{virt}$ reads as 0.
- *The back end* (§20) owes extraction of every item at a held anchor, hiding, and a proof whose shape is fixed by public data.

These defaults give up signing and proving in either order. *The cycle, and either order* has an option that restores it in part, for a single account's device once the txid is fixed, and Appendix H prices that option.

#### 15.1. The transparent pool: shielding, exits and coinbase

Value is issued in public, and enters and leaves the shielded pool in public. Those steps need post-quantum signatures too, so the design has public coins under hash-based signatures. A transaction of this pool is a *transparent section*. It has inputs, which are named by ids and whose values sum to $\mathsf{vin}$, and it pays public outputs and mints. It may stand beside a bundle, or alone.

**What any transparent pool owes.**

- [2] A bundle's transparent digest and $\mathsf{id}$ are the digest of its section and the id of that section's first input. With no section, both are 0, and so is $\mathsf{vbal}$. No input has id 0, and [76] no section has digest 0.
- [lnFund] A section pays out at most $\mathsf{vin} + \mathsf{vbal}$. The exception is the *coinbase*, the block's last section, which has no input or bundle and is bounded by the next rule.
- [7] Inputs have their true values, and only the block's issuance is new.
- [6] Inputs sign the txid, or the section's digest if there is no bundle. The two kinds of message must be kept apart.
- [3] The block's mints are those of its sections, in order. A section without inputs may not mint the value 0.
- [lnOnce] No id ever recurs.
- [lnPool] A block takes no more from the shielded pool than the *pool counter*, the public record of that pool's total.
- [4] The transparent pool's bytes in a block end with a digest of its new state.

A device that holds the fee note, or is asked to sign with a transparent key, opens the section as in [2], or [73] refuses. It shows the section and its *surplus*, which is $\mathsf{vin} + \mathsf{vbal}$ less all the public outputs and mints, or 0 with no section. An output is *kept* if it lies at an address that the device derives for the account, and is otherwise a *payout*. If the account has a $t'$ (§7) and the request spends notes, no output is kept, since $t'$ members could later spend what needed $t$. Transparent keys sign a txid only after the section has been read in this way, with [44] all its inputs counted as spent.

**Our transparent pool, in outline.** It starts empty, with the counter at 0, and reads no shielded proof. It hashes with tagged SHA-256,

```math
T_t(x_1, \dots, x_k) = \text{SHA-256}\big(\langle t \rangle \Vert \langle \mathsf{network} \rangle \Vert x_1 \Vert \dots \Vert x_k\big).
```

An output is a kind, a value $v > 0$, a 12-byte index and a word $w$. It is either a mint, with $\kappa = w$, or a *transparent coin*. A coin's $w$ commits to policies, each a threshold of keys with a least height. The keys are SLH-DSA-SHA2-128f keys or hash locks.

Let $\mu$ be a hash of the branch in force at the block's height, $\mathsf{vbal}$, the section and the message of [6]. Keys sign a hash of $\mu$ and the policy, and at least one of those that open a coin must give a signature, since a hash lock signs nothing. Output $j$ gets a hash of $\mu$ and $j$ as its id. Spending an input keeps $\mu$, and so these ids, from recurring. Each section has an expiry of its own, and validators refuse it past a nonzero expiry. In a section with no input, that expiry must be nonzero and within 8,192 blocks, and validators keep $\mu$ until then.

The two kinds of message stay apart for the following reason, which we argue on paper. Short of a collision of $T$, the word $\mu$ fixes the section, and so its digest $\delta$, as well as the message. A signature on a section alone has the message $\delta$. To pass beside a bundle it needs a txid equal to $\delta$, and by [2] and §8 that txid is a hash with $\delta$ among its inputs. A signature moved the other way needs the same equation. So we assume here that no call of $`H_{\mathsf{txid}}`$ returns its own transparent digest, which for an ideal hash has probability at most $q/2^{256}$ over $q$ calls.

*Shielding* spends transparent coins into mints, or into a bundle with $`\mathsf{vbal} < 0`$. An *exit* pays $\mathsf{vbal} > 0$ to outputs, and a section alone pays in public. The coinbase collects the block's issuance, fees and surpluses, and its coins can be spent after 100 blocks. Every output is worth at least $2^{13}$ base units, except the coinbase's last coin and any outputs that the issuance rules fix.

Not counting the fixed outputs, which are 53 bytes each, a block carries at most 2,000,000 bytes of signatures, 512 mints and 512 new coins. In this cap and the next, the preimages that open hash locks count as bytes of signatures. A block with $s$ bytes of signatures, $o$ other transparent bytes and $k$ mints, again without the fixed outputs, must also obey $\lfloor o/64 \rfloor + \lfloor s/256 \rfloor + 16k \le 40{,}000$.

A member's transparent key depends on its seed, the account's label and terms, and the number of members. These last three are hashed by $`T_{304}`$ into a key label $l$, and the key's secret seed, PRF key and public seed (SK.seed, SK.prf and PK.seed of FIPS 205, in that order) are the first 16 bytes of $`T_{300}(\mathsf{seed}, l, \langle 1 \rangle, \langle i \rangle)`$ for $i = 0, 1, 2$. The key does not depend on $\mathsf{vr}$. To tie a shared account's policy to $\mathsf{vr}$, its tree of keys ends in a *view leaf*, a hash of $`H_{\mathsf{key}}(\mathsf{vr}, \langle 7 \rangle, 0)`$. Every leaf is hashed with a type number, and the verifier accepts no signature under the view leaf's type (`vf_net`). For enrolled accounts with no $t'$, a member's key and a policy then fix the account, up to a clash of calls as defined in Appendix D (`lam_au`). The proofs of the wallet games use this to tie a transparent signature to one account. With toy hashes and keys, a 2-of-2 account meets the hypotheses of `lam_au` (`OnceLinks.Toy.clean`).

Given the transparent pool's own checks and the issuance rules, and up to a collision of SHA-256, Lean proves the duties on ids, funding, the counter and values (`lane_break`, `paid_fresh`, `whole_lane`). It does not cover [4] or the second half of [6].

#### 16. Parameters

Notes outlive upgrades, so some parameters are fixed at genesis. Five of them are bound into the hash $H$, through

```math
\mathsf{chainid} = \text{BLAKE3-256}\big(\langle \mathsf{prefix}, 2, 0, \mathsf{network} \rangle \Vert 0 \Vert \langle \mathsf{pid}, \mathsf{lgE}, \mathsf{dI}, \mathsf{dH} \rangle \Vert \langle \mathsf{MAX} \rangle\big).
```

The 2 separates this digest from $H$, which has 0 there. Times below assume 75 s blocks.

| Parameter | Value | Meaning | Can change |
|-|-|-|-|
| $\mathsf{lgE}$ | 12 | An epoch has $E = 2^{\mathsf{lgE}}$ blocks | No |
| $\mathsf{dI}$, $\mathsf{dH}$ | 25, 32 | Depths of the note tree within a block and across blocks | No |
| $\mathsf{MAX}$ | Below $2^{51}$ | The largest value | No |
| $\mathsf{pid}$ | 0 | Names the window rule and the format of epoch trees | No |
| $\mathsf{lag}$ | 511 | Blocks for an epoch to settle | No |
| $d$ | 4 | Depth of an account's tree of keys | No |
| $C$ | 4 | Actions per group | Yes |
| $`n_{\max}`$ | 4,095 | Actions per bundle | Yes |
| $\mathsf{room}$ | $2^{16}$ | Leaves per block | Yes |
| Size limits | $2^{21}$ bytes each | For evidence and for bodies (§12); 12 default payments per second | Yes |
| $r$ | 2, or 16 on the cycle | Signature checks per group | Upward |
| $`t_{\max}`$ | 16 | The largest threshold | Upward |
| $m$ | 8 | Ports of the history proof | Upward |
| $K$ | 16,384 | Rows of the history table, which fit $K-1$ reads; enough for $C$ notes of 39.9 years | Upward |
| $D$ | 13 | Depth of a history read | Upward |

Also fixed are the tags, the forms of a note, $\mathsf{mk}$, $`\mathsf{nf}_e`$ and $\mathsf{avk}$, and key generation. Also changeable are the branch number, the rule [one], the proof system, the layout of items and the signer.

A branch row gives the parameters, one circuit for authority, the memo versions and the back end (§20). It has two bits, both off, for two options: joint bundles, and the *cc words*, one more word per group under the txid (*The cycle, and either order*). It caps the stamps per block, and the groups per stamp at $\mathsf{cap}$. On the cycle these caps are 32 and 4,095, and in the bounded-depth variant 2 and 1,024. Last, it holds the *circuit digest*, a hash of the circuits and the verifier.

A validator starts only if its circuits and verifier match the digest, and the rows change only what they may. Each row must have a new branch number and a new digest, and the rows' first heights must rise from 0. In every row,

```math
(n_{\max} + 2) \cdot \mathsf{MAX} < 2^{64}, \qquad \mathsf{lag} + 1 < E, \qquad n_{\max} \le C \cdot \mathsf{cap},
```

```math
0 < C \le \min(m, 60), \qquad 2 n_{\max} < \mathsf{room} \le 2^{\mathsf{dI}}, \qquad 3 \cdot 4^{D+1} > \mathsf{room} \cdot E.
```

The last bound makes a read deep enough for an epoch of full blocks. Part 4 of *Wallet and policy* has further tests, and the row that we specify.

#### 17. Wire format

A body holds no value commitment, key or signature for each action. It takes $60 + 32c + 64n$ bytes, apart from its memo and optional fields. A default payment has one full group and an expiry, which makes 352 bytes, and 1,920 more of memo.

Encodings are canonical and little-endian. Sizes in bytes are in parentheses.

- *A body* starts with $n$ (2), flags (1, below 8), $\mathsf{vbal}$ (8, two's complement) and the branch (4). Flag bits 0, 1 and 2 announce the expiry (4), $\mathsf{id}$ (32) and transparent digest (32), each of which is present exactly when it is nonzero. Then come the descriptors ($32c$), the memo's length in words (2), the memo, $e$ (3), the pairs ($64n$), the fee (8) and $`\mathsf{cm}_{\mathsf{chg}}`$ (32).
- *A stamp* has a nonzero count (4), that many bodies, a flag byte, anchors, the length of the evidence (4) and the evidence. Flag 1 means one anchor. Flag 0 means one for each body, not all equal. An anchor is given by its chain length ($\lceil \mathsf{dH}/8 \rceil$).
- *A block* has a count (2) and stamps, then a count (4) and mints, each an id (32), $\kappa$ (32) and a value (8).

#### 18. Domain tags

All the tagged hashes of §0 are BLAKE3, which is cheap in proofs over binary fields, and a number tells them apart. *Names in Lean and tags* lists the core's numbers, of which 64 to 68 name the functions of §13. These ranges are set aside for other uses.

| Tags | Use |
|-|-|
| 43 to 47 | Other Lean models |
| 48 to 53 | The channel wallet |
| 128 to 191 | Virtual actions, then other Lean models |
| 196 to 207, and blocks of ten above 1,000 | The cycle and its variants |
| 216 to 249 | The transparent pool and the default memo |
| 251 to 255 | Other payment protocols |

#### 19. Claims

Appendix D proves that these rules, with the slots given here, are safe. The shielded pool creates no value, a note is spent once, a nonce is used once, spends are authorized, transactions are not malleable, and blocks can be undone. A block's bytes are canonical, given those of its proofs, and fixed by its header. The proofs are partly in Lean. They take witnesses, single-use transparent ids and trusted upgrades as given. They hold for every hash that splits as in §13, up to a collision or preimage among listed calls, a forgery or a lost key.

Whether each rule is needed is tested by [four programs](../../code/systems/recursive-design-specification/deletions/). Their attacks fail while every check and hash input is present, and succeed once one of them, or for some attacks two or three together, is disabled. Three of them work on the Lean definitions. One runs 157 attacks against a small ledger that uses a toy hash and a simplified history slot, and Lean proves its verdicts under the specified window (`AttackTraces.needed`), where one of the attacks does not apply. Another produces, for each of the 16 labels of §13, byte-level evidence that a spent note is unspent, and only that check rejects it. A third looks for thefts from a spread quorum, and finds one whichever of [59] to [64] is left out. The last strips checks out of [the device's firmware](../../code/shared/device-shell/), after which the firmware answers requests it used to refuse. Labels for which the programs show less than a loss appear in the table, which leaves out the checks of joint bundles. For check [5], see *Names in Lean and tags*.

| Labels | What the programs show without them |
|-|-|
| [idx], [dLen] | No attack of their own; they help the proofs |
| [i_an_e] | Under the specified window, attacks only with [xe] or [age] disabled too |
| [one], [1], [i_mk_nk], [i_nf_j] | No attack; they serve privacy |
| [4], [5], [65] to [78], [81], [83], [84], [86] | A bad request or state is accepted, and the test stops there |
| [87], [88], [91] to [93], [100], [103], in *Memo* | The same |
| [44], [79], [80], [82], [85], and the other checks of *Memo* and *The channel wallet* | Not covered |

#### 20. The back ends

The back end turns the wallets' proofs into a block's evidence, and blocks take no bare wallet proofs. Each branch row names one. It is either the cycle, or a fixed number of layers (three, or more with the options below), which bounds the depth to which extraction is assumed.

Both use Reed–Solomon codes over binary fields, sumcheck, hashed transcripts and masks. In both, members sign with a variant of SPHINCS+C on BLAKE3, sized for $2^{64}$ signatures per key. *Parameters* has the details, and Theorem 5 describes the mechanical check of the circuits.

**The cycle**† has one shape of proof, which pays, lifts, merges and cuts at any depth. We assume extraction at any depth, in the presence of signers and including the inner proofs, and that nobody finds the simulation trapdoor. Its proofs hide computationally, and its block proof hides only if the block prover follows the duties in *The cycle, and either order*.

**The seal** closes the bounded-depth variant. Its three layers are the history proof, the proofs of $V$ and $S$, and the block proof. The proofs of $V$ and $S$ take 79 kB each, and a stamp in the mempool is simply a set of them, in which $V$ shows $(H_V(X(0)), \mathsf{anchor})$. A miner or stranger verifies them all in one masked proof, which also does the lifts.

For each group, $\mathsf{Check}$ reads $H_V(X(0))$ and the item of $S$. In place of each group's anchor it reads one table of anchors, and the seal shows that every $V$ holds at some entry. The seal itself shows nothing more of the wallets' anchors, if the block prover is honest and its hash, BLAKE2b, is ideal, although a default payment's anchor follows from its expiry (§14). The table lists the anchors held before the block, oldest first, up to the least anchor that the stamp names. It starts at epoch $\max(e, \mathsf{ep}(\ell) - 1)$, for the stamp's least epoch $e$ and greatest anchor $\ell$. So each entry is a named anchor or one lift below all of them, and under [one] a single anchor is named.

The validator itself tests that there are 1 to $\mathsf{cap}$ groups, that their words are distinct and that the table is not empty. The evidence must start with the byte 1 and then, as a salt, the table's last anchor. The verifier parses the rest exactly, in the least size class that fits.

Two options extend the seal. For high loads, *the tower* adds a layer, and seals batches of 1,024 groups. *Ranked merges*†, a back end of eight layers, [let strangers merge two deep](../short-proofs/short-tower-block.md).

### Parameters

This part sizes the proofs and the signer, and says what the sizes rest on.

**How the proofs are built.** Each is an interactive oracle proof on Reed–Solomon codes in characteristic 2, for a circuit of hash calls and quadratic constraints. The prover lays its witness out as a table, encodes the rows, and commits to the columns by a Merkle tree. The verifier asks for a random combination of the rows, a *fold*, and opens a few columns to check it. That is one *level*, as in the Ligero of [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). To save bytes, a further level can commit to the fold under a new code instead of sending it.

The bounded-depth variant's $V$ and $S$ have a single level, checked by our [polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). The other proofs turn claims about bits into claims about field elements by a ring switch, the technique of [Diamond and Posen](https://eprint.iacr.org/2024/504), and then run several levels. The seal and the cycle's proofs end in the multiplier test.

Each proof of the cycle, or *step*, commits to all its wires first, and folds its claims about the constraint matrices. The bounded-depth variant's proofs and the history proof commit only to the inputs of hash calls, to hints and to some wires of the adders, and in $V$ and $S$ also to the calls' outputs. Layers of sumcheck, in the style of GKR, recompute the rest. A round of Keccak takes one layer. BLAKE3 takes four, or none in the history proof.

A transcript binds the circuit and the statement first. Some rounds *grind*, which means that the prover must find a challenge with a given number of zero bits. A round with $\Delta$ bad challenges in $\mathrm{GF}(2^{128})$ grinds $\lceil \log_2 \Delta \rceil + 8$ bits in $V$ and $S$, and $\lceil \log_2 \Delta \rceil + 4$ in the seal. The cycle's steps grind only before queries. Hiding proofs pad their messages and add random rows, and $V$, $S$ and the steps hash their columns as cosets.

In the table, slashes separate the levels. Scripts count the bytes of [the first four proofs](../../code/recursion/self-verifying-proof-format/levels.py) and of [the next two](../../code/short-proofs/recursive-inner-proofs/sizes.py). The last three sizes are from [a run of the wallet's provers](../../code/short-proofs/graded-tower-seal/proofs/wallet.out) and from [the seal's formats](../../code/recursion/masked-wallet-aggregation/sizes.out).

| Proof | Hash | Bits per symbol; per challenge | Inverse rate | Queries | Grinding bits | kB |
|-|-|-|-|-|-|-|
| Mergeable proof | BLAKE3 | 64; 192 | 25 / 264 | 48 / 16 | 21 / 16 | 80.9 |
| Block proof | BLAKE3 | 64; 192 | 74 / 462 | 36 / 14 | 21 / 20 | 59.8 |
| Wide merge | BLAKE3 | 64; 192 | 2 / 6 / 17 | 237 / 91 / 32 | 16 / 14 / 14 | 414 |
| Wrap of a wide merge | BLAKE3 | 64; 192 | 13 / 67 | 63 / 21 | 17 / 16 | 139 |
| History proof | BLAKE3 | 32; 192 | 34 / 288 / 3,200 | 56 / 36 / 25 | 16 to 19, and 8 at folds | 168 |
| Sync service's proof | BLAKE3 | 32; 192 | 48 / 256 / 1,536 | 45 / 32 / 24 | 16 to 20 | 133 |
| Bounded-depth $V$ | SHAKE128 | 16; 128 | 34 | 26 | 17 | 78.7 |
| Bounded-depth $S$ | SHAKE128 | 16; 128 | 32 | 27 | 15 | 79.3 |
| Seal of 1,024 groups | BLAKE2b | 32 and 128; 128 | 13 / 72 / 503 / 2,012 | 59 / 37 / 25 / 11 | 17 to 22 | 152 |

A lower rate costs the prover more encoding, and lets the verifier make fewer queries. So the block proof, which stays on chain, has lower rates than a wide merge, which joins many proofs at once and is never sent. Nor is its wrap, the first of two steps that bring it back to the mergeable shape. The history and service proofs are verified inside other proofs. A seal of 16 groups takes [85 kB](../../code/recursion/masked-wallet-aggregation/prototype/summary.out). The tower puts batches, on BLAKE3 and never sent, under a block proof on BLAKE2b, and [its page](../short-proofs/graded-tower-seal.md) has their sizes.

On the cycle, $V$ and $S$ are constraints within steps, rather than proofs of their own. The prover expands its randomness from a seed, and the block proof is not masked. The cycle's proofs carry a *circuit key*, the hash of the circuit files, and the branch row's settings lie outside it. The circuits hold constants that depend on the network and on $\mathsf{chainid}$, so each chain has circuit files of its own.

**What the soundness rests on.** With uniformly random challenges, and counting the bits of grinding, we compute that one attempt to cheat at any round of these proofs succeeds with probability at most $2^{-132}$. We count the errors separately for [the cycle](../recursion/self-verifying-proof-format.md), [the history and service proofs](../short-proofs/recursive-inner-proofs.md) and [the seal](../recursion/masked-wallet-aggregation.md). They are errors per round, and do not add up to a security level for the recursion. The proofs on BLAKE3 draw their challenges from calls under public keys, and [we assume that such calls act as a random oracle](hash-modes.md).

The counts use three results of ours on Reed–Solomon codes, which Lean checks in whole or in part. One is the multiplier test (`basic_powers_form`). The others are in [our analysis of folded levels](../short-proofs/folded-tower-openings.md): a bound for the seal's folds, which follow out-of-domain samples (section 4 there; `samples_line_folds`), and a count of bad challenges near the Johnson radius (`johnson_count`). The shorter block proofs of Appendix H need a fourth, our [projected-quotient test](../short-proofs/projected-quotient-testing.md). The two direct proofs, commit-first and four-layer, use its form with many short samples (Theorems 1G and 4 and Lemma 6 there; `general_sample_names_form`, `spread_one_set_packed`, `column_bound_one_set`), and each layer of the terminals uses [its staggered form](../short-proofs/projected-quotient-staggered.md) (`staggered_test_form`). The test's errors at the commit-first proof's shapes are checked by Lean's kernel (`shapes_certified`, from a form with larger constants). For the four-layer proof and for the terminals, they are computed by our scripts only.

[Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) also prove a count near the Johnson radius, and [Jo](https://eprint.iacr.org/2026/891) carries such counts to many rows at once. With this published count in place of ours, the history proof keeps 159 bits per round, the service's proof 143, and the cycle's levels before the last 132. The same count gives the seal's levels before the last 106 bits, and [its last level 76 to 84](../recursion/masked-wallet-aggregation-layouts.md), although we have not proved that the seal's levels compose on it.

The multiplier test has no full substitute. Published coding bounds [give](../../code/short-proofs/folded-tower-openings/seed_pairs.py) the cycle's proofs 38 to 43 bits per round (31 to 43 by unique decoding alone), and the bounded-depth variant's $V$ and $S$ about 39, against our 132 and 136. That is a weaker guarantee for the same protocol. An argument of ours, on top of the published count near the Johnson radius, gives all these proofs 44 to 47 (section 6 of [the analysis of folded levels](../short-proofs/folded-tower-openings.md)). With an extractor that list-decodes, the cycle's proofs reach 52 to 54, and $V$ and $S$ about 55 (Appendix F of [the graded tower and the seal](../short-proofs/graded-tower-seal.md)). The rest comes from the test.

The cycle can do without the test by sending its last fold in the clear, at a cost in bytes. Appendix H compares [the three variants that do so](../short-proofs/self-verifying-proof-coding.md).

| Each fold rests on | Mergeable proof | Block proof |
|-|-|-|
| The count of Dao, Kominers and Thaler | 104 kB | 66 kB |
| Our cube-root bound (Lemma 4(i) there) | 128 kB | 107 kB |
| The unique-decoding bound of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654), with our Lemma 5 there | 270 kB | 212 kB |

At every size, the rest of the analysis is our own: the composition of levels, the sumchecks, the ring switch, the fold of claims, the masks and the compilation with a hash.

**Uncommitted wires.** [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir applied to GKR with a commitment. For any hash, any given circuit has an equivalent one for which false outputs can be proved. Like GKR, all of the bounded-depth variant's proofs leave wires uncommitted, and so do the history and service proofs. Among the options of Appendix H, so do the three layers of the 15 kB block proof and part of a proving device's proof.

Against such an attack we have only that the circuits are fixed by their digest and can be rebuilt from source. The mechanical check in Lean does not help, since it admits extra constraints. Section 8 of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md) says more. The cycle's steps and block proof commit first (Theorem 5(c)), but it is not proved here that this excludes the attack.

A hash that we model as one proof's oracle may also be computed by a circuit, in that proof or below it. On the cycle, every step computes its own. Under the seal only the history proof does. It also computes 12 of the 24 rounds of the permutation in SHAKE128, the oracle of $V$ and $S$. The tower adds a case, since $V$ and $S$ compute BLAKE3, the batches' oracle. An argument against theft adds one more, since it idealizes the signer's hash, which $S$ computes.

**The default signer** is [our variant](../signing/recursive-hash-signer.md) of the SPHINCS+C of [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778), on BLAKE3 and at [parameters of our own](../signing/hash-signer-many-keys.md). A key takes 32 bytes. A signature [takes](../../code/signing/recursive-hash-signer/) 29,436 bytes, and 1,663 compressions to verify. Seeds need at least 192 bits.

- Hash values have 24 bytes.
- The hypertree has height 64, in 12 layers whose heights are 5, 5 and 6, four times over.
- FORS has 26 trees of height 8, and 11 further bits of the message digest must be zero.
- A one-time key has 77 chains, with base-4 digits that sum to 84. The signer takes the least counter that gives this sum and keeps each chain step within the circuit's window of 15 chains.

All builds of the firmware must sign bit for bit alike. A second build that makes different valid signatures would use one-time keys twice (Appendix G, *Hash signer*).

### Wallet and policy

Consensus says which transactions are valid. This part says which ones honest software makes, relays and mines. Most of its rules serve one of three aims: that payments look alike, that a debt is paid once, and that a peer cannot make a node work for free.

None of it is consensus, except the transparent pool's rules and caps (§15.1) and the rules on headers and time under *Intake*. Parts 1 to 4 follow the Lean program, except where marked †, and part 5 lists duties outside it. The wallet is the scanning wallet, since hosts that use private reads† are outside the program. Throughout, $\ell$ is the length of the chain held, and blocks more than 100 deep, the *reorg depth*, are taken as final.

**1. Plan.** A request lists inputs (address, note) and outputs $(\mathsf{pk}, v, \mathsf{seed})$. It also gives the fee note's owner $`\mathsf{pk}_{\mathsf{chg}}`$, $\mathsf{feemax}$, $\mathsf{vbal}$, $\mathsf{id}$, the expiry, the transparent digest and the memo. Let $z$ be a fresh word and $x$ the epoch of the tip block. Two settings enter as well. A long approval may be proved up to $\mathsf{win} = 2$ epochs ahead, and the margin $L$, here 0, belongs to a window rule that we do not use (section 13 of [the tower design's specification](tower-specification.md)).

*Draft.* All of the plan's randomness comes from one key, which hashes the whole request. So different requests get different randomness even if $z$ repeats. The key is $`\mathsf{ck} = H_{\mathsf{ck}}(\mathsf{hk}, z, H_{\mathsf{view}}(\dots))`$, where $`H_{\mathsf{view}}`$ takes these words in order:

- $\langle \mathsf{branch}, \mathsf{pid}, \mathsf{win}, \mathsf{MAX} \rangle$, $`\langle C + 2^8 \mathsf{lgE} + 2^{16} \mathsf{dI} + 2^{24} \mathsf{dH}, L, n_{\max} \rangle`$ and $\langle \mathsf{lag}, \mathsf{room} \rangle$;
- $`H_{\mathsf{view}}(\mathsf{avk}, \text{transparent digest})`$, $`H_{\mathsf{chunk}}(\text{memo})`$, $`\mathsf{pk}_{\mathsf{chg}}`$, $\mathsf{id}$ and $\langle \mathsf{vbal}, \mathsf{feemax}, x, \mathsf{expiry} \rangle$;
- $\langle \text{number of inputs} \rangle$, each input's $\mathsf{cm}$, and each output's $\mathsf{pk}$, $\langle v \rangle$ and seed.

Write $`\mathsf{co}(i) = H_{\mathsf{coin}}(\mathsf{ck}, \langle i \rangle)`$. Then $\tau = \mathsf{co}(0)$, and the ground is $u$ if $\mathsf{id} \ne 0$, and otherwise the first input's $\mathsf{cm}$. Input $i$ has $\theta = \mathsf{co}(4i + 4)$ and its address's $\beta$. Output $i$ has $\theta = \mathsf{co}(4i + 1)$, $s = \mathsf{co}(4i + 2)$ and $\beta = \mathsf{co}(4i + 3)$. The fee note has $w = \mathsf{feemax}$. Finally $`e_{\max} = x + \mathsf{win}`$, or $2^{64} - 1$ if $\mathsf{expiry} \ne 0$ or $\mathsf{win} = 0$.

The draft is refused if the sums do not balance, if $w$, some $v$ or $\lvert \mathsf{vbal} \rvert$ exceeds $\mathsf{MAX}$, or if $n$ is outside 1 to $`n_{\max}`$. It is also refused for equal or spent inputs, no ground, $\mathsf{expiry} \ge 2^{32}$, or more than $2^{15}$ words of memo.

*Order.* The actions are shuffled. Number the inputs and then the outputs from 0, and sort the numbers $i$ by rising $`H_{\mathsf{coin}}(\mathsf{ck}, \mathsf{ck}, \langle i \rangle)`$. List the inputs in that order, renumber them, and draft again. It is this second $\mathsf{ck}$ that counts.

*Close.* For the renumbered order $o_1, o_2, \dots$, let $`\mathsf{co}'(i) = H_{\mathsf{coin}}(\mathsf{ck}, H_{\mathsf{view}}(\mathsf{ck}, \langle o_1 \rangle, \dots), \langle i \rangle)`$.

- The fee note has $\mathsf{rcm} = \mathsf{co}'(0)$.
- The total $\sigma$ starts from the low limb of $\mathsf{co}'(1)$, and $\mathsf{owed}$ starts at 1 exactly if $\mathsf{id} = 0$.
- If no note is spent, $\mathsf{avk}'$ is the account with seed $\mathsf{co}'(2)$.
- Group $j$ has $\zeta = \mathsf{co}'(8j + 5)$, and its $i$-th unused position has $\beta = \mathsf{co}'(8i + 6)$. Only the last group can have any.

The plan keeps neither $\mathsf{ck}$ nor the request's order. No descriptor reads the memo, so the memo is set now, once.

*Prove.* The witness sets $\mathsf{new}$ in group 0, $\mathsf{byU}$ there if $g = u$, and $\mathsf{byCm}$ at a note that is the ground. Unused wires are 0, as are $\tau$ and $g$ in a group that does not show the ground. Every group but the last has $`\kappa_{\mathsf{chg}} = H_{\mathsf{own}}(0, 0)`$. The host tests the inputs and $V$ before it releases anything.

*Spread.* A spread quorum signs one range, of $c \ge t/r$ groups, and each $\zeta_j$ is replaced by $`H_{\mathsf{spread}}(\zeta_j, \langle j, b_j, r \rangle)`$. The host picks the bounds $b_j$ for the signers that it expects, so a member who drops out may force a new plan.

**2. Time.** A version's anchor, expiry and moment of release are all visible, and each could tell one wallet from another. So wallets round the first two to a common grid, and randomize the third. On the chain of most work, a plan takes

```math
b = 8 \lfloor (\ell - 10)/8 \rfloor, \qquad \mathsf{expiry} = b + 56,
```

which puts the expiry 39 to 46 blocks ahead. For example, every wallet that plans at a length from 1,002 to 1,009 has $b = 992$ and expiry 1,048. Its versions use the anchor $\mathsf{expiry} - 56$. So the anchor reveals nothing beyond the expiry, and a slow approval needs no new $V$.

Inputs must lie below $b$. When $`\ell < 18`$ or the expiry is 0, they lie below the newest grid anchor that is 8 deep. A server that holds blocks back can still mark a version, so headers should come from two sources†.

*Release.* If the user asks for a life over 40 blocks, the excess is rounded up to a multiple of 8 and added to the expiry. An anchor $a$ *lives* while $\ell \le \mathsf{exp}(\mathsf{ep}(a))$. In full, a version's anchor is chosen as follows.

- The first version takes $a = \mathsf{expiry} - 56$, if that is on the grid, positive and at least 8 deep, and $\ell + 6 \le \mathsf{exp}(\mathsf{ep}(a))$.
- A later version keeps the previous version's anchor, while that is on the chain and lives.
- Otherwise the anchor is $8 \lfloor \min(\ell - 8, \mathsf{top})/8 \rfloor$, with no rounding below 8. Here $\mathsf{top}$ is the last chain length in the epoch of an earlier version that still lives, or $\ell$ if there is none. So losing an anchor to a fork does not by itself push a payment into the next epoch, where it would show a new nullifier.

A version leaves only on that anchor, and only if $\ell + 6$ is at most its *last height*. This is the least of its expiry (if not 0), $\mathsf{exp}(e)$ and its transparent section's expiry. A section beside a bundle takes the bundle's expiry or, if that is 0, $1024(\lfloor h/1024 \rfloor + 8)$ when planned at height $h$. A section alone lives 40 blocks.

The version is released 30 s after a *trigger*, plus a random word modulo 60,000 in milliseconds. The trigger is the user's order, the approval, a new tip or the previous release. So work that takes under 30 s leaves no trace in the time. If the work takes longer, the trigger moves by the least multiple of 90 s that covers it.

From 4 blocks after the last try, a live version is resent, or *bumped* to a higher fee (part 3). If its anchor is lost, the program acts at the next tip. Each try goes through a different node from the last: of $k \ge 2$ nodes, it takes number $(\text{previous} + 1 + (y \bmod (k - 1))) \bmod k$, for a random word $y$.

*Long approvals* have expiry 0 and $`e_{\max} = x + 2`$. They are the user's choice, and observers can see it. The first version has $`e < e_{\max}`$, and later ones go at most one epoch beyond the first.

*Retries.* An *act* is what the user means to do, such as one payment, and it may take several plans. Two transactions that share an input cannot both be mined on one chain, and that is the wallet's guard against paying twice. We say that one plan *meets* another if it spends one of the other's inputs.

A retry must meet an approval that is still live. Even a lapsed approval could be mined on a fork, until it is *dead*: its nonzero expiry, or $`\mathsf{exp}(e_{\max})`$, is more than 100 below $\ell$. Until then every new plan of the account must meet it, or the user is asked. A malicious host need not obey, and then a second approval is a second payment.

A plan that meets a released plan can expose one of the released plan's nullifiers for a second time. When a retry has to be unlinkable to a version of epoch $e$, it waits until its own anchor $a$, which is $b$ by default, has $\mathsf{ep}(a) \ge e + 2$†.

*State.* The disk holds a view of the chain, with the headers' times, under a tag of the keys and a MAC keyed by them. Anyone who has the viewing key and can write the disk counts as a malicious host. Plans, paths and reads are tested and never believed. A plan that others can read or write counts as revealed.

The host shows, plans and releases nothing unless its view is fresh. It must have adopted a tip since it started and within the last 900 s, and one of the last 11 header times must be at most 900 s old. Otherwise it asks the user, whose yes lifts both clock tests for 600 s. On a restored host, one mined block with a false date passes these tests. So the host should use the median of the 11 times, and a second source of headers†.

A version also needs the user's order to pay that plan, given since the host started and at most 40 blocks ago. Each version renews the order. The inputs must be held, and the plan must not be *void*. It is void once an input or its $\mathsf{id}$ is spent, its txid is mined, or its nonzero expiry or $`\mathsf{exp}(e_{\max})`$ is below $\ell$. The host keeps a plan until it is void at the reorg depth.

Three more rules† deal with accidents to the kept plans. A software release that changes the number of accounts, the disk key or the file format converts them, or installs only when none is open. An unreadable disk is preserved, and stops the host until the user says to go on. After that, and after a start from the seed or a backup, the screen warns of pending payments for an approval's life plus the reorg depth. A long approval lasts to height $\mathsf{exp}(x + 2) = (x + 4)E - 1$, three to four epochs ahead, so for these the warning stands for [11 to 14 days](../../code/systems/recursive-design-specification/limits/limits.out).

*Inputs.* The candidates are the held notes that suit the request and that no live plan locks. On a retry they are the held inputs of kept plans. The host sorts them (see *Picks*) and makes two passes.

1. It goes through the kept plans that are void and unmined. For each one that neither the transparent input id nor an earlier pick meets, it picks the first candidate that the plan spends and that fits.
2. It picks each note that still fits, up to the count wanted. That count limits only this pass, but all the picks together must fit.

The host refuses if a plan of the first pass is left unmet without the user's consent. If it picks any note, it also refuses while any candidate lacks its path or reads.

*Program.* The wallet is one pure step function (`ConsentProgram.step`, under `ConsentProgram.gate`). Its inputs are a boot on any disk, bytes from peers, the device's replies, the user's acts, clock readings and randomness. A shell† moves the bytes. The program adds these rules, in which $m$ is the fee per unit of part 3.

- *Chain.* A host of single accounts gets its viewing keys from the device at each start, on approval. It never shows a chain shorter than its disk records, even after a rescan, and it says so†. The first cure is another server, and the last is a restore. It must stop on a fork below the reorg depth†, which could revive an approval that it has counted as dead and so make it pay twice.
- *Owed plans.* A kept plan of an unpaid act is *owed*, unless it is signed, has the user's order and can still leave. To a new act for the same payee's fingerprint, it is always owed. Each new plan of its account must meet it, or the user is asked. If another account is to pay that fingerprint, the user is always asked. Lapsed, refused and dropped plans lock nothing, and the screen lists each kept plan with its state and depth†.
- *Waivers.* The user's yes to that question is a *waiver*. It stops the void plans that it waives, names the question that it answers†, and holds for one act, one tip and 600 s. It holds for a retry only if the retry must spend the same inputs again. It does not hold while a spend that displaced the old plan is under 10 deep.
- *Waits.* An order to pay waits while either of two events is under 10 deep. One is that an input of an unpaid act was spent, in which case that act's plan is dropped at once. The other is that a kept plan was mined and was not an ordinary payment. An ordinary one has the user's order, is signed, live and not stopped, goes to other payees, and was mined with all its inputs spent in that block.
- *Stale orders.* An order names the tip of the screen that the user read. The host shows the screen again, instead of paying, if that tip is lost or over 8 blocks old. It does the same if a kept plan has since been mined or an own note or coin spent, if the act is already paid or replaced, or if the order waited through a *sleep*, a gap of 600 s that the host did not see.
- *Versions.* All versions leave at one point in the program, under the tests above, which run again when the timer fires. The bytes go 15 s later, or 45 to 105 s after the trigger. A sleep, or a clock set back, drops all orders and timers. An earlier version with $`\mathsf{exp}(e) < \ell + 6`$ counts as none, so a payment can move to the next epoch, and show its words there, up to 6 blocks early.
- *Bumps.* Any full block since the last try, and not only one of the last 8 (part 3), allows a bump. A transparent fee rises only by a new approval. It also takes in a remainder too small for change, within the cap, which marks the payment.

*Picks.* The program sorts the candidates in this order.

1. Inputs of owed plans lead, but only until the act is covered, and not after a waiver, which can then pay twice. All owed plans should be met, the same payee's first†.
2. Unless the user names the value to spend, next comes the oldest note or coin worth over $4m$, provided that the act can then be covered. This is a guard that needs no memory. A restored wallet's retry usually picks the same note as the first try, and so meets it. This can fail if that note was in use, set aside, too old or not yet spendable at the first try, or if an owed plan's input led instead. The note leads even if it costs another group, so a payer who plants notes can mark later spends by their size.
3. Then come the largest, so the values predict the pick. Notes worth up to the fee cap fill positions that would otherwise hold padding.

The notes' ages must need fewer than $K$ reads† over the whole payment, although consensus limits only each group. A payment has at most 64 inputs and 22 groups. One from transparent coins has at most 3 of them and 14 signatures in all. Each such coin must be 10 deep and, at $t$ signatures per coin, worth over $5mt$.

**3. Fee and relay.** One measure of size covers every kind of payment. A payment counts as

```math
u = \max\big(1, \text{groups}, \lceil \text{body bytes}/3800 \rceil, \lceil \text{transparent bytes}/3900 \rceil, \text{transparent outputs}\big)
```

*units*, so a default payment is one. Honest blocks stop at 500 units, which is 6.7 such payments per second.

The least fee is $m$ per unit, and fees are ranked only by powers of two. A payment's *class* is 0 if $`\mathsf{fee} < mu`$, and otherwise $\min(8, 1 + \lfloor \log_2 \lfloor \mathsf{fee}/(mu) \rfloor \rfloor)$. So class $k$ costs $2^{k-1} mu$.

A host pays $mu$ and has the user sign $\mathsf{feemax} = 4mu$, which leaves room for two bumps. A transparent payment's fee lies between the same two values. A bump doubles a fee $x > 0$, if $2x \le \min(\mathsf{feemax}, 4mu)$ and one of the last 8 blocks, mined since the last try, was *full*. A full block has over 436 units, as counted from the bodies and transparent bytes that the host holds.

Hosts count 17,088 bytes for each transparent signature still to come, so a coin with one signer costs $5m$ to spend. Once $m$ is above 1,638 base units, as at the 10,000 of the two rows to which Lean applies `std_run`, that exceeds the least output of $2^{13}$, and coins near the minimum cost more to spend than they hold. A chain with such fees should raise the minimum to at least $5m$.

*Mempool.* A node has one mempool, with 2,000 units of *room*, ordered by falling class and then by age. An entry has $u \le 500$ and takes $\min(u, 64)$ units of room, each good for 170,000 bytes. It is *wide* if $u > 64$. It has at most 16 confirmed transparent inputs, 48 signatures and 12 transparent outputs†. Two entries are *rivals* if they share a tachygram or a transparent input id.

A node keeps one set of transparent signatures for each txid†: the smallest that it has seen to be valid at its tip. It mines that set, and refuses versions with a larger one.

Let $h$ be the next block's height. The node runs the following tests before it checks an entry's proofs, and again afterward. It refuses the entry in any of five cases.

1. It is malformed, with no tachygram or id, or with a size out of range.
2. It is unpaid, that is, in class 0.
3. It is about to lapse, with a last height below $h + 3$.
4. It has rivals and does not outbid them. To outbid them, it first has its room and its $u$ raised, where smaller, to the rivals' sums. These sizes must still be in range, and they stay raised. It must then pay the rivals' fees plus $mu$, and be in a higher class than each.
5. There is no room for it. Its class is below the current minimum, or the entries of its class and above, itself included, need more room than 2,000 or than $500(\text{last height} - h - 2)$, or it would be the third wide entry among them.

After an admission, lower entries stay up to the first whose room does not fit, and the rest are evicted. The minimum class then rises above that of the first one evicted, until the next tip.

At a new tip, entries leave if they are mined, invalid or past their last height. The evicted entries, other than replaced rivals, are offered again, latest first and up to 500 units of room per class. So are the payments that a reorg gives back. Whatever a mempool within 64 units of full then refuses or evicts is set aside once more.

*Strangers' stamps* compete under the same rule, with a score in place of a fee. A stamp must cover $s \ge 2$ payments of the node's block template, sorted as in §12. It scores $2s - 1$, less 1 if its anchor is below the block provers' (part 4), and must score more than its rivals together. So a stamp on four payments, with 7, displaces the two stamps on its halves, with 3 each.

The rule is run with $m = 0$, with $u$ and room both equal to $s \le 500$, with 64,000 bytes per unit, and with 1,000 units for both mempool and block. The class is $1 + \lfloor \log_2 s \rfloor$, or 0 if $`s < 2`$ or the score is below $2s - 2$. A stamp held past a tip keeps its position, is scored again and falls to class 1.

*Miner.* A template takes, in mempool order, whatever fits and passes §12, counting each entry at its unraised $u$. If 4 divides $h$, a wide entry goes first when that order, judged by fit alone, pays strictly the most. No lottery shares out a block, so blocks that are full at a wallet's class keep it out.

The miner tests its own block. If the block fails, it finds the first failing piece by bisection, keeps the pieces before it, and bars that piece's tachygrams and ids for 64 blocks†. Of a failed stamp it keeps what passes within a budget of tests, trying the whole and then halves, the left and smaller half first. A peer with 4 failed checks goes unread until the next tip†.

To catch up, a node names its final height and the blocks that it holds above it. The peer sends the first missing blocks of its best chain: up to 48 blocks and 8 MB, but at least one. Failing that, an archive does. The reorg depth is a setting, and must be below $\mathsf{lag}$.

*Intake*† is how nodes and hosts read what peers send.

- Every header field has a fixed size. The header commits to the branch (§8), and nodes and hosts refuse any other branch. Without this rule, blocks with no bundle would be valid on both sides of an upgrade, and miners on the old branch could undo payments or split the chain.
- A header's time lies above the median of the last 11, at most a fixed span past it, and at most 2 hours ahead of the clock. A header too far ahead waits, and is not invalid.
- Every count or length from a peer is tested against its cap and the bytes left, before anything is allocated. No block message may exceed the largest valid block, and none within that size is dropped for its size.
- A version offered to the mempool takes at most the bytes of 64 units of room, plus $2^{22}$. Before hashing anything, the node tests that its body has at most $2^{21}$ bytes and 500 groups. A branch row's $\mathsf{cap}$ is at least 500.
- Tests run cheapest first: length, the header and its work, the parent, parsing, the header's words, §12 and the transparent signatures, and last the proofs.
- Bytes that do not match the header's words condemn the peer, and not the header. Missing evidence gives no verdict and stores none, and nor does a local fault, such as a helper process that is silent, dead or garbled. A failed disk write stops a host.
- Encodings are canonical. Responses count only if asked for, and are charged to the asker. Refused bytes are metered for each connection, at 7.6 MB per tip, by size class and kind.
- Jobs, device requests and state transfers have caps, and state is sent in pages.
- A node that sees more work on a fork below its reorg depth must alert its operator and stop mining.

**4. Block anchors, compaction and branch tables.** A block's stamp names one anchor, and lifts go only forward, so everyone needs to know which anchor that will be. A block prover on a chain of $\ell$ blocks names $16 \lfloor \ell/16 \rfloor$. Strangers lift no higher, and versions anchored above it wait.

*Compaction.* Below the reorg depth, an archive may replace the stamps of many blocks by fewer proofs. Each is a *cutoff* anchor with evidence, and a body of epoch $e$ in block $h$ goes under the cutoff

```math
\min\big(16 \lfloor h/16 \rfloor, (e + 1)E + \mathsf{lag}\big).
```

A valid version anchored above its cutoff has no such proof, so its block keeps its stamps.

A compact block holds a count (4 bytes) and the bodies, the number of each body's proof (2), a count (2) and the stamp digests, and a count (4) and the mints. It need not be sorted, and must fit twice the limit on bodies. A syncing node rebuilds the header, and runs §12 on each body in turn, alone and at its proof's cutoff. That anchor must be held at the body's block and have epoch $e$, but the formula is not tested. The node checks each proof on the groups that name it. It takes a file of blocks, all of one branch, whole or not at all.

One proof can serve a whole epoch† if each group has a public bound on its hidden index into the table of anchors (§20). The node computes that bound, as the newest anchor of epoch $e$ that the group's block holds. The table is filled to $2^{13}$ entries with copies of the first, and its last entry is the salt.

With ranked merges, a mempool holds a merge proof only over bundles that it admitted on their own proofs.

*Branch tables.* Only the test run for a software release admits a table, since a device leaves out the validator's tests of §16. A device refuses a table unless [82] all of these hold.

- Branch numbers are below $2^{32}$, and no two rows share a branch number or a circuit digest.
- All rows share $`\mathsf{alg} < 256`$, $d$, $\mathsf{pid}$, $\mathsf{MAX}$, $\mathsf{lgE}$, $L$, $\mathsf{lag}$, $\mathsf{dI}$ and $\mathsf{dH}$. There are 1 to 256 single accounts.
- Joint bundles are off, a block may hold at least one stamp, and $`\lceil n_{\max}/C \rceil \le \mathsf{cap}`$.
- $`0 < r \le t_{\max} \le r \lceil n_{\max}/C \rceil`$, and $`t_{\max}`$ never falls. Also $`t_{\max} = r`$, except under spread or the either-order option. The cc words are on only under that option or the cycle.
- Each row lists one or more distinct memo versions, all with one length of text. Each is numbered below 128, and has $g > 0$ keys and one entry per group. A number names the same format in all rows.

A software release also tests that under each row the default plan can spend for every account.

- $\mathsf{win} \ne 0$, and change is not folded into the fee note.
- $`3 \le C \lfloor n_{\max}/C \rfloor`$, $`t_{\max} \le r \lfloor n_{\max}/C \rfloor`$ and $`d < 8`$.
- $\min(16, E)$ divides $\mathsf{lag} + 1$, so that the anchors' epoch turns on the block provers' grid.
- Each memo version differs from the mints', has $g \le 256$, and has entries short enough that $`3 + (\text{entry words} + 1) \cdot t_{\max} \le 2^{15}`$.

A validator's own test of the rows also asks that $r$ never fall.

*The specified row* is §16 with $\mathsf{lag} = 511$, $L = 0$, $\mathsf{win} = 2$, the default memo and 8 accounts. Its policy is the one above: a grid of 8 for wallets and 16 for block provers, $b$ at least 10 deep and other anchors 8 deep, expiry $b + 56$, and reorg depth 100. A block's validity depends on neither $L$ nor a wallet's depths.

The wallet's theorems (Appendix D) are about this row. They concern safety only, and leave out stale orders, the waits and the last two tests on waivers. The theorems on tables and privacy take anchors 0 deep.

**5. Duties.** The design also relies on the following, which the Lean program does not enforce.

*Hosts.*

- Screens separate spendable from pending value, and show depth.
- The strings of transparent and mint addresses need a check word, which also covers the network and the kind. Without one, a single wrong digit burns a payment.
- A one-time key $\mathsf{avk}'$ signs one txid only.
- Whoever holds the witnesses of $V$ can prove it again, at any held anchor, until expiry. A shielding, or a plan that spends a mint, is never delegated, since a mint's prover would learn the nullifiers of all mints to that address. One address per mint limits the exposure.
- A prover's randomness hashes fresh bytes, $\mathsf{hp}$, the statement and the whole witness. Every proof is checked before release.
- A prover process runs one history proof at a time. It serves one trust domain, the usual precaution when cached tables show in timing.
- Channels to the device, a prover, a member or a payee are paired by a seed or post-quantum. They are padded and uncompressed.

*Sizes.* A valid block has [at most 8.7 MB](../../code/systems/recursive-design-specification/limits/limits.py), if the issuance rules fix at most 4,096 outputs of the coinbase. The bound allows $2^{21}$ bytes each for bodies and evidence, 2.0 MB for transparent signatures, 0.22 MB for those fixed outputs, 2.06 MB for other transparent bytes (§15.1) and $2^{18}$ bytes for the header and framing. Every cap on a peer's response derives from it. So a chain with fixed outputs must cap their number, and nodes must test at start that $\mathsf{room}$ holds them all.

A host needs only the stamp digests of the evidence. But it needs all the transparent bytes, whose digest is not a tree. With the same allowance for fixed outputs, that makes at most 6.4 MB per block before framing, against 1.1 MB for a full honest block of default payments. So a host that skips the evidence reads at most about 7.3 GB per day, even if malicious miners fill every block. The two pools have separate caps, and a joint budget would lower this bound.

*Forged tips.* The program's host checks no proof or signature. So a lying server that mines invalid blocks can make a wallet pay twice, and the waits above only raise its cost to ten blocks. Hosts should validate blocks as a pruned node does, and take headers from two sources. Checking the block proofs alone is not enough, since replays, second spends and false mints are caught by the other steps of §12. Validating in full (Appendix H) takes every proof since genesis or a trusted checkpoint, and the stored words of one to two epochs, which are 39 to 79 MB for each payment per second.

A valid private fork of ten blocks has the same effect, even on a host that validates. A second source of headers cures that if it is honest, and is a second way in if it lies. A stricter rule would call a displaced plan unpaid only once it is dead. That raises the attacker's cost to over 100 blocks, and makes the user wait as long.

*Sync.* A scanning host takes every block under the headers of most work, and paces its requests by public counts. It tests its notes at the tip that it holds, so one mined block, even an orphan, can test whether a given nullifier is the wallet's. Its birthday is the start of an epoch, at least 100 blocks before its first address, and none of its anchors lies below that.

A host that uses private reads pads its sessions to public sizes, and makes none while it waits or bumps. For epochs not yet closed, it takes a server's word (Appendix G).

*Upgrades.*

- A software release admits circuits and a verifier only if they pass the mechanical check in Lean (`mixAll`) and a count of their round errors as in *Parameters*, and their digest is reproduced by a rebuild. Each branch gets a new digest. As written, the check holds a hash constant of the test network, which another network must replace with its own.
- It only adds rows, and never lowers the number of accounts.
- The transparent pool's branch follows the table, $\mathsf{alg}$ names one key generator, and circuits for the either-order option serve every $`t \le t_{\max}`$.
- Hosts refuse an unknown branch, and stop at an end-of-support height.
- Each upgrade needs new firmware, which must sign bit for bit as the old did.

*Signers.*

- A chain has one definition of the hash signer, whose hash prefix differs from that of $H$.
- A device holds one message, shows it and signs it once. It draws no page before all its tests pass, and it shows a refusal. Approval is a different gesture from unlocking, and counts only after every page has been viewed.
- A fault in any part of a device gives no reply, and never a default value. Check [72] misses a fault that repeats. So before each export or address, the key should sign and verify a test message, whose signature stays inside.
- A kept transparent output should have an index that no address display gives, hashed from the viewing key and the first input id. Without this rule, a malicious host can send change to an invoiced address and so fake a receipt.
- The seed is read only by $T$, under the tags listed in *Names in Lean and tags*. These calls give $\mathsf{seed}'$, the transparent keys' secrets and $\mathsf{se}$, the key behind the token key, none of which leaves the device.
- Seeds have 256 bits, or 24 mnemonic words, although the hash signer's bound needs only 192. The signers' theorems assume that a seed keys nothing else.

*Users* hold the seed, the copy of any shared account, and one act at a time, which its approval uses up. A retry names the same act, and a screen shown again is read again. They compare the transparent total, and the count of pages for their own notes, which is 2 plus those that they meant. For a single account, comparing a retry's input name is optional, and our games do not assume it. Without it, a retry after a restore can pay twice.

*Shared accounts* are in the statements, the circuits and the device model. Their weak point is the founding. Devices remember nothing, so the one thing that must last is the *copy*: the members' pairs and parts, with the transparent keys and terms. It passes through untrusted hosts, where a malicious member could replace or withhold it (Appendix I). If all honest members lose theirs, the other members control the account.

- Each founding takes a fresh label, which nothing enforces. A reused label repeats keys and parts. That reveals the members whom two accounts share, and impostors at two or more foundings can get the viewing key of another.
- The copy is written once, after all the devices show the same $\mathsf{avk}$ and accept it again. It goes to every member before any address is shown. Each member first boots from that copy alone, on another host.
- Hosts keep no copy of their own. They derive $\mathsf{avk}$ and $\mathsf{vr}$ from the copy named, and stop a founding if one differs.
- Members compare the $\mathsf{avk}$ at the top of every screen with their copy's. They also compare the input names, although our proofs cover one name and not the whole list. The names are unkeyed, so anyone who overhears one can find the leaf spent.
- An address counts only if it equals the host's and is read on the asker's own device, or on $t$ devices for a non-member.
- Only the comparison on all devices stops one device from holding two seats. There is no proof of possession, so a corrupt member's seat may accept some honest signatures, which anyone who sees them can reuse there.

*Seal and tower.* The table of anchors holds $2^{13} \ge 2E$ entries. Proofs are malleable. The txid reads none of them, but the wtxid and the header do, so mempools identify entries by their bodies and tachygrams.

The quantum bound sketched in Theorem 6 of [our analysis of graded towers](../recursion/graded-proof-towers.md) must limit the work that an attacker can get honest nodes to do. For that it needs four more rules, which are settings of the node.

- Proofs travel whole and uncompressed, and one of the wrong length is dropped unread. The anchor is compared first. Relays search for no nonces, and do not relay batches.
- A block's evidence is tested only after its header's work passes a threshold that the software release sets, and for at most 27 proofs.
- Outside a block, a block proof carries two *tickets*, [proofs of work of 7.3 kB in all](../../code/recursion/graded-proof-towers/tickets.out), and is padded to a fixed length of at least 100,000 bytes.
- A block waits if its height exceeds 9/8 of the scheduled height plus 1,024. Block provers, and provers open to strangers, are capped in rate and size.

### Memo: the default payment protocol

A payee has to learn what a new note contains, and the scanning wallet has to learn it from its keys and the chain alone. So each payee's note is encrypted into an *entry* of the memo, and a wallet tries to decrypt every entry. Addresses need no state, and those of one account share eight KEM keys, so we call this the *eight-key memo*.

An entry opens in layers. Bob's KEM key gives him a word $k$, and $k$ unmasks a word $r$. In turn $r$ unmasks the value and a short text, and lets him rebuild the note. Alice reaches $k$ from her outgoing viewing key, so she too can recover what she sent. Her change needs no KEM, and takes a *change record* of two words. There is one entry per group, real or filler, so in a given format the memo's length shows only the number of groups.

**Memo versions.** A memo's format is fixed by $\mathsf{par} = \langle \mathsf{version}, g, t, l \rangle$, for $g$ KEM keys per account, $t$ words of text, and $l$ words in a KEM key or ciphertext. The default is memo version 2, with ML-KEM-1024, $g = 8$, $t = 2$ and $l = 49$. Addresses that share a KEM key can be linked by it, but each further key costs a trial per entry. Memo version 4 has $t = 16$ instead, and 5 has $g = 256$. The numbers imply no order.

A branch row lists the live memo versions, and devices and hosts refuse the others. Readers must scan forever for all that were ever listed, so no row lists 5. [103] Devices serve the single accounts $`i < 8`$. A wallet scans all eight, used or not, and a host that is given fewer says so.

**Notation.** Single letters such as $g$, $t$, $r$ and $K$ are local to this part. Numbers stand for their words, counts start at 0, and $[v, j, p] = v + 2^{64} j + 2^{192} p$. We write $A$ for the last descriptor $`A_{c-1}`$, and $`\mathsf{key}(s, a, \dots) = H_{\mathsf{key}'}(s, \mathsf{par}, a, \dots)`$. To mask a list with $`\mathsf{pad}_a(x)`$ is to XOR its word $i$ with $`H_{\mathsf{pad}'}(x, a + 8i)`$.

**Keys.** The incoming viewing key $\mathsf{ik}$, the outgoing viewing key $\mathsf{ovk}$ and the change key $\mathsf{chg}$ are $\mathsf{key}(\mathsf{vr}, a, 0)$ for $a = 0, 1, 2$. KEM key number $`i < g`$ comes from FIPS 203's internal key generation, on the seeds $\mathsf{key}(\mathsf{ik}, 3, i)$ and $\mathsf{key}(\mathsf{ik}, 4, i)$.

**Addresses.** A word $x$ gives a *public* index $\mathsf{idx}(x) = (x \bmod 2^{120}) + 2^{120} \mathsf{version}$, for handing out, and an *inner* index $\mathsf{idx}(x) + 2^{127}$, for the account's own use. A new address has $j = \mathsf{idx}(\mathsf{key}(\mathsf{ik}, 6, y))$. Here $`y = H_{\mathsf{co}}(\mathsf{key}(\mathsf{ik}, 10, 0), z, \mathsf{tip})`$, for a fresh word $z$ and the header word of the chain's tip, or $y = 0$ for the default address.

The address has the $`\mathsf{pk} = \mathsf{pk}_j`$ of §1, and its KEM key $\mathsf{ek}$ is number $\mathsf{key}(\mathsf{ik}, 5, j) \bmod g$. Its fingerprint $\mathsf{fp}$ is built in three steps:

```math
\tau = \mathsf{key}(\mathsf{ik}, 11, j, \mathsf{pk}), \qquad \mathsf{hr} = H_{\mathsf{hr}}(H_{\mathsf{ek}}(\mathsf{ek}), \mathsf{pk}, \tau), \qquad \mathsf{fp} = H_{\mathsf{fp}}(\mathsf{par}, j, \mathsf{pk}, \mathsf{hr}).
```

The *address tag* $\tau$ is a MAC that readers recompute. It is there because many addresses share one $\mathsf{ek}$, and a reader with only $\mathsf{ik}$ cannot test $\mathsf{pk}$ (see the proposition on it in Appendix G).

The address string is $j + 2^{128} (\mathsf{fp} \bmod 2^{128})$, $\mathsf{pk}$, $\tau$, $\mathsf{ek}$. A host takes it exactly when its length and first word are right, $\mathsf{ek}$ passes FIPS 203's key test, and [106] $j$ is public and $\mathsf{pk} \ne 0$. [93] The device shows $\mathsf{fp}$ only for a public $j$.

**Plan.** Let a payment have $i$ inputs, $m$ payees and change $v'$. The host expands one fresh word $z$, bound to the whole request, into all that the memo needs.

1. It drafts the request without ordering it (*Wallet and policy*, part 1). This draft has $`\mathsf{pk}_{\mathsf{chg}} = 0`$, the memo $(\mathsf{par}, 1)$, an output $(0, v', 0)$, and an output $`(\mathsf{fp}, v, H_{\mathsf{text}}(\mathsf{text}))`$ for each payee. Its key $\mathsf{ck}$ gives $`\mathsf{co}(\dots) = H_{\mathsf{co}}(\mathsf{ck}, \dots)`$.
2. Payee $a$ gets $r = \mathsf{co}(a + 1)$ and the note seed $`H_{\mathsf{seed}}(r, \mathsf{fp}, v, H_{\mathsf{text}}(\mathsf{text}), \mathsf{hr})`$, from which §14 derives $\mathsf{rcm}$.
3. The change and the fee note go to the inner index $j'$ of $\mathsf{co}(0)$. The change has the seed $\mathsf{key}(\mathsf{chg}, 6, j' + 2^{128} v')$.
4. The bundle has $c = \max(m, \lceil (i + m + 1)/C \rceil)$ groups. Spare positions are filled with *voids*, outputs with $\mathsf{pk} = v = 0$. Void $a$ has the seed $\mathsf{co}(a, 0, 0)$.
5. The host plans as in §14, on the same $z$, with an empty memo and the outputs listed as change, payees, voids.

Further change goes to *own payees*, which count among the $m$, come last and have text 0. Own payee $a$, counted among these alone, has $`y = H_{\mathsf{co}}(\mathsf{ck}_0, a, 0, 0, 0)`$. Here $`\mathsf{ck}_0`$ is the key of step 1 with blank addresses in their place: $j = \mathsf{pk} = 0$ and $`\mathsf{hr} = H_{\mathsf{hr}}(H_{\mathsf{ek}}(), 0)`$. The words $`H_{\mathsf{co}}(\mathsf{chg}, y, b)`$, for $b = 0, \dots, 3$, give its inner index, its two KEM seeds and its $\tau$.

An account's threshold $q$ may exceed the number $r_S$ of signature checks per group ($t$ and $r$ in §15). Then $c$ is at least $\lceil q/r_S \rceil$. Any spread of the signatures is fixed before the memo, and $z$ is first replaced by $`H_{\mathsf{view}}(z, q, r_S, b_0, \dots, b_{q+i+m})`$. This list of the bounds of §15 is long enough for any $c$ that the plan can reach.

**The memo** is $\mathsf{par}$, the change record and $c$ entries. The change record is $(\mathsf{rcm}, [w, j', v'])$, with the fee note's $\mathsf{rcm}$ and $w$, masked with $`\mathsf{pad}_4(\mathsf{chg}, A)`$. For a payee's note that is action $p$ of the bundle, the payer encapsulates with derived randomness, so that the device can repeat the work:

```math
(\mathsf{ct}, K) = \mathsf{Encaps}\big(\mathsf{ek}; H_{\mathsf{coin}'}(\mathsf{ovk}, \mathsf{fp}, \mathsf{cm}, p)\big), \qquad h = H_{\mathsf{ct}}(\mathsf{ct}), \qquad k = H_{\mathsf{pad}'}(K, H_{\mathsf{ek}}(\mathsf{ek}), h, 5).
```

| Words of the entry | Content | Masked with |
|-|-|-|
| 0 | $j + 2^{128} p$ | $`\mathsf{pad}_0(k)`$ |
| 1 | $r$ | $`\mathsf{pad}_6(k, \mathsf{cm})`$ |
| 2 | $k$, for the payer | $`\mathsf{pad}_1(\mathsf{ovk}, h)`$ |
| 3 | $\mathsf{pk}$ | $`\mathsf{pad}_7(k, \mathsf{cm})`$ |
| 4 | $\mathsf{hr}$, for the payer | $`\mathsf{pad}_2(\mathsf{ovk}, h, \mathsf{cm})`$ |
| 5 to $5 + t$ | The *box*: $[v, j, p]$ and the text | $`\mathsf{pad}_3(r, h)`$ |
| The last $l$ | $\mathsf{ct}$ | Nothing |

Filler $a$ is made from $`f(b) = H_{\mathsf{co}}(\mathsf{co}(a, b), A)`$. It is $f(3), \dots, f(8 + t)$, and then a ciphertext with randomness $f(2)$ to the key with seeds $f(0)$ and $f(1)$. Entries are sorted by rising $h$. The memo has $3 + (6 + t + l)c$ words, which may not exceed $2^{15}$. For one group that is 1,920 bytes, of which the ciphertext takes 1,568.

**The device's check** [dVirt]. A host that garbled an entry would send money where its owner could never find it, so the device recomputes each payee's entry. The request gives each payee's $r$, text and address string, whose first word is tested, and a bit that says whether the payee is own. Under the enrolled $(\mathsf{avk}, \mathsf{vr})$, the device tests that the memo starts with $\mathsf{par}$, that no action is virtual, and [92] that the change record opens to the range's fee note, if any.

Each output must be the change record's change, or a void with [101] $v = 0$ and [102] $\mathsf{pk} = 0$, or [89] the note that some payee's data give. For the first such payee:

- [87] The lengths are right, and $j$ is of this memo version and is inner exactly if the payee is own. [88] The KEM key passes the key test.
- [90] The recomputed entry is one of the memo's entries, as readers split them.
- [91] An own payee has $`\mathsf{pk} = \mathsf{pk}_j`$.

[71] A payee's line (§7) is $\mathsf{fp}$, $`H_{\mathsf{text}}(\mathsf{text})`$ and the bits (not own, own). The change and the fee note have $(0, 0, 0, 1)$. A void, or another payer's fee note, has $(0, 0, 1, 0)$. Rule [70] may clear the last bit.

**Pages.** The screen is a list of pages. Each has a one-letter title, which stays in view, and ends with the byte 12. They come in the order of the table, except that the outputs' pages follow the order of the outputs, with the fee note's last. A void has none.

| Title | Content |
|-|-|
| N, six times | The kind of request, the transparent digest and the words to compare; the words told; a transparent section's value in, value kept, expiry and surplus; its policy; its payouts; own mints, and own outputs that are not kept |
| M | The transparent section's memo |
| B | $\mathsf{avk}$, the label, the threshold and the number of members |
| A, then T | A payee's $\mathsf{fp}$ and $v$, then [104] the text whose hash is in its line |
| K, or O if [70] fails | The value of the change, of an own payee, or of the fee note at $w - \mathsf{feemax}$ |
| F | The word 0, $w$, $\mathsf{feemax}$, and the part of $w$ that this approval pays |
| V | The transparent digest, $\mathsf{vbal}$, the part of it that this approval answers for, and the surplus if a section was read |
| D | The word 0, the expiry and the least $`e_{\max}`$ |
| I | The word 0, the value of the inputs, the branch, $\mathsf{lo}$, $\mathsf{hi}$, $c$ and the count not shown |
| L | The word 0; the number, [103] below 8, of any single account whose transparent key is asked to sign (at the gate of §7, only the paying account); then $-1$ if the paying account's own transparent key signs |
| P | $\mathsf{fp}$, after B, when an address is shown |

Fields are little-endian, in lowercase hexadecimal. A number takes 32 bytes on the N pages and 8 on B, A, K and O. From F onward it takes a sign byte (1 if negative) and 16 bytes of magnitude.

A text loses its trailing zeros, and [105] the backslash and bytes outside 32 to 126 are escaped as `\hh`. Page M is escaped too, since a raw memo could draw false pages and leave a payee unpaid.

| Kind of request | Words to compare | Words told |
|-|-|-|
| 0, a bundle; 1, a transparent section | The inputs' names | The section's branch |
| 2, an address; 5, the viewing key | $\mathsf{avk}$ | None |
| 3, a mint address | $\mathsf{avk}$ | 1, $d \bmod 2^{96}$ and $\kappa$ (below) |
| 4, a transparent address | $\mathsf{avk}$ | $t'$, its height, and the index and $w$ of §15.1 |
| 6, a member's pair | The label and the transparent terms | The leaf and the transparent key |
| 7, a member's part | The label, $\mathsf{lz}$, the threshold and the leaves | None |
| 8, enroll a single account | Its number | None |
| 9, enroll a shared account | $\mathsf{avk}$, the threshold, the number of members and, if $\mathsf{lz} \ne 0$, the transparent terms and keys | None |

Kinds 6 and 7 have no page B. Kind 7 needs a threshold above 1, and the device's own pair in the list. Kinds 6, 7 and 9 need a label whose low byte is $\mathsf{alg}$. All numbers must fit their fields.

**The user's test.** The device cannot know what was meant, so the last check is the user's. The user names an account by its $\mathsf{avk}$, or a single account by its number, which page B shows as the label of a 1-of-1 account. Kinds 6 to 9 name none. For kinds 2 to 9, the kind and the words to compare must be those meant.

For kinds 0 and 1, page B must show the account meant. If the user holds an input's name, as a member of a shared account always must, that name must be listed. A transparent section must appear exactly if one is meant, with the same value in, payouts, memo and policy, and no greater surplus or expiry. A bundle has four more tests.

- The A and T pages match the payments one to one, in value, text and full fingerprint. The fingerprints come by a route that avoids the host. An O page passes only if the user means to fund the account shown.
- The part on page F less $w - \mathsf{feemax}$, the surplus, the count not shown and $c$ are at most as meant. By default $c \le \max(2, \lceil q/r_S \rceil)$.
- The part of $\mathsf{vbal}$, $\mathsf{lo}$ and page L are as meant, and the section stands in for the digest on page V. The value of the inputs is as meant if the user names it, which an act with no payee and no $\mathsf{vbal}$ must do.
- The user means one deadline, either a latest nonzero expiry or a latest $`e_{\max}`$, and page D meets it.

These tests leave one question open: whether, after a split that leaves two live chains, a host can choose which of them pays.

**Scan.** A wallet tries each whole entry, of each memo that starts with $\mathsf{par}$, under each KEM key $i$. It ignores a partial entry.

1. [109] The ciphertext re-encrypts, as in the comparison inside decapsulation. A reader with only the standard interface tests that $K$ is not $J$, the value that FIPS 203 returns on rejection.
2. From $K$ come $k$, $j$ and $p$. [99] The index $j$ is public and of this memo version, and [96] its KEM key is number $i$.
3. With the $\mathsf{cm}$ of action $p$ come $\mathsf{pk}$, $\tau$, $\mathsf{hr}$, $r$ and the box. [98] The box names $j$, and a pair with this $\mathsf{cm}$.
4. [95] The note rebuilt on that pair's $\psi$ has this $\mathsf{cm}$, and [107] $`\mathsf{pk} = \mathsf{pk}_j`$.

[97] The change record is tried against $`\mathsf{cm}_{\mathsf{chg}}`$, at the value $w - \mathsf{fee}$, and against every pair. Its index is not tested. Each note found then goes, once, to the acceptance test of §14.

A reader can share [one re-encryption among all its keys](../delivery/trial-decapsulation.md). Over all its distinct $\mathsf{ik}$, it picks the first KEM key whose $K$, before the comparison, gives a public $j$ of this memo version and $`p < n`$. It runs the whole trial under that key, without branching, and [107] for each $\mathsf{avk}$. This misses a note only if two keys pass the first test.

**View, Sent and Tell** read the same entries with other keys. Readers test nothing beyond what is listed.

- *View* has only $\mathsf{ik}$, one per memo version, and runs all tests but [107]. So other holders of $\mathsf{ik}$ can fake receipts, unless the viewer also has a list of the account's $\mathsf{pk}$.
- *Sent* uses $\mathsf{ovk}$ to recover $k$, $p$, $\mathsf{hr}$, $\mathsf{pk}$ and $r$, and then tests [98], for $\mathsf{cm}$ only, and [95]. [94] A payment to an inner $j$ with $`\mathsf{pk}_j`$ is a receipt, and is credited in any body. Holders of $\mathsf{ovk}$ can plant the others, so a wallet lists one as sent only if $v > 0$ and the body spends one of its own notes or transparent coins.
- *Tell* discloses one payment by $(r, \mathsf{pk}, \mathsf{hr})$. These open the box, for test [95], and they also hand over the address. To show delivery, the payer gives the KEM's randomness and the address string. [108] The ciphertext, word 0 and $\mathsf{pk}$ must recompute, and then [98] and [95] apply.

The rule for listing sent payments has a gap. Suppose that a fork, real or shown by a payer and a server together, drops the entries of all of a payment's inputs. A host without the plan then sees no payment, and pays twice. So a wallet must also list† every body whose change record opens to $`\mathsf{cm}_{\mathsf{chg}}`$, whether or not it can read the inputs. Holders of $\mathsf{vr}$ can plant such bodies from their own funds, so these are marked unapproved and their addresses are never reused.

**Mints** always use $\mathsf{par} = \langle 1, 8, 2, 49 \rangle$, so their keys differ from those of payments and survive a change of memo version. A mint address is $(d, \kappa)$, where

```math
d = \big(H_{\mathsf{co}}(\mathsf{key}(\mathsf{chg}, 10, 0), z, \mathsf{tip}) \bmod 2^{96}\big) + 2^{96}.
```

[100] A mint $(d, \mathsf{id}, \kappa, v)$ is the account's own exactly if $\kappa$ recomputes from the inner index of $\mathsf{key}(\mathsf{chg}, 7, d)$ and $\mathsf{rcm} = \mathsf{key}(\mathsf{chg}, 8, d)$.

**Duties.** Anyone can send a wallet a crafted entry and watch, so [its reactions must reveal nothing](../../goals.md#r43).

- It takes every block whole, and tests it against the header. It reads nothing by note, and a hit causes no fetch, reply, log or delay.
- Each trial takes constant work and time, with the matrices expanded once. The outcome of [109] is a bit mask, never a branch or a log. A reader that tests $K \ne J$ first checks its own $J$ against the decapsulation of junk.
- The time to sample ML-KEM's matrix depends on the public key ([Arriaga, Barbosa and Jarecki](https://eprint.iacr.org/2025/1399)), and the memo hides which key is used. So the sampler does fixed work: 4 blocks of SHAKE128 and a masked compaction, with the standard loop only if fewer than 256 coefficients are kept.
- It builds a payment within the release delay, and issues addresses only after adopting a tip. Fees and relay see only $c$.
- It lists each payment once, and shows no text for an inner index. It never lists, reads for or spends a note of value 0.

A payer's privacy against a malicious payee assumes that ciphertexts do not repeat under any key that hosts accept, which Appendix G argues for ML-KEM-1024 with an ideal PRF for its noise. If two did, the mask of word 2 would repeat, and a payee who knows both words $k$ would see that one payer made both entries. Masking that word with $`\mathsf{pad}_1(\mathsf{ovk}, h, A)`$ instead would cost no bytes and keep the masks of different bundles apart, since an honest payer's $A$ is fresh, but it is a change of format (Appendix H, *Parameters fixed at genesis*). The Lean program and Theorem MS (Appendix G) cover the table's form only.

### The cycle, and either order

The core leaves the proof system's $\mathsf{Check}$ open. The cycle fills it with proofs of one shape, so that the result of one step can be the input of another, to any depth. Only $\mathsf{Check}$ and the signature checks of $S$ differ from the core. Appendix G has the circuits and assumptions, of which the chief is an efficient extractor for any depth and for the inner proofs. It gets the provers' views and the signatures given, but no signing key or new reply.

**Check**†. A proof attests to one word, its *root*, which the validator recomputes from the bodies. For each group put

```math
D_j = H_V(X(0)), \qquad f_j = H_S(A_j, \mathsf{txid}, \langle j \rangle, A_{j-1}).
```

A bundle's word joins $D_0, f_0, D_1, f_1, \dots$ in pairs by $`H_{1031}`$, level by level, and a lone last word moves up unchanged. For a stamp of one bundle, let $y$ be that word. For more, up to 4,095, start from $y = 0$ and take $`y \leftarrow H_{1034}(y, \text{word})`$ for each bundle. The root is $`H_{\mathsf{item}}(y, \mathsf{anchor})`$. The anchor and all the $D_j$ and $f_j$ of a stamp must be nonzero, and the $D_j$ and $f_j$ distinct. The stamp has one anchor, however it was lifted or merged, and the validator takes it from those that it holds before the block ($\ell \le h$, §12).

- *Proofs.* One shape of [80,864 bytes](../../code/recursion/self-verifying-proof-format/levels.out) pays, lifts, merges and cuts, and a block wraps it to 59,840. The part of verifying that reads the circuits' matrices is put off as a claim, which is folded from step to step and carried beside the proof. The proof's public word is a keyed BLAKE3 hash of its circuit and rank ([the format](../recursion/self-verifying-proof-format.md) defines both), the circuit key, the root and that claim. $\mathsf{Check}$ verifies the proof and decides the claim.
- *Evidence.* In a block, a stamp's evidence field (§17) holds only 32 bytes, the BLAKE3 hash of the byte 1 followed by the block proof. That string travels beside the block, and the validator tests its hash, its first byte and its length (`sealOk`). A string with another hash is not this block's proof, and as in §12 it does not make the header invalid. The limit on evidence (§12) counts only the 32-byte fields. What bounds the strings is their fixed length and the cap of 32 stamps per block, which together give 1.9 MB, less than that limit. A branch with longer block proofs needs a lower cap (Appendix H).
- *The simulation trapdoor.* A hiding step also accepts any root, given a 32-byte preimage of a 64-byte constant hashed from $\mathsf{chainid}$. No such preimage is likely to exist.
- *Inner proofs.* Steps verify two proofs that are never relayed: the history proof, of 16,384 rows, and a sync service's proof, of 4,096. Only the channel wallet uses the service, or a cached history proof.
- *Signatures.* $S$ is that of §10, with the hash signer of §20 and $r = 16$ from the branch row. It asks for $t \ge 1$ distinct seats in any order, with no spread, and leaves $\gamma$ to the device's test. For up to 16 groups, one step follows the last approval if the others came earlier.
- *Merging.* The prover does not test that txids rise or that $\mathsf{Check}$ passes, so mempools and mergers test both before they take a stamp. Only the circuit digest ties a stamp's steps to the block's branch row. Nodes keep mergeable proofs to the reorg depth, since block proofs do not merge.
- *Wrapping.* A block proof is not masked, and can identify the mergeable proof inside it. So a block prover first takes a fresh step in its own process, with the circuit that the list of bundles fixes. It wraps the result once, and releases only the block proof. Consensus cannot test this.
- *Circuit digests.* Each chain needs its own. A switch to or from the bounded-depth variant passes the model's release test, with no proof of liveness.

**The token key**†. The second word of a member's leaf is $`\mathsf{tk} = H_{201}(\mathsf{ask})`$, on the cycle and in the bounded-depth variant. $S$ hashes it and does not test it. It is there for the option below, since $\mathsf{avk}$ fixes the leaves from enrollment onward.

Members derive it, each from its own seed. With $\mathsf{se} = T_{307}(\mathsf{seed})$, the key $\mathsf{ask}$ is the 64-byte output of KMAC256 with key $\mathsf{se}$, customization string `pq eo` and input $0 \Vert \mathsf{chainid} \Vert \mathsf{kind} \Vert \mathsf{alg} \Vert \mathsf{label}$. Numbers are encoded as 8 bytes, little-endian, and $\mathsf{kind}$ separates single accounts (0) from shared ones (1). [Test vectors](../../code/systems/recursive-design-specification/vectors/) cover both this key and the cc words below.

**Either order**† is an option that lets proving go ahead without the signature. With curves, a proof ties a rerandomized key to the account, and the signature under that key travels separately. Here the rerandomized key is a blinded hash, $`u = H_{202}(a, \mathsf{tk})`$ for a blinding word $a$. The signature is a *key proof*, of [11,536 bytes](../../code/recursion/proof-cycle-twins-signers/key_proof_size.out), that the signer knows $a$ and $\mathsf{ask}$. A host can compute $u$ by itself, so it can tie $u$ to the account before the device replies, although not before the txid is fixed. Appendix H has the costs and risks, and [the option's own page](../signing/signer-proof-payments.md) has the analysis.

The option binds the whole chain. It is a branch row with $`r = t_{\max} = 16`$ and its own circuit digest, in which a constant $\mathsf{cid}$ names the format of key proofs. The body, the txid, $V$ and §7 stay, and $S$ is replaced.

- *The device.* The request adds $\mathsf{cid}$ and two words $a'$ and $\nu$. The device runs §7, and takes $`a = H_{1073}(a', A_0, \langle 0 \rangle, \langle 1 \rangle)`$. It replies with its blinded key and a key proof on the message $f = f_0$, but never under $\mathsf{avk}'$. Its randomness comes from KMAC256 as for $\mathsf{ask}$, with 1 in place of the leading 0, and with seven words appended, in this order: $\mathsf{cid}$, a digest of its own code, a fresh nonzero word, $u$, $a$, $\nu$ and $f$.
- *The validator.* The evidence holds one $u$ per bundle, in order, after the proof. In a block they end the string whose hash fills the evidence field, so that string, and the bound under *Evidence*, grow by 32 bytes per bundle. In a block of the smallest bodies, 156 bytes each (§17), the strings then pass the $2^{21}$ bytes that *Sizes* allows for evidence by about 0.25 MB, so that bound must grow too. The validator takes $c$, $f$ and all $D_j$ and $A_j$ from one parsed body. All the $D_j$, $A_j$ and $f$ of a stamp must be distinct. With $`v = H_{1071}(u, f, \langle c \rangle, \mathsf{cid})`$, it puts $`H_{1050}(A_j, v)`$ in place of $f_j$ in the bundle's word.
- *The link.* One step shows that $A_j$ opens to $\mathsf{avk}$, with $\gamma$ on the range $(0, c)$, and that $\max(t, 1)$ distinct seats of the account have key proofs on $f$. It verifies them all, except that one seat may be *linked*: the step shows only that $u$ is its blinded key.
- *The remaining key proof.* In the mempool, the proof under $u$ may *ride* beside a lone bundle, and is verified outside the circuit. Otherwise, and in blocks, $y$ is always the chain, even for one bundle. It runs over each bundle's word and then $`H_{1051}(f, u)`$, for which a step has verified that proof.

Only a single account's device is linked, and whoever sees a reply can tell whether it rode. A faulty or malicious device can leak its key or seed through a riding proof, so wary users verify all key proofs inside the step, after the last approval. Shared accounts and keys held by hosts do the same. They all send a throwaway $u$, whose proof derives its randomness from the verified proofs and the host's own code. Some duties come with the option.

- A plan fixes one $u$, with $a'$ from $\mathsf{hk}$ and a random word that it keeps. The host saves $u$ and its proof before release, and reuses them. It never stores a link without its version. After a restart it links again, which needs no reply.
- Seeds have 256 bits, keys held by hosts also draw fresh bytes, and grinding takes the least nonce. Firmware need not sign bit for bit. Plans of all kinds share the device's size cap.
- Wallets release only riding versions, and no bare step over key proofs passes between hosts. Nodes keep a version and its key proof to the reorg depth. Relays must announce by $(\mathsf{txid}, e, \mathsf{fee})$ and keep the first $u$.

Under this option spend authority rests on the soundness of key proofs, even against hosts, holders of the viewing key and any one member. A seat whose $\mathsf{tk}$ its member did not derive counts as corrupt, and given sound key proofs the member cannot sign there. Across an upgrade to or from the option, supply integrity and spend authority are proved only given witnesses (Theorems 8 and 9 of [the recursive pruned ledger](recursive-pruned-ledger.md)).

**The cc words** are another option, off in every branch row. It adds one word per group under the txid, for the twice-shifted lattice key in Appendix B of [the page on either order under recursion](../keys/either-order-under-recursion.md). The memo field of §17 then holds, under its one count, the memo and then $`\mathsf{cc}_0, \dots, \mathsf{cc}_{c-1}`$. These are in addition to the memo's length and cap above. [79] The field has at least $c$ words, and $\mathsf{Check}$ also gets each pair $`(H_{205}(A_j, 0, \langle j \rangle, A_{j-1}), \mathsf{cc}_j)`$. If the cc words fill a whole entry, readers try it, and honest ones fail the trial.

### The channel wallet

A wallet that keeps files need not try every memo. Alice sends Bob one KEM ciphertext at their *first contact*, which gives them a channel key. Her later payments are numbered 1, 2, 3, and each carries a *tag* derived from that key and its number. Bob can compute the next tags, and asks a server for them by private reads.

Most of the rules keep the two counters in step. Bob looks only $g = 2$ numbers past the highest that he has seen. Having seen payment 1, he could miss payment 4 if it were mined before payments 2 and 3. Alice therefore proves payment 4 against an anchor that already contains payments 1 and 2.

Notation, hash tags, keys and mints are as in *Memo*, with $\mathsf{par} = \langle 8, g, 2, 49 \rangle$ for this look-ahead $g$. Something is *final* once it lies $\mathsf{fin}$ blocks deep, the reorg depth. Two plans *meet* if they share an input, so that only one can be mined. By default a payment is *undated*: its expiry is 0 and its $`e_{\max}`$ is far off.

**Addresses.** Address number $`a < 2^{20}`$ has $`\mathsf{pk}_j`$ for $j = a + 8 \cdot 2^{120}$, and an ML-KEM-1024 key of its own, from the seeds $\mathsf{key}(\mathsf{ik}, 3, a)$ and $\mathsf{key}(\mathsf{ik}, 4, a)$. Its string is $(\mathsf{pk}, \mathsf{ek})$, and its short name, or *handle*, is $`\mathsf{fp} = H_{\mathsf{fp}}(\mathsf{par}, \mathsf{pk}, H_{\mathsf{hr}}(\mathsf{ek}))`$. A wallet looks a *gap* of 64 addresses past its counter $\mathsf{na}$. Unless the user overrides it, it issues an address only when synced, and within the gap above the counter in a final post (below).

**Channels.** The payer picks a salt $`z < 2^{20}`$, and derives the channel key $K$ and the tags:

```math
(\mathsf{ct}, K') = \mathsf{Encaps}\big(\mathsf{ek}; H_{\mathsf{coin}'}(\mathsf{ovk}, \mathsf{fp}, z)\big), \qquad K = H_{\mathsf{pad}'}(K', H_{\mathsf{ek}}(\mathsf{ek}), H_{\mathsf{ct}}(\mathsf{ct}), 5),
```

```math
\mathsf{tag}_0 = H_{\mathsf{ek}}(\mathsf{ek}) \text{ for the first contact}, \qquad \mathsf{tag}_i = \mathsf{key}(K, 13, i).
```

The ciphertext, $K$ and the numbered tags depend only on $\mathsf{ovk}$, the address and $z$, so a salt that is used again repeats them. If salts are drawn at random, two of $k$ channels from one account to one address share a salt with probability at most $k^2/2^{21}$.

A payment's entry is its tag, and then $(v, \psi, \mathsf{text})$ masked with $`\mathsf{pad}_3(K, \mathsf{tag}, A)`$, where $v > 0$. The note seed is $`H_{\mathsf{seed}}(r, \mathsf{fp}, v, H_{\mathsf{text}}(\mathsf{text}))`$, with $`r = H_{\mathsf{pad}'}(K, \mathsf{tag}, 6)`$. The change record is an entry too. Its tag is $\mathsf{key}(\mathsf{chg}, 14, A)$, and it holds $([w, j', v'], \psi, \mathsf{rcm}, 0)$, masked in the same way under $\mathsf{chg}$.

**Posts.** A *post* is a backup on chain. It holds the current $\mathsf{na}$ and, as of the last final block, the notes and each incoming channel's $(a, n, K)$, where $n$ is the highest number seen. It holds no texts, and nothing about outgoing channels. The state is masked with $`\mathsf{pad}_4`$ and has a MAC (role 15), both under $\mathsf{key}(\mathsf{vr}, 12, 0)$ and bound to $A$. A post's length is a power of two, up to $2^{14}$ words.

A post is an act of its own on one note, or on a transparent input if the user agrees, and it meets every kept plan of a post. The wallet asks for one at random, or when half of the gap is used.

**The memo** is $\mathsf{par}$, a word of counts, $e$ entries, $f$ ciphertexts and any post. Readers ignore what follows. The $f$ first contacts lead the entries. Fillers bring $e$ up to the number of actions, less one if $\mathsf{id} = 0$, and a memo with more entries than actions is read as having none.

**The device** tests the memo's shape, that the tags are distinct, and that the change record opens to the fee note and the change. It recomputes the entry and ciphertext of every other output. Its checks have numbers from [113] to [122]. Having no state, it cannot test that a number or salt is the right one, that the channel was ever opened, or that a post is true.

**Sending.**

- Each proof of payment $i$ has an anchor that covers the first contact and all numbers up to $i - g$. For a delegated proof these must be final.
- A number is busy until its payment is final, or until every plan on it has an input whose spend is final. A plan that meets every kept plan on a number may take it.
- A bundle has at most one entry per channel. If a first contact is voided, the next keeps its salt. If all $g$ numbers are busy, the user voids a plan or takes a new salt.
- Undated acts spend only final notes, and dated ones spend notes at the usual depth. Inputs are picked as in the scanning wallet, led by the oldest (by birth, then identifier), but no notes are added to fill a group. Transparent sections keep their expiry.
- A restore drops the outgoing channels, and shows no past spends. A shielded act waits if its total is that of one lost within 144 blocks. Other repeated acts are paid again.

**Tables.** For each epoch, servers build a table of first contacts and one of history reads. An index of tags leads to the entries, each with its $A$, fee and height. An index of words leads to runs of leaves, each with its position and $A$. A registry maps handles to addresses.

Anyone can copy a tag. An entry whose tag came earlier is a *repeat*, and the tables hold at most one repeat per tag and bundle. Every wallet downloads, in the clear, 8 bytes of each first contact's tag, and of each repeat its tag, $A$ and the top 8 bytes of words 1 and 4. Those bytes mask zeros, in word 1 of a payment and word 4 of a change record, so a wallet fetches the repeats whose mask it recognizes. It fetches a repeat of one of its $`\mathsf{tag}_0`$ if that has a ciphertext, and above 16 of them it takes the whole file in the clear.

Headers, roots, mints, the pairs $(\mathsf{id}, A)$, transparent data, the tables' routing data and posts are also in the clear, in lists that only grow. Two servers must give the same digests for all tables and lists, since the digests are not on chain. Roots, mints and transparent data are also tested against the headers.

**Sync** works through the epochs one after another, on a grid of blocks. Every round, the wallet requests: first contacts matching its addresses; for each channel, the tags not yet seen among the $2g$ numbers starting at $\max(n - g + 1, 0)$; the tags of its own bundles, kept plans first; the $\mathsf{cm}$ of new notes; and the $`\mathsf{nf}_e`$ of its live notes. When $n \ge g - 1$, this range is $(n - g, n + g]$; on a new channel it ends at $2g - 1$. There are at least two rounds, and the wallet continues until a round turns up nothing new. The first round is padded; after it, padding applies only to the index of tags. Reads are grouped 32 passes per request, a pass being one batch on one table.

- A tag is *seen* once its entry opens to a leaf. Repeats are tried under all channel keys.
- A note is credited only with a path to a header's root. It must lie in its entry's block, above the channel's first contact and the last sync.
- A fork must be longer than the chain held. It rolls back the channels, their counters and the tags seen.
- A session is abandoned on a failed read or a missing history read, or if a note or a kept transparent input was spent with no change record of the wallet's. The user is told, though of failed reads only at the fourth. The remedy is other servers, and then a full scan.

**Recovery** starts from the newest post that opens, whose $\mathsf{na}$ is believed up to $64\ell$ on a chain of $\ell$ blocks. If the tip is old, the wallet reads on but issues no address. The post's notes count only once their nullifiers have been looked up in every epoch from the oldest birth.

A *full scan* reads all table entries and mints, and rebuilds the channels. It tries addresses up to the largest of 96, $\mathsf{na} + 64$, and the posted $\mathsf{na} + 64$, where the last is capped at 4,096.

**The sync service** is used only if the user opts in. For each epoch tree the wallet sends one list of 8 nullifiers too old ever to be shown, and none for mints. It tests every answer on arrival. It holds no reads of its own for the epochs served, so its versions rest on $\mathsf{Check}$. It falls back on reads if a tree is unserved after 12 blocks, if the service refuses or lies, or while it keeps a delegated plan, and it sends nothing until it has them.

### Names in Lean and tags

This part is a key to the Lean program, and a register of the numbers that keep the uses of the hash apart. Where the text and the Lean definitions differ, Lean counts.

**Checks.** A check with the number $k$ is `slot k` in Lean, except that [72] and [80] to [86] label tests that Lean makes without a switch. Numbers that do not appear on this page belong to circuits, options and other models. The transparent pool uses 8 and 9 as refusal codes, the first for its counter and state digest and the second for its caps.

| Here | In Lean |
|-|-|
| $`\mathsf{sk}, \mathsf{avk}, \mathsf{avk}', \beta, \mathsf{ak}, \kappa, \kappa_{\mathsf{chg}}`$ | `sd, au, tau, bl, o, k, kF` |
| $`\alpha, \alpha_{\mathsf{fee}}, \theta, \gamma, \zeta, \sigma, \tau, g`$ | `a, feeDesc, th, al, z, s, tr, gr` |
| $\mathsf{new}, \mathsf{byU}, \mathsf{byCm}, \mathsf{spend}, \mathsf{virt}$ | `nw, cu, r, sp, vt` |
| A position's $\mathsf{nk}, \theta, \psi, \mathsf{rcm}$ | `x, z, f, t` |
| $`e, e', e_{\max}, \mathsf{feemax}, \mathsf{cm}_{\mathsf{chg}}, j`$, txid, id, expiry, transparent digest | `x, e, x1, cap, cmF, k, m, coin, till, lane` |
| $`\mathsf{hist}, \mathsf{span}, \mathsf{ep}, \mathsf{chainid}, n_{\max}`$, anchor, opening, stamp | `hr, sp, Par.x, Par.chid, maxN, anc, Link, Pack` |
| $F_f, D, K, \mathsf{use}, \lambda$ | `Win, d, R, be, depQuad` |
| $\mathsf{seed}'$, parts, members, enrollment tag, fee note, other payers' outputs, back end | `sd, cs, n, Card.tag, fee, conds, prof` |

| Rules | Main Lean definitions |
|-|-|
| §0, §16, §18 | `Alg, opsB, root, tree, start, Br.start, follows` |
| §1 to §6 | `pakV, cmOf, mkOf, nfOf, rkOf, cellOf, mintPsi` |
| §7 and *Memo* | `SReq.cks, SReq.display, sign, enrolK, showK, pressK, drawK, consents, device, yes, give` |
| §8, §17 | `Hd.m, wtxid, header, bodyC, blkC` |
| §9, §12 | `ancOf, genesis, apply, St.cks, checkBytes, checkNode` |
| §10, §11 | `V, S, Lift, R, itemV, itemS, agg` |
| §13 | `hQuad, nodeQuad, outerQuad, innerQuad` |
| §14, *Wallet and policy* | `draft, build, accept, mayProve, replan, retry, offer, tmpl, cutOf` |
| Branch tables | `Branch.ok, live, checkRow` |
| §15, §15.1 | `Hist, Auth, Virt, quorum, Plan.spread, LaneB, laneNet` |
| §20; the cc words | `Pack.table, checkTop, closedTop`; `Hd.cc, checkNodeB` |

**Domain tags** (§18) count up from the first number of each row. Lean's name follows in parentheses where it differs.

| From | Tags |
|-|-|
| 1 | `ak (ow), nk, pk, own (k), cm, mk, nf, ck, pad` |
| 10 | `spend (as), output (ao), fee (f), rk, acts (B), link (L), cell (A), anchor (an), node (nd), span (sp)` |
| 20 | `msg, txid (m), chunk (mm), lane (u), VS (D), V (DV), S (DS), item (it), gap, hist (hn)` |
| 30 | `range (al), key, coin (co), view (dig), rho (r), port, rcm, cells (ta), memo (tm), mint (mt)` |
| 40 | `gift (gw), bind (gz), share (shr)` |
| 54 | `witness (lw), ln, lb, stamp (sd), head (wh), pairs (wc)` |
| 60 | `proving (wt), block (wb), state (st), wtxid (wtx), leaf, quad, record, ka, fin` |
| 192 | `policy (au), member (kn), keyleaf (kl), kw` |
| 208 | `acct (acc), vr, hv, spread (sq), inputs (inp)` |
| 240 | `key' (sk), ek (se), hr (sr), fp (sf), seed (ss), coin' (sm), ct (sc), pad' (sx), text (stx), co (sco)` |
| 250 | `shift (sh)` |

The tags `gap`, `hist`, `port`, `state`, `ln`, `lb`, `kw` and `shift` serve only games or tests. Tags 40 to 42, checks [45] to [55], [dFor] and [dDup], and other payers' notes serve joint bundles, which are off in every branch row (Appendix H). The transparent pool numbers the tags of $T$ from 216, apart from $H$, and those from 300 derive keys.

The second argument of $`H_{\mathsf{key}}`$ is its *role*. Roles 4 and 5 are used under $\mathsf{sk}$, and 1, 2, 3, 7 and 8 under $\mathsf{vr}$; under $\mathsf{vr}$, role 6† is kept for the host's randomness.

BLAKE3's block counter separates uses too. $H$, the memo and the hash signer stay below $2^{42}$. The counters from $2^{54}$ to $2^{58}$ are reserved for proofs that tag their calls by counter, such as the history and service proofs. Bits 54 to 57 name the use, and 4 is the commit-first block proof of Appendix H. Key proofs have the prefix $\mathtt{0xe0b10} \cdot 2^{44}$, and their signers $2^{42} + i$, $6 \cdot 2^{56} + i$ and $7 \cdot 2^{56} + i$. The cycle's own calls have counters below 32, and are set apart by [their keys](../recursion/self-verifying-proof-format.md) instead.

**Memo versions** are numbers below 128.

| Number | Format |
|-|-|
| 1; 2; 4; 5 | Mints; the default; long text; 256 keys |
| 3; 10 | [One key for all addresses](../delivery/one-key-kem-wallets.md), on [our diversified KEM](../delivery/diversified-kem.md), in no branch row; [its variant on eight samples](../delivery/one-key-kem-wallets.md#a-variant-on-eight-samples). Both take $\mathsf{key}(A, 9, 0)$ as the KEM's label. |
| 6; 7 | [The fee note as a channel](../wallets/fee-note-channel.md), with tags 251 to 255; its optional format with an own tag |
| 8 | The channel wallet, never listed in a branch row. It has roles 12 to 15, and tags 48 to 53 are reserved for it. |
| 9 | Lookup tags (Appendix H) |
| 11; 12 | [Short payments found from seed and chain](../wallets/seed-chain-payment-recovery.md); [a stateful wallet with shorter memos](../wallets/stateful-light-wallet.md) |

**Settings.** The program has three more options: a two-word window, change folded into the fee note, and one protocol on virtual actions. Validators also test that $`0 < \mathsf{lgE} \le \mathsf{dH} \le \min(62, \mathsf{lgE} + 24)`$, $\mathsf{lgE} + \mathsf{dI} \le 38$, $`L < E`$, $`\mathsf{branch} < 2^{32}`$, $`n_{\max} < 2^{16}`$, $`r < 56`$ and $D > 0$.

**Seeds.** Four tags of $T$ read the device's seed. Tag 303 gives $\mathsf{seed}'$ (`acctSeed`) and 300 the transparent keys' secrets (`sec`). Tag 307† gives $\mathsf{se}$, and 308† is reserved for [ML-DSA inside the proof](../signing/stock-mldsa-proof.md). Each tag fixes the length of its input, so no input extends another. We assume that on these inputs $T$ is a PRF under a secret seed, as Lemma 7′ of [the page on the signer](../signing/recursive-hash-signer.md) needs, and that KMAC256 is a PRF under $\mathsf{se}$.

**What the slots owe** (§15).

- *History.* If two accepted actions show pairs of one $\mathsf{mk}$, the later one's history check is false for any $b \le \lfloor (\ell - 1)/E \rfloor$, where $\ell$ is the earlier one's anchor. The slot refuses an action only past $\mathsf{exp}(e)$, or for a word already shown. Every absent word has a read, and all ages within capacity have one shape.
- *Virtual actions.* From $`\mathsf{ak}_i`$, $e'$ and a witness of its own, the slot gives $\alpha$, a pair, a bit with a leaf, a bit with $(\mathsf{mk}, b)$, and checks. The checks follow [vzero], and apply under $\mathsf{on}$ and $\mathsf{virt}$. Under $\mathsf{virt}$ the values replace the position's own, except in [clr]. The first bit then counts as $\mathsf{spend}$ does in [path], and the second in the history check and in showing the nullifiers of $\mathsf{mk}$. The slot has its own tags, and never supplies a ground.
- *The transparent pool.* A reorg renames the coinbase's mints, so wallets should spend them only below the reorg depth†.

**The device of the games** in Appendix B is simpler than that of §7. For $t \le r$ it is meant to agree with that device wherever that one signs, which we have not proved. It shows the txid, the net value and the least $`e_{\max} + 1`$, signs any range, and derives a leaf's second word from $\mathsf{sk}$ under $`H_{\mathsf{kw}}`$. It omits [44], [72] and [78] to [86], and its other checks differ as follows.

- [dNet] The net value is at most $\mathsf{vbal}$ if there is a fee note or $\mathsf{id} \ne 0$, and at most 0 if there is no fee note ($w = 0$). [5] No output is another payer's.
- [75] applies only to shared accounts, [77] only if $\mathsf{win} \ne 0$, and [73] not to the account's own transparent key. [65] asks for $`0 < t \le r`$ and at least 2 members.

For signing in either order, the games have $S$ check $\gamma$ as in §7. The $S$ item of group $\mathsf{lo}$ is signed in the clear, under a one-time key $`H_{\mathsf{shift}}(\mathsf{avk}, \text{a random word}, \text{item})`$, and block provers absorb that signature. [40] Later groups open $`A_{j-1}`$ to the same $\mathsf{avk}$ and range.

## Appendix B. Games

To see which of [our goals](../../goals.md) the design keeps, we turn them into games that an attacker wins by making a goal fail. There are thirty for a ledger and nine for a wallet. The definitions are our own, and are shaped around what we can prove, the wallet games above all. So what a game excuses matters as much as what it forbids.

### Glossary

The games apply to any design, so they have some words of their own.

- The *coalition* is the attacker with all the parties that it controls. A plan is *opened* once the coalition has seen its openings, in a job, a part, a device request or a reveal.
- A *pack* is some transactions with their stamp, and an *offer* is a pack from the coalition. A *fact* is a statement to be proved.
- A *job* is what a delegated prover gets, and an *ask* is a sync request. To *credit* a note is to accept it into a wallet. A *part* is a co-payer's share of a plan, and a *join* closes a plan over its parts.
- Each note has a *class* word, and notes of one key and class share their nullifiers.
- A transaction has a public value $\mathsf{pub}$ (the core's $\mathsf{vbal}$), a fee *cap* ($\mathsf{feemax}$) and a change word $\mathsf{chg}$ ($`\mathsf{cm}_{\mathsf{chg}}`$). Its effects outside the shielded pool, $\mathsf{ext}$, are a transparent coin and an expiry.
- On *free terms*, hashes are symbols, which never collide and cannot be inverted. A *box* is an ideal functionality.
- A design declares its $\mathsf{lag}$, which for the core is one more than that of §9, the number $\mathsf{kept}$ of epochs in a validator's state, and the blocks $\mathsf{wait}$ before a credit. It declares two constants $a$ and $b$ for its size bounds, and the number $\mathsf{early}$ of blocks by which a version's life is cut short. It may also declare some reasons for refusing a step to be *lax* (Appendix C). The reorg depth is $\mathsf{fin}$.
- In the wallet games an *item* is a note or a transparent coin, a *roster* lists the members' keys and parts, *advice* is untrusted files, and a host's *life* runs from boot to sleep.

The Lean text calls a note's commitment its *seal*, its nullifiers its *tags*, and a version's $e$ its *tag epoch*.

### Ledger games

These games treat a ledger whose wallets [keep only a cache](../../goals.md#r39). They also ask that [consensus make notes unique](../../goals.md#r42), that [a wallet's reactions reveal nothing](../../goals.md#r43), and that replays be harmless, which is how we read [needing memory for one session only](../../goals.md#r47). We give them in words, and the Lean definitions are normative. The full target is `Criterion`, which asks for the 26 hard games of section 3 and privacy as in section 4. Theorems 7 and 8 say how much of it the core meets.

#### 1. Syntax

A *design* is one program, written for every type of word that has tagged hashes $H_t$, integers and a total order. So the same code runs on bytes and on free terms. It must compile, with no axiom of choice and no unsafe code. It provides the following.

- *Keys and notes.* A seed and an index give $\mathsf{sk}$, a host key, $\mathsf{pak}$ and $\mathsf{pk}$. The verification key is $\mathsf{vk} = H_0(\mathsf{sk})$, which stands for the core's $\mathsf{avk}$. A note has an owner, a value and a commitment.
- *A validator.* $\mathsf{Apply}$ takes a state and a block. It rejects, or returns the next state with the facts and the clear signatures that it demands. A transaction's public head is its txid, $\mathsf{pub}$, fee, memo and $\mathsf{ext}$.
- *Statements.* The relation $R(f, w)$ is false, or lists the signatures on which the witness $w$ makes the fact $f$ true. $\mathsf{Post}$ makes a proof from proofs held. $\mathsf{Moves}$ reads from a transaction's witnesses the notes spent, the commitments made and the change. For [signing in either order](../../goals.md#r6), a fact may be declared *bare*, meaning that it is just one signature.
- *A device.* $\mathsf{Sign}$ is a function from seed and request to display and signatures.
- *A host.* $\mathsf{Accept}$, $\mathsf{Part}$, $\mathsf{Join}$, $\mathsf{Prove}$, $\mathsf{Job}$, $\mathsf{Ask}$ and $\mathsf{Absorb}$ run on the host key, the chain, fresh randomness and a disk. $\mathsf{Prove}$ makes first proofs, new proofs and changes of fee.
- *Strangers.* $\mathsf{Serve}$ answers asks, and $\mathsf{Store}$ makes rows of evidence from the chain. $\mathsf{Lift}$, $\mathsf{Merge}$ and $\mathsf{Cut}$ act on packs, and $\mathsf{MkBlock}$ makes a block.

Two laws govern a design. Each object's wire encoding, its *document*, is injective, for every type of word and every hash (`Wire`). This is not asked of $\mathsf{pak}$, which discloses part of a host key, or of asks, where two asks sharing a document need only be served identically. The other law concerns $\mathsf{Post}$. It computes its new fact only from the old facts, and whenever those are true, the new fact is true on their signatures (`PostLaw`).

#### 2. Machine

The attacker $\mathcal{A}$ schedules everybody, on a tree of blocks. Each move names the tip that it acts on, which models reorgs of any depth. Each move of a host loads any disk that the party ever wrote, or none, which models rollback, cloning and restoring. Versions may stay unsent or unmined. A refused step gives $\bot$, which is seen when it is sent.

The *honest* moves are to plan, share a part, join (with a shuffle of the actions), approve, prove at a chosen fee and anchor, hand out a job, send, aggregate, ask, serve, mine and credit. In a plan, $\mathcal{A}$ picks the inputs, payees, values, note seeds, $\mathsf{pub}$, cap, owner of the change, memo and $\mathsf{ext}$. It picks a note seed or a memo by name, and the machine supplies the words. A note seed is either fresh or one of the *named* seeds, which $\mathcal{A}$ may use again and may reveal.

The *malicious* moves are to forge a block, offer a pack, answer an ask, deliver a note, or drive a device from a malicious host, in which case the user approves what is displayed. $\mathcal{A}$ may also reveal to the coalition a $\mathsf{pk}$, $\mathsf{pak}$, host key, seed, note, note seed, plan or disk. The coalition writes only words that it can derive.

Everything outside the design is ideal.

- *Proofs.* A block that $\mathsf{Apply}$ takes is accepted exactly if each fact demanded has a witness, and its clear signatures and transparent effects pass the rules below. A witness comes from its prover, on valid signatures, or from $\mathsf{Post}$ on proofs held.
- *Signatures.* One on $(\mathsf{vk}, m)$ is valid exactly if it was approved and is held, or $\mathsf{vk}$ is no honest account's.
- *Reads.* An ask looks up rows of $\mathsf{Store}$, unseen, by equality or order. It gets at most as many as its own size.
- *Delivery.* An honest plan's notes reach honest payees when mined, in chain order, and again after a restore. They reach malicious payees once the version is seen. Malicious payers deliver anything, at the newest block.
- *The transparent pool.* Value enters the shielded pool only with a transparent coin, used once per chain. An honest coin needs its owner's approval, which travels with that transaction. The expiry is a public last height.

Three terms say what an honest user is entitled to. A note is *held* if it has positive value, was credited on this chain to an owner whose seed is unrevealed, and is unspent since. To *sweep* it is to accept it and cash it out in one honest block, from the seed, the chain and a disk.

A plan is *due* if nothing on its own side stands against it. Its owner and co-payers are honest, its expiry and approval have not run out, its txid, coin and note seeds are unused on the chain, and no randomness has been replayed. It stops being due if, above its tip, a stranger's transaction is mined and the plan is revealed, or one from the owner's malicious host is mined and the plan is opened.

#### 3. The games

All thirty games are played on free terms. The 26 in the tables are *hard*. The other four are *soft*, meaning that a design may declare that it loses them.

**Integrity (class I).** These nine are also played for every type of word and every hash, against a coalition that may write any word. Here numbers in a declared range have distinct words, parties have distinct seeds, and the random words of one move are distinct. A win must then yield, among the hash calls that a named program lists, a collision or a preimage of an integer whose size is below a declared bound of at most $2^{64}$. For the core the bound is 1, so the integer is 0. That the program does no search is checked by reading it. On free terms no list has a collision and no hash term is a number, so there the nine allow no win at all.

| Game | $\mathcal{A}$ wins if |
|-|-|
| `balance` | A transaction's inputs differ from the sum of its outputs, change, $\mathsf{pub}$ and fee. |
| `oneSpend` | A commitment is spent more often than it was made. |
| `supply` | The notes held are worth more than the shielded pool. |
| `phantom` | A credited note is not live, or is not the payee's. |
| `authority` | No set of approvals agrees with a mined transaction and covers each of its honest inputs and its honest coin. |
| `nm` | One txid has two effects, a plan is mined with other notes or another memo, or one commitment has two notes. |
| `faithful` | The display departs from the request. |
| `prune` | After $`h < 2^{64}`$ blocks, the state exceeds $a \log_2 h$ plus $b$ times the size of the kept epochs' bodies. Or notes, plans, packs or blocks are not linear in the request, or $\mathsf{MkBlock}$ needs discarded blocks. |
| `canon` | An honest party writes a set out of sorted order. |

In `authority`, an approval agrees if it has the transaction's txid, $\mathsf{pub}$, memo, $\mathsf{ext}$ and change, and allows for its fee and its actions not shown. Inputs, paid outputs and change count once across the set, and each party has at most one approval that pays a positive net value.

The other games, apart from `key`, take only requests within the design's declared caps, which count as at least the minimums under *Declared constants*.

**Safety.** These six run on chains of any length.

| Game | $\mathcal{A}$ wins if |
|-|-|
| `key` | An unrevealed party's $\mathsf{sk}$ is derivable, two accounts share a $\mathsf{pk}$, or two parties share a $\mathsf{vk}$. |
| `once` | An approved txid is mined twice on one chain. |
| `graft` | A stranger's transaction makes an honest plan's note. This is excused if the plan or seed was revealed, the plan's owner approved that transaction, or the coalition's coin funds the plan. |
| `refee` | A plan is mined at a fee that its host never set. This is excused if the plan was opened. |
| `twin` | Two credited notes share nullifiers. |
| `stateless` | Accepting, sweeping, or a plan, pack or ask on equal randomness depends on the disk. Or a disk holds a word that keys, notes and sessions do not give. |

**Liveness.** These eleven run on chains up to the declared life or $2^{24}$ blocks, whichever is longer. They assume an archive, ideal delivery and one honest block, whereas integrity does not even assume finality.

| Game | $\mathcal{A}$ wins if |
|-|-|
| `pay` | A balanced, minable request is refused, although it has an input, or a transparent coin and an output, and its inputs can be swept. |
| `burn` | A held note can no longer be swept after a stranger's block. |
| `spend` | The same happens after any other block, or the note cannot be swept when credited. |
| `receive` | An approved, mined output is refused. |
| `survive` | An empty block is refused. Or a due version or aggregate, valid when made and with its inputs unspent, is refused within its life after honest blocks. |
| `roadblock` | Such a version or aggregate is refused after malicious blocks. |
| `reprove` | For some disk and live anchor, an approved due plan whose inputs stand under the same credits cannot be proved and mined with the fee at the cap. |
| `bump` | The same happens for some fee below the cap. |
| `agg` | Two unrelated valid packs cannot be mined together. Or a stranger who keeps only the state and the recent blocks cannot lift, merge and cut them, even after one is mined, leaving the bodies unchanged and adding at most 16 new words. |
| `sync` | A note can be swept, but even after syncing not without discarded blocks. |
| `deleg` | A proof step that reads the chain cannot be made from the job, or the job reveals more than the plan and $\mathsf{pak}$. |

`pay` skips requests with neither input nor coin, which are worth zero, and those with no action at all. The core refuses both kinds. `agg` asks only about due plans of one payer, with lift, merge and cut inside one epoch. In `sync` the wallet gets one session in this epoch, or two split at any block, or none if the note is of this epoch. A session uses a list or private reads, and is served at most $a \log_2 N$ words per epoch on a chain of $N$ words.

**Soft games.** `order` asks that the job, and every step but bare signatures, can precede the approval. `delegAll` asks that all steps can be delegated. `refork` is `reprove` after the inputs were mined again on another chain. `syncList` is `sync` by a list that $\mathsf{Serve}$ answers.

**What counts as met.** Lean's `Meets` says that a game is never won, and `winAt` has the excuses in full. We count a game only under `Met`, which adds that the declared constants are in range (`Params`). `Met` also asks that some disk is written, for `stateless`, and that `syncList` is never won, for `sync`.

In the mode *any*, $\mathcal{A}$ may replay a plan's randomness and reuse a note seed. After one replay, in any plan, nothing is due. So six games stop there: `survive` (but for the empty block), `roadblock`, `reprove`, `bump`, `refork` and `agg`. The mode *fresh* plays the games only on runs with fresh randomness and each note seed mined once per chain, except that class I and `key` keep all runs.

A design need not have joint payments. If it does, three games take a *joint clause* (`winJ`). Displays may declare what each party pays, and `authority` reads the co-payers' approvals together. `faithful` holds each co-payer's display to that co-payer's request. And $\mathcal{A}$ also wins `pay` if parts that make one balanced, minable payment are refused, or cannot be mined at some fee up to the cap.

**Delegation and order, in full.** Take an approved plan with no co-payer, a tip, and the job for the newest anchor with the fee at the cap. Take also the steps by which the host proves the plan there, from the signatures and an empty disk. There are none if it refuses. A document *follows* from some words if each of its words is derivable from them. The *randomness* is the first $64(1 + \text{inputs} + \text{outputs})$ fresh words of that proving.

The *prover* can make a step if its witness, or its operation on proofs held, follows from the job, the chain and the randomness. $R$ must accept the witness on signatures that each come with the job or are under no honest account's key. The *host* can make a step offline if the witness or operation follows from the plan, the host keys of the inputs' accounts and the randomness.

- $\mathcal{A}$ wins `deleg` if the job does not follow from the plan, the signatures, the inputs' $\mathsf{pak}$ and the chain, or if neither prover nor host can make some step.
- It wins `delegAll` on the same first clause, or if the prover cannot make some step when all the approval's signatures count as coming with the job.
- It wins `order` if it wins `deleg` on a job made without the signatures. It also wins if the proof box passes the steps with the signatures, and without them refuses the steps that are not bare. A step is bare if its fact is declared so, $R$ accepts it on at most one signature, and fact and witness follow from the device's request.

**Declared constants.** A version anchored after $n$ blocks has the epoch $x = \lfloor (n - \mathsf{lag})/E \rfloor$, and lives below height $(x + 2)E - \mathsf{early}$. `Params` asks that

```math
1{,}024 \le E \le 16{,}384, \quad 1 \le \mathsf{lag} \le E - \mathsf{early}, \quad \mathsf{kept} \le 3, \quad \mathsf{wait} < E, \quad a \le 1{,}024, \quad b \le 16.
```

A design must also admit 64 actions, 64 words of memo and values up to $2.1 \cdot 10^{15}$. Its chain must have a life of at least $2^{24}$ blocks, with no cap on a note's age, and its approvals must last at least 2 epochs. The goal of [quick spends that survive an epoch boundary](../../goals.md#r25) needs $\mathsf{lag} = 1$, and that of [a two-epoch window](../../goals.md#r31) needs $\mathsf{kept} = 2$.

#### 4. Privacy

Two runs that are allowed to leak the same should look the same. For each run, the machine logs the view of the coalition $C$, and the *ideal execution* $x$, which lists the requests with names in place of keys and notes. A *leakage function* $L(C, x)$ says what $C$ may learn. The *last answer* is the newest thing that the machine has shown to $C$. Two views are *alike* if no test of equality or order on derivable words separates them.

Here every party has the same address indices, and honest accounts are paid by name. Replayed randomness is not played, and neither are stolen disks, which by `stateless` are only caches.

Let $p$ and $q$ be runs in a class $P$ whose leaks are equal up to renaming. $\mathrm{Priv}(P, L)$ asks two things of every such pair.

- **(A)** If $p$ and $q$ are alike before the last answer, then the requests of $q$ have a run in $P$, with the same leak, that is alike to $p$ after it.
- **(B)** A malicious move, computed in the same way from the two views, is admissible in both runs or in neither.

Clause (A) may pass to another run because hash values can fall in any order. Two further clauses guard against leaks that hide in that order, or in the leakage function itself.

- **(O)** The order of unseen words decides only the order within sets. So no document carries rows or roots picked by such an order.
- **(V)** What is extracted from the coalition's own objects tells it nothing new. After any block, offer, delivery or join with malicious parts, the conclusion of (A) follows from equal leaks *without* the extracted data, plus what $C$ can confirm by writing. Jobs must go to $C$ or to nobody, and the clause is vacuous if the matching run mines a named note seed twice.

`Criterion` asks for these four. But (A), (B) and (O) say only that the same views are possible, and not that they are equally likely. For example, a design could post three hashes $h_1, h_2, h_3$ of $\mathsf{mk}$ as a sorted set, which hides which is which, and later a secret bit XORed with "$`h_1`$ is the least". Either value can appear, but the secret bit makes the probability of a 1 either 1/3 or 2/3. So `EqualLaws`, the target for any claim of equal distributions, adds two clauses that count.

- **(C)** Let $p$ and $q$ be alike before the last answer, and consider the symbolic views that are alike to $p$'s. Some of them arise from the requests of $p$ with its *literal* leak, the same name for name. These inject into those that arise from the requests of $q$ with its literal leak.
- **(O\*)** A run can be repeated under any order that agrees with its own on the words seen or written before the last answer, and on a short list computed from them.

With these, each matched pair of a transcript and its literal leak has equal probability, for uniform orders and shuffles. Equal distributions of views need one more condition, on the game: the literal leaks of the two sequences of requests must be matched one to one, by runs in $P$ that are alike before the last answer.

**The leakage.** $L$ keeps a *tally* of the requests, its own record in names, which gives each honest move a verdict (Appendix C). From the design it takes only which blocks were accepted, the verdicts on steps that mix in seen malicious objects, $\mathsf{lag}$, $\mathsf{wait}$, the lax refusals, the epochs and what is extracted from malicious objects. The target $L_0$ is asked on a class of runs called adm0 (`admBase` in Lean), and the wider $L_0^+$ on `admPlus`. One move can take a run out of its class. For example, the classes omit honest aggregation over a malicious pack, and malicious writes between the showing of an invoice's note seed and its mining.

**Four notions.** These are asked on *plain* runs, which have one chain, and no delegate, co-payer or aggregator. Their note seeds and memos are fresh, no note enters two plans, no plan is proved twice or below the tip, and a delivered note is new, in a class of its own (Lean's `LedgerRules.plain` has the full list). The runs must also lie in adm0, and the tally must refuse nothing. On these runs, let the leak be just the *shape*. For each transaction shown, it has the number of actions, $\mathsf{pub}$, fee, memo length, $\mathsf{ext}$, anchor and outputs to the coalition. For each note shown, it has the position, value and owner. Each notion is $\mathrm{Priv}$ at this leak, on a class of such runs. So it asks for (A) and (B) only: the same views must be possible, and nothing is asked of how likely they are.

- *L-IND* is the counterpart of the ledger indistinguishability that [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) define for Zerocash, which bounds an advantage. The coalition may forge blocks, offer packs, deliver notes and see any $\mathsf{pk}$.
- *Note privacy* is L-IND with no malicious move.
- *OOB* is L-IND with notes' plaintexts shown, as if sent out of band. The change of a fee note is never shown.
- *Spend unlinkability* is L-IND with one list of nullifiers shown for each note, ending before its spend.

The four are our reading of [the privacy notions in Tachyon's documentation](../../goals.md#r13). The last three appear earlier, informally and under these names, in [the Orchard Book's page on nullifiers](https://zcash.github.io/orchard/design/nullifiers.html), and two of ours differ from it. There a note sent out of band travels by a private channel, whereas we show its plaintext. And there the attacker on spend unlinkability reads every note sent to an address, through the incoming viewing key. Our games have no such key, since delivery is ideal, and show a list of a note's nullifiers for earlier epochs instead.

The four notions follow from $\mathrm{Priv}$ at $L_0$ on adm0 wherever equal shapes give equal leaks, provided that the matching run of (A) is again plain, has the same shape, and has nothing refused by the tally (`privOn_of_priv`). Equal shapes need not give equal leaks once $C$ picks a member out of a set. Equal distributions of views, and so a bound on an advantage, do not follow. By the route above they would take (C) at the shape, (O\*) on these runs and the one-to-one matching.

#### 5. What the ledger games leave out

Most of these games treat hashes as symbols, and all of them treat proofs as ideal. A real ledger has to make up both differences.

**Real hashes.** Keep the boxes ideal, and let the hash be a random oracle from tags and lists of words to words of $l$ bits. Let seeds, random words, memo words and note seeds be uniform and independent, and count them all as random words below. The machine supplies them, $\mathcal{A}$ picks them only by name, and a name used again gives the same word again. The coalition may now write any word, and any number that fits its field. A game that is met on free terms is then met on bytes, except with small probability, if the design has three properties.

- **(H1) Words are handles.** The design's code touches words only by hashing them, by making the word of a number, and by testing equality and order. The machine and the tests for a win do the same.
- **(H2) Numbers are typed.** There is a set $Z$ of $z$ numbers, among them 0 and $2^l - 1$, and each tag and arity has a set of *number positions*. The code puts only words of numbers in $[0, 2^l)$ at these positions, and uses the word of a number outside $Z$ nowhere else.
- **(H3) Order is read sparingly.** During a move, two words are compared by order only if the coalition can derive both, or if each is a hash value, a random word, 0 or $2^l - 1$. Putting a document in wire order once it has been shown does not count.

Derivability needs a meaning on bytes, and we read it from the log of hash calls. A word is derivable from a set $K$ if it is in $K$, is the word of a number in $Z$, is one of the coalition's *own* words, or is the value of a logged call whose arguments outside the number positions are derivable. An own word is one that the coalition wrote, in a move or in a hash call, when it was not derivable from its view. So a coalition that guesses $\mathsf{sk}$ wins `key`.

The proposition below is a statement of computational soundness. [Cortier, Kremer, Küsters and Warinschi](https://eprint.iacr.org/2006/218) map runs on bytes to symbolic runs, with hashes as random oracles, and [Backes, Hofheinz and Unruh](https://eprint.iacr.org/2009/080) give a general framework for such proofs. We follow the same route, for code that also compares words by order, and give a concrete bound.

**Proposition (from terms to a random oracle).** Let a design with (H1) to (H3) meet one of the thirty games on free terms. Take a classical coalition that makes at most $q$ hash calls and writes at most $n$ words, counting the arguments of its calls. Let honest code draw at most $h$ hash values and random words up to the coalition's last move, and let $M$ bound all that are drawn, by anyone, up to the end of the test for a win. Then the coalition wins on bytes with probability at most

```math
\frac{M(M/2 + n + z) + h(n + 1)(h + q)}{2^l}.
```

*Proof.* Draw values lazily from two tapes of uniform words, one for honest code and one for the coalition's calls. By (H1) we can run the game a second way, on the same tapes, in which every word carries a term. Honest code builds terms. A word that the coalition writes at a number position is read as a number. Elsewhere it is read as the derivable term with that value, or else as a new atom of the coalition's. A hash call draws a value when its term is new, equality is tested on terms, and order on values.

Call a term *loose* if it is used outside a number position, and let Bad be the event that two loose terms get one value. Until Bad the two runs agree. Loose terms are then told apart by their values, and so are numbers in $[0, 2^l)$, so by (H2) distinct calls have distinct inputs, and the two readings of derivability coincide. If Bad never occurs, order the loose terms by value and extend this to a total order on all terms. The moves then form a run on free terms in which the coalition writes only what it can derive, and its verdict is that of the run on bytes. The design meets the game for every order, so the run is not won. It remains to bound Bad in the second run.

A loose term is a drawn value, a number in $Z$ or an atom of the coalition's, and by the way words are read no two terms of the last two kinds share a value. Suppose first that a drawn value falls in $Z$, or equals an earlier drawn value or atom. Each draw is independent of the past, so this has probability at most $M(M/2 + n + z)/2^l$.

Otherwise the coalition has written, as a new atom, the value of a drawn term that it could not derive. Its own calls give derivable terms, so this value is the entry $y_i$ of the honest tape, for some $i \le h$. Fix $i$, the coalition's randomness and all other entries. While its term is not derivable, $y_i$ is not shown and is not consulted in reading a word, so it affects the run only through order. By (H3) it is compared only with 0, $2^l - 1$ and at most $h + q - 1$ other entries. These cut the words into at most $h + q$ open intervals. For all $y_i$ in one interval the run is the same until the term becomes derivable, and so at most $n$ values in that interval are written. With the cut points themselves, at most $(n + 1)(h + q)$ values of $y_i$ are bad. Sum over $i$. ∎

The last term is the price of order, and some such hypothesis as (H3) is needed. A design that credits a note only if one of its words lies below $\mathsf{sk}$ never makes $\mathsf{sk}$ derivable, yet on bytes a payer finds it by bisection in $l$ deliveries. If the order of underivable words never reaches the coalition, there is a single interval and the term falls to about $h(n + h + q)$.

By reading, the models of Theorem 7 have the three properties, for address indices below $2^{64}$. There $Z$ holds the numbers below $2^{64}$, the word of the parameters and the largest word, and the number positions are those of `TypedClosure.ty`. The models read order to sort stamps and lists, and to sort an epoch's words and find a gap among them. The words of an accepted action are hash values by [g0] and [g1], and honest code mixes an offer only with packs that were shown or were built from offers and shown packs, which in these models adds no new word but an anchor.

At $l = 256$ and $h = 2^{40}$, the bound [is](../../code/systems/recursive-design-specification/terms.py) about 1/4 at $q = n = M = 2^{107}$. Blocks filled to the size limit for the declared life of $2^{24}$ blocks hold about $2^{34}$ default payments, which reach this $h$ at 64 drawn values each, and a spend of an old note draws a further nullifier for each epoch of its age. Each further factor of 4 in $h$ costs one bit of $q$ and $n$, so at $h = 2^{48}$ the bound is about 1/4 at $q = n = 2^{103}$. The count $M$ includes the test for a win, which for `bump` and `canon` proves a plan at every fee up to the cap. For such $n$, the term in $M$ stays below $2^{-16}$ up to $M = 2^{120}$.

The proposition does not cover privacy, for which see Theorem 8(c), or quantum queries. The nine games of class I do not need it. With the boxes ideal, and seeds and random words distinct as those games ask, a win by any coalition, classical or quantum, yields a collision or a preimage of 0 (Theorem 7, which counts a claw on the split key of §13 as a collision), and [a generic search for a collision](../../conventions.md#profiles-p1-and-p2) takes about $2^{128}$ classical or $2^{85}$ quantum queries.

The proposition takes seeds as uniform and independent. In the design, the accounts' seeds come from the device's one seed (§7), so they are uniform only up to the advantage against $T$ and $H$ as PRFs. Nor does it cover the memo of Appendix A, whose first word is a constant, and whose other words, like the note seeds and address indices, are computed from keys, addresses and fresh words. Like the games, it has no plan move whose note seeds or memo words the coalition writes.

**Real proofs.** The relation $R$ calls the hash, so replacing the proof box by succinct proofs is a heuristic ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728)), unless the argument uses only collision resistance and PRFs. To stand in for the boxes, real parts must supply the following.

- Proofs are complete, and $\mathsf{Post}$, merging and cutting need nothing but proofs. A pack has one proof, whose length, key and shape depend only on its statements.
- Proofs are simulation-extractable, up to what $\mathsf{Post}$ derives. [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/012) define such a notion for malleable proofs, and [Abdolmaleki, Campanelli, Dao and Khoshakhlagh](https://eprint.iacr.org/2025/2037) study one for proof-carrying data. Extraction must work beside a signing oracle, the setting of [Fiore and Nitulescu](https://eprint.iacr.org/2016/112).
- Each released proof hides its witness. The prover's randomness is bound to the statement and the witness, against resets of the kind that [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) study.
- Signatures stay unforgeable after many messages, and their bytes can be simulated from key and message. A key of no honest account, such as the host's one-time key of §7, needs a proof of knowledge, since the signature box accepts anything under it.
- Reads are private. The shuffle is uniform, fresh for each plan, and cannot be biased by co-payers.

**Goals.** Our reading of Tachyon has 38 goals. The games play sixteen of them, and the others stand as follows.

- Eight are played in part: [spend authority](../../goals.md#r3), [stable txids](../../goals.md#r9), [fresh addresses](../../goals.md#r20), [evidence that anyone can build](../../goals.md#r24), [aggregation by anyone](../../goals.md#r26), [cheap, pruned validators](../../goals.md#r30), [a proof's capacity](../../goals.md#r34) and [block rules](../../goals.md#r36).
- [Signing and proving in either order](../../goals.md#r6) is a soft game, and [a device that never proves](../../goals.md#r5) is built into the syntax.
- Three are left to the real parts: [128 bits with no trusted setup](../../goals.md#r10), [unlinkable proofs](../../goals.md#r18) and [retroactive privacy](../../goals.md#r19).
- Nine are not played: [threshold custody](../../goals.md#r12), [notes that stay bound to their owners under quantum attack](../../goals.md#r21), [finding payments without a scan](../../goals.md#r28), [proving on phones](../../goals.md#r29), [scale](../../goals.md#r32), [no block-wide accumulator](../../goals.md#r33), [little data on chain](../../goals.md#r35), [viewing and disclosure](../../goals.md#r37) and [no raw secrets out of band](../../goals.md#r38).

Nor do the games model cost, timing, IP addresses, branches, undo data, the wtxid or the payment protocol. Among the moves that they lack are a second approval of one plan, a delegate's return of its stamp, note seeds and memos made of the coalition's own words, and honest steps that mix offers with unseen packs. The memo stands in for payees outside the shielded pool, and `refee`, `reprove` and `agg` skip joint plans.

### Wallet games

A sound ledger does not stop a wallet from paying one debt twice, or from showing money that is not there. Nine more games look for such faults. The coalition drives a wallet through restores, forks and lies. Meanwhile the game keeps the true chain and a record of what the user meant, and flags any step at which the wallet departs from them.

The game's side is `Net`, a validator together with a stateless reader who says what each account really holds. The wallet under test is `HushGames.Prog`, which comprises host, sync engine, prover and device. Our instance of `Net` (`OnceLinks.net`) has the core's validator on bytes, its memo, its transparent pool and the device's pages. In place of checking proofs, it asks the miner for a witness of every item.

A wallet *meets* a game if every run that is flagged for it has a *clash* among a named list of calls. In our instance a clash is a collision, a hash value below $2^{128}$, a cycle of calls or a failed decapsulation (`OnceLinks.clash`). Headers and the host's own hashes count only for collisions among themselves and for cycles. A theorem must name that list, the real hashes, and the functions by which the game reads the wallet's requests, replies and jobs. A careless choice of these would make it vacuous. The list is tested on plays (Appendix D), and the rest is checked only by reading.

**The user** holds a seed, a copy of any roster, and *acts*, the things that they mean to do. An act of payment names the account, the payees (fingerprint, value and text), the value that leaves the shielded pool, a fee cap and a last height. If nobody is paid and no value leaves the pool, it also names the total spent. The user approves only when every page fits the act and nothing goes unshown, and at most once for each time that the act is stated. They may also refuse a request that fits. Pages that only export or enroll keys may be approved on any host.

The user also has duties. They repeat an act only from a current screen, on whose chain it has not been mined. They read addresses on their own device. The members of a shared account go on founding it until they all read the same $\mathsf{avk}$, accept no other afterward, and compare the inputs' name at each approval.

**The coalition** may write any word, and knows every viewing key, plan and issued signature. It owns the servers, miners, payers, delegates and services, any malicious hosts, and fewer than $t$ members of each shared account. It picks all randomness, delays and replays messages, and clones hosts or resumes them from snapshots. It can boot a host on any disk that a copy once held or on any mix of authenticated files, with the advice lost or edited.

It cannot forge signatures, proofs, the device's enrollment tags or the host's authenticated files. (Our disk key is hashed from viewing data, so a host whose disk is written by a holder of the viewing key counts as malicious, and only the clauses on the device and on what is mined still apply.) Every header that it serves belongs to a valid mined block, dated at most two hours ahead. The best chain has the most work, and forks are at most $\mathsf{fin}$ deep.

We also assume that a host's clock and birthday are true, that each step saves before it sends, and that one honest copy of a roster survives. Links to honest devices are authentic, though not private.

| Game | The wallet loses if |
|-|-|
| LOSS | A mined transaction spends an item without enough honest approvals of its txid ($t$, less the number of malicious members). Or it departs from the act: it takes more than the payees and the cap, or than the total; an honest payee is not credited; it is past the last height; another value leaves the shielded pool; or the change is split over more than 3 notes. |
| ONCE | Two txids of one act are on one chain. Or the user is *unsure* whether an act repeats an earlier one, and its plan shares no input with a lapsed, invalidated or dropped plan that a fork could still mine. |
| CONSENT | A version, job, request for approval or query to a service has no act behind it in this life of the host, or only a dropped one. Or one statement of an act yields a second txid, or a second request to one device. Or keys are requested after the first screen. |
| KEYS | A roster is kept that is not the approved $\mathsf{avk}$'s, or one $\mathsf{avk}$ has two sets of keys. Or an address is not the account's, is not current, or is asked of someone else's device. |
| HUSH | A device's reply contains a secret word or a viewing word. |
| SHOW | The screen's items, values or own spends differ from what the stateless reader finds at the screen's tip. Or that tip is unmined, stale or lighter than the last one shown. Or an act is falsely shown as *paid*, or as *dead* (never to be mined). |
| TOLD | The history lacks the line of an item still held, or of a payment made. |
| LIVE | The wallet does not catch up or pay in time, as defined below. Or it takes an input of a live plan that it knows, or shortens an approval that was meant to be long. |
| QUIET | Two hosts with equal public inputs differ in their requests or tips, or equal copies pick different inputs. Or two payments that agree in their tips, counts, kind, public value and fee cap differ in fee, anchor, expiry or size. (All caps from four times the least fee upward count as equal.) Or two transactions share randomness, or a service is shown a mined word or a viewing word. Or the host sends a version that is invalid in its chain's next block, a job or request whose inputs are gone, or a job that has expired. |

LIVE counts only *fair* blocks, during which one honest server, the devices that are on and the user all keep answering the host. Delegates, services and other members may be silent or lie. In our instance a payment's least life is 39 blocks, and the wallet declares two constants of its own, $a \le 19$ and $b \ge 16$, which are not the ledger's size bounds of the same names. On a chain of $\ell$ blocks it must show the best tip after $a + \ell/b$ fair blocks, counted across restarts. A payable act, a resumed one or a request for an address must be served within $a$ blocks. A payment must then be sent again every $2a/3$ blocks for four fifths of that life, at a rising fee while blocks are full.

The games do catch faults. They are programs, and [we play them](../../code/systems/recursive-design-specification/wallet-games/) on the wallet program of Appendix D. It raises no flag in 29 scripted plays or in 60 random ones. We then switch in 39 single faults, at least three for each game, and each is flagged in the game that it was meant to break. No play fills a block, so the clause on rising fees is not tested. On a small net with no clash, Lean proves that a wallet pays with no flag (`Small.pays`), and that each of 16 faults loses one of the six safety games (`Small.lost`).

### What the wallet games excuse

A wallet that has lost its files cannot know what it signed a minute ago, so some excuses are needed. Ours are in places wider than that. Here are the ones that shape what the games mean, and [the Lean definitions](../../lean/shared/recursive-ledger/WalletGames/) have the remaining corner cases.

**ONCE forbids much less than paying twice.** Two txids of one act are excused if the copy that asked for the second had lost the first, and held a chain without it, at most $\mathsf{fin}$ blocks past its last height. This is the usual case after a restore, rollback or clone. The game also lets a second payment through in three more ways. In [plays of our program](../../code/systems/recursive-design-specification/wallet-games/), each of them pays twice with no flag, as do a restore and a rollback.

- The act is stated twice, and at least one of the two approvals goes through a malicious host.
- The user states a *new* act beside a live plan shown as open, or from another account. A new act is taken at any screen, so if the first payment is mined between the user's look and their order, both pay.
- Members compare the inputs' name each time that an act is stated, but do not remember it. After a repeat, one member on a malicious host can join the corrupt members in signing a rival on other notes.

The clause for an unsure user skips a plan that was dropped and stated again, one that no honest device has read, and transparent payments across an upgrade.

Repeating an act that is already mined on the chain shown is not a legal move. But the game judges this by what that chain really holds, whereas a real user has only what the screen lists. And SHOW and TOLD make the screen list only the spends of credited items. Suppose that Alice spends a note from a malicious payer. On a fork, the payer makes that note again, with the same $\mathsf{cm}$ and a memo that her wallet cannot read. Anchors cover no memo, so her released version is valid there as it stands. It is mined, and a host that has lost its plan shows nothing of it. In our play of this attack the game bars her repeat, and raises no flag if she states the payment as a new act. With the rule changed to read the screen, the repeat goes through and ONCE is lost.

**Other moves are barred too.** The coalition may not serve an invalid block that carries work. This is a real restriction, since our hosts check no proofs or signatures and would believe it. It may not pass a device's refusal to another host or another life, or feed an honest host a payment's signature that a malicious host obtained, although that payment can still be mined. It may not found an account again under a label that all honest members have joined. Where the plan fixes the quorum, as in the bounded-depth variant, the user names only honest members.

**Mixed files.** A host that boots on a mix of files, or on the disk of another wallet or birthday, is taken to know no earlier plan. It is freed for good from ONCE's clause for an unsure user, from LIVE's clauses on locked inputs and resumed payments, and from QUIET's comparisons. It may call an unknown act dead, and query any service that anyone has named. Lost or edited advice lifts some of the same clauses.

**LIVE asks for a payment only in good conditions.** The act must come from a fresh screen at the best tip, with $t$ devices on, a true roster and current software, and must leave a payment's least life plus 8 blocks before its last height. It must also be *payable*. That is, its cap is at least four times the least fee, and the largest mature, unlocked items cover it, using at most 64 notes that fit the history proof, or 3 transparent coins with 14 signatures. The live plans of any copy lock their inputs. An unsure or repeated act may wait on a question for as long as another unmined plan, at most $\mathsf{fin} + 1$ blocks past its last height, has inputs that the act's account held unspent at some point in the last $\mathsf{fin} + 1$ blocks.

The obligation ends at a reorg, an upgrade, a sleep, a refusal, a drop, or an approval or spend made elsewhere. Its clock stops while the user is slow to approve. The fee need not rise on a transparent payment, once it is four times the least fee, or if the cap is under twice the fee.

The other games excuse less.

- LOSS leaves transparent change out of its limit of 3 notes. It ignores lines of value zero, and does not ask who gets the fee note, within the cap. A malicious payer need not deliver a note.
- CONSENT lets an act survive a snapshot that is resumed before the host would count as asleep. Opting in to a service outlasts a boot.
- HUSH looks only for literal copies of words. It ignores those already in the request, and viewing words in the replies that export or enroll keys.
- SHOW and TOLD let the wallet refuse to show anything. A server may hold the tip back for 15 minutes after the host adopts it, or longer on the user's word. An act's fate may be left out once it is paid, and is unconstrained more than $\mathsf{fin}$ blocks past its end, or below the birthday. Spends that nobody approved need no line.
- QUIET compares two hosts' requests, tips and picks only if their randomness, times, boots and instructions are equal and their disks unedited. It lets retries be linked. The number and tips of releases may show, as may the number of inputs and a cap below four times the least fee. It ignores what a server learns by omitting or faking data, and purely transparent payments.

**Nine bad wallets raise no flag.** The first eight are [played](../../code/systems/recursive-design-specification/wallet-games/) as variants of our program, and the last follows from reading the clauses. A wallet can escape the games although it:

1. gives a service unspent nullifiers, values or words close to its keys;
2. answers a request for an address with one of another kind or index, such as a transparent address;
3. pays elsewhere when the payee's address is one that no honest key can own;
4. shows an act as open that is unknown, refused or, after a restore, paid;
5. invents or doubles lines of its history;
6. hands out jobs after a refusal;
7. keeps using a service that the user has dropped;
8. locks 64 inputs with one plan;
9. spends one of its transparent coins along with a shielded payment.

The list is not complete. The games also do not look at when and through which node a payment is released. A wallet that picks its delay, or its number of inputs, from secrets escapes QUIET's comparison of payments. The games leave to the core's theorems what proofs, memos and jobs hide. And they do not cover address reuse, the inputs that a malicious host picks, joint payments, light wallets, faulty validators, or the wrapper that vetoes payments in our program (Appendix G).

### Slack and open points of the games

The ledger games have slack too, of which we know the following.

- The rule for when a plan stops being due, and the bound in `prune`, are our choices or artifacts of the model.
- `agg` does not count derived words as new, and `sync` does not count numbers, such as heights and positions, that are read from discarded blocks. The public value may count once for each co-payer.
- `twin` says nothing if a note's class is its commitment, although `spend` then covers it. Two honest plans that make the same note escape `once`, `graft` and `receive`.
- `deleg`, and the clauses of `prune`, `agg` and `sync` that ask which words can be derived, have content on free terms. On bytes they have content only when read on a log of hash calls, as in section 5.
- `Criterion` asks for `Meets` rather than `Met`, and takes the mode as a parameter. Clause (O) and the four notions are stated only in the mode *fresh*.
- Only reading checks that a design's bare facts, its disk and its one proof per pack are as declared. Reading must also rule out a design that tells terms from bytes, by testing whether integers wrap, and then works only on terms.

The main open question is whether any design meets `Criterion`. The core does not (Theorem 8). Nor have we shown that any design meets both the joint clause and $L_0$, or that every clause is needed.

## Appendix C. The target leakage $L_0$

A privacy game needs a list of what each party may learn. Ours is $L_0$. We wrote it from the goals rather than from the core's format, so the core can miss it, and Theorem 8 shows that it does. It covers the core, with ideal hashes and signatures and with ideal proofs that hide at each release. Any linking by IP address or by session is an input. What the channel wallet's payments show is listed in Appendix G.

Take a payment with two inputs, a payee and change. A stranger is allowed a few numbers about it, such as its count of four actions, its fee and the length of its memo. The stranger also sees words, but is allowed to learn only which of them are equal. If the host proves the plan again in the same epoch at a higher fee, most of the words repeat, but the proof is new, and so is $\mathsf{chg}$, the commitment to what is left of the fee note. So a stranger who sees both versions is allowed to link them, but still not to learn which actions are the spends.

Three goals shape the details. [Spends and outputs must look alike](../../goals.md#r14), although the number of actions may show, and so may which two words belong to one. Hence an action's *pair* of words has no order, and dummy actions are not counted. [Addresses must not link](../../goals.md#r20), so each address index counts as a separate key, and not even a host key may tie two together. And [a proof can be attached to a transaction](../../goals.md#r26), so a stamp may show which of its versions carries it.

Where the goals leave a policy of wallets or servers open, $L_0$ takes the strict reading, and a second function $L_0^+$ takes the wide one.

### 1. The tally

Whether a step is refused can itself be a leak, and the game does not take the design's word for which honest steps should be refused. It keeps its own books, the *tally*, in names taken from the requests. There a version is a plan with an epoch and a fee. Drops, reorgs, lifts, merges and cuts are moves, whereas a restore, clone or rollback only changes what a wallet asks. The tally gives each honest move a verdict.

- A *credit* needs a note that has been made, is live, and is the first of its key and class.
- A *plan* needs distinct, credited, live inputs, a balance, and one fee note worth the cap.
- A *proof* needs an approved, unmined plan, a fee within the cap, and an anchor in the version's epoch. Each input must be born under that anchor. Its nullifier must be absent from each epoch from its birth up to, but not including, the version's.
- A *lift* stays within the version's epoch and the window. A *merge* takes disjoint packs at one anchor, and a *cut* takes a listed part.
- *Mining* needs a valid $\mathsf{ext}$, an anchor on the chain, and no repeated word within [the two-epoch window](../../goals.md#r31).

From the design the tally takes only what section 4 of Appendix B lists. A design may be more permissive than the tally, by declaring some of these reasons for refusal *lax*. The tally then carries on as if a step refused only for such reasons had been taken.

The anchor is one reason that may be declared lax. The tally names a stamp of a wholly honest block by its words, but gives the versions in any other block names that are fresh to that block. So if the coalition copies a nonempty honest block, the tally refuses to mine, above the copy, a version that is anchored at the original.

### 2. What each role is allowed to see

The leak $L_0(C, x)$ has an entry for each move of the execution $x$ that reaches the coalition $C$. Numbers are given outright. Words are given as one pattern of equalities over the whole run, up to renaming, and each word that $C$ can recompute is labeled. Sets have no order, although actions may stand in the uniform order of the shuffle.

Every coalition sees the chain, orphaned blocks included. Miners and aggregators also see the mempool. A coalition of several roles gets their entries and nothing more. Each entry gives the move's time, kind and receiver, and then the following, unless the step was refused, in which case only that fact shows. *Plan words* are words that name the plan, one for each action and one for the fee note.

| What is seen, and by whom | Numbers | Words |
|-|-|-|
| A version, by whoever gets it | The number of inputs plus outputs, $\mathsf{vbal}$, fee, $\mathsf{ext}$, memo length | Plan words, a word for the approval, pairs, $\mathsf{chg}$, memo |
| A stamp, by the mempool, an aggregator or a peer | Its anchor, as a position in the order of stamps and not as a block | Its versions, one marked as carrying the proof; one anchor and one proof |
| A block, by everyone | Its parent, the order of its stamps, and one anchor for each; not the anchors at which its versions were first proved | Those of its stamps |
| A list, by a sync service | Session, range of epochs, and birth epoch if asked | The listed values in order, after those of any proof that it extends |
| A private read, by a server | Session, epochs, count | None |
| A job, by a prover | Kinds, values, fee, anchor; not $\mathsf{ext}$ | Plan words, openings, fee note, the inputs' $\mathsf{pak}$; not the memo |
| A plan, by a host or a co-signer | Kinds, values, $\mathsf{vbal}$, $\mathsf{ext}$, key index, whether signed | Plan words, openings, fee note, $\mathsf{ak}$, memo; not $\mathsf{nk}$ or pairs |
| A part, by a co-payer | Net value, $\mathsf{vbal}$, $\mathsf{ext}$ | Plan words, memo; pairs, with the partial proof |
| A revealed key or note | A note's value | $\mathsf{pk}$; or $\mathsf{ak}$ and $\mathsf{nk}$; or the note's opening |
| A revealed seed | Its indices | Its keys and the notes delivered to it |
| A credit, by the payer | Each verdict on its note, until credited | None |
| An approval, by a malicious host | Which of the $\mathsf{ak}$ and seeds that it has seen are the device's | None |

A malicious move shows its index, and gives back in names what $C$ wrote. That means the honest versions in it (without pairs and $\mathsf{chg}$) and their positions in the block, the epoch, the notes spent, made or delivered, and the verdict of a join. A note with no name is given by commitment and value, and an offer is later known by its number.

**Equalities.** Two words are equal exactly when they have the same name. A plan word is named by its plan and its action or fee note, and $\mathsf{chg}$ by the plan and the fee. An output's pair is named by the note's opening, and a nullifier by key, class and epoch. A proof is named by its release, and a signature by its approval. A plan's change notes count as one class.

**Labels.** Knowing a $\mathsf{pk}$ or an $\mathsf{ak}$ labels its copies. A note's opening labels the pair of its output, but none of its nullifiers, which take both $\mathsf{pak}$ and the class word. So the opening alone lets a payer recognize the note being made, but not being spent. The opening of a change note also labels the plan's fee word, its cap, and $\mathsf{chg}$ at every fee.

A service may delay or refuse according to the values that it is given, and a release that waits for it shows this in its time.

**The wide leak.** Under $L_0$, a wallet may not fetch in the clear the public data that a spend needs. Planning, proving and crediting read the chain unseen, so a wallet that does not download every block must route those reads through asks, as in [our study of proving non-spend](../sets/pruned-epoch-nonspend.md). $L_0^+$ allows clear reads, which name the note and the stamp that made it. It also allows a server that spoils rows and watches the result, and one service extending another's proof. It shows why a step was refused, and the step's content if all the reasons are lax. And it shows sent plans to whoever holds the seed.

**The runs covered.** $L_0^+$ is asked on the class `admPlus`. $L_0$ is asked on adm0, which further excludes those policies and any step refused for lax reasons alone. Membership depends on the requests, their names, the mined blocks and the tally's verdicts. Both classes omit runs with:

- a seized disk, which amounts to several reveals, or a job sent to the chain;
- an honest lift, merge or cut of an offer, since $C$ can offer the result itself;
- a note seed used twice in one plan, or a shown seed put on a new key or value after a malicious write;
- a malicious write or a mined offer while a request is *loose*. That is, a note seed has been shown, and it has no note or its note is neither shown nor mined. Or the memo of a job or an empty plan is also in another plan;
- some irregular joint payments, such as one that takes a partial proof from another plan, or from the coalition although its own plan is wholly honest. Another is a pack with a malicious part, mined before all the packs in its block were sent.

Malicious packs and parts may be mixed only with ones that $C$ has seen. A design that shows joint plans whole has a wider leak, and must declare it.

### 3. The Lean definition

The normative definitions are `leakBase` and `leakBasePlus`. Unlike the account above, they omit servers that spoil rows and services that delay or refuse.

We know two ways in which they allow too much. Because a malicious move is given back in names, $C$ can confirm a guess by writing it, such as a job's $\mathsf{ext}$ or a bound on a fee cap. And any move whose receivers include the chain counts as seen.

## Appendix D. Theorems and proofs

We separate the question of whether the rules are right from that of whether a recursive proof really enforces them. Theorems 1 to 4 answer the first. They take every accepted proof's witness as given, and then use little more than the fact that a hash value has only one known opening. Theorem 5 goes from a block's bytes to those witnesses, which is where extraction is assumed. The remaining results concern the device's screen, the wallet, aggregation, the ledger games and privacy.

### Setting

**Words and parameters.** The tagged hashes $H_t$ may be any functions, provided that the nullifier hash splits as in §13. Words have a strict total order, and distinct numbers have distinct words. The parameters obey §16, with $`n_{\max} < 2^{16}`$ and $`0 < r < 2^{32}`$. As in Appendix A, $C$ is now the size of a group and $K$ the number of history reads. Our wallet anchors at least 8 blocks deep, whereas Theorems 7 and 8 take depth 0. [The safety statements of the recursive design](recursive-safety-statements.md) spell out the remaining conventions, on ranges and parsing, and the assumptions that every claim of liveness takes (P8 there).

**Up to a collision.** Collisions exist, so a theorem cannot assume that there are none. Following [Rogaway](https://eprint.iacr.org/2006/281), each of ours instead says where one can be found if its conclusion fails.

A *call* is a tag with its arguments, and a nullifier counts as one call. A list of calls is *clean* if distinct calls have distinct values, even under different tags, and no value is 0. For liveness, no value may be all ones either. A theorem's list has two parts. The *clear* calls are the validator's, and those of the keys, notes and device runs named in the statement. The others are the calls that check each witness.

The *finder* hashes a list and compares the results. A claim holds *up to a collision* if it holds, or the finder succeeds on the clear calls and those of some two witnesses. Two suffice because a list fails to be clean through at most two of its calls (`local2`). On bytes, success is a collision, a preimage of 0 or, for liveness, a preimage of all ones, for BLAKE3 or for the hash $`H_{\mathsf{ts}}`$ of §13. The lists must not do the searching themselves. Lean proves, for the real hashes, that a witness which meets its statement lists only calls that the statement evaluates (`closed_log`), and that the calls listed for the epoch trees are the validator's own (`hQuad_file`). For the other clear calls we argue this by reading the definitions. The validator's calls lie in lists whose length is linear in the chain's size (`clear1_lin`, `lin1_len`, `clear2_len`), so the finder is efficient.

**Witnessed chains.** A chain is *witnessed* if three things hold.

1. The validator accepted its bytes, block by block from the empty state, under any schedule of the changeable parameters that obeys §16.
2. No transparent id recurs.
3. Every item of every stamp has a witness.

We read the last as saying that an efficient extractor hands the witness over (P1 of [the safety statements](recursive-safety-statements.md)). Mere existence would bind no attacker, since collisions exist whether or not anybody knows one.

The theorems concern effects in the shielded pool, and leave out fork choice, work and time. Our transparent pool, started empty and with its counter at 0, meets its duties from §15.1 on ids, funding, the counter and values (`lane_break`). So it supplies the second condition, and `whole_lane` joins the two pools. This holds up to a collision of SHA-256, given the pool's signature checks and the issuance rules. It does not cover [4] or the separation of the two kinds of signed message.

**Lean.** Names in code type are Lean theorems and definitions. They are in [the ledger's folder](../../lean/shared/recursive-ledger/), unless another page is cited beside them. It holds [the rules, the ledger games and their theorems](../../lean/shared/recursive-ledger/LedgerRules/), [the wallet games](../../lean/shared/recursive-ledger/WalletGames/) and [the wallet program](../../lean/shared/recursive-ledger/WalletProgram/), and uses only the standard axioms. Theorems 1 to 3, and 4(a) apart from its last sentence, are [matched to Lean clause by clause](../../lean-index.md). Other names have the scope stated beside them. The witnesses in Lean are those of the statements in §10, and the cycle's proofs reach them through Theorem 5(c). The main theorems share one definition of the ledger's rules.

Their hypotheses can be met. At the settings of §16 and with the real hashes, Lean proves that a chain of seven blocks is witnessed and has clean lists (`ledger_std`, `endQuad_std`). It holds a deposit, a mint and a lifted payment by two seats of a 2-of-3 account (`account_std`). A second chain spends from a 3-of-3 account under the spread statement (`spread_std`). Both stay inside the first epoch, take the signatures as given, and have a stand-in for the transparent pool. A spend that reads epoch trees satisfies them at the same settings, at every age up to 16,384 epochs, from a one-key account, whose signatures are again taken as given (`late_spend`). Its hash is a model on integers, which splits as in §13 and has no collision among listed calls. With the real hashes it is shown at toy settings, with epochs of two blocks (`acct_Q`, `endQuad_ex`).

For the 104 and 128 kB variants of Appendix H, the bounds on the rounds are in [a separate folder](../../lean/short-proofs/self-verifying-proof-coding/), with the scope given in section 6 of [our study of its coding step](../short-proofs/self-verifying-proof-coding.md).

### Theorem 1 (ledger)

A note is *made* as an output, as the change of a fee note, or as a mint.

**Theorem 1 (ledger).** On a witnessed chain, the following hold up to a collision.

- **(a)** Each bundle has $\text{inputs} = \text{outputs} + (w - \mathsf{fee}) + \mathsf{vbal} + \mathsf{fee}$, in the integers.
- **(b)** Each spent $\mathsf{cm}$ was made in an earlier block, with the same value.
- **(c)** No $\mathsf{cm}$ and no $\mathsf{mk}$ is spent twice.
- **(d)** No $\mathsf{cm}$ and no $\psi$ is made twice.
- **(e)** No txid is mined twice.
- **(f)** The sum of $\mathsf{vbal} + \mathsf{fee}$ over all bundles, plus the value of the unspent notes, equals the value minted.

So the shielded pool creates no value. That mints and negative $\mathsf{vbal}$ are paid for is the transparent pool's duty. The Lean theorem is `Fam.Ok.ledger`, and `Safe.bytesQuad` applies it to bytes, with the epoch trees of §13 and the quorums of §15.

The one subtlety is that (c) and (d) lean on each other. Nonces are unique because each descends from an input that can be spent only once. But a note can be spent only once because it is made only once: if the same $\mathsf{cm}$ stood at two leaves, a second spend could claim the later birth, and skip the epoch that holds its nullifier. An induction along the chain breaks the circle.

First comes the lemma that lets validators forget. It says that the stored sets and the epoch trees leave no gap between them.

**Window lemma** (`hQuad_once` for any hash that splits as in §13, and `hQuad_once_bytes` for the real hashes, which are proved to split so). Let the list of calls be clean. Let actions $a$ and then $a'$ be accepted, in blocks $h \le h'$ and with epochs $e$ and $e'$. Let their witnesses of $V$ open anchors of the chain, of lengths $\ell \le h$ and $\ell'$, so that $e = \mathsf{ep}(\ell)$ and $e' = \mathsf{ep}(\ell')$. Suppose that both actions show pairs of nullifiers of one $\mathsf{mk}$. Then $a'$ is not a valid spend with a birth epoch $b \le \lfloor (\ell - 1)/E \rfloor$.

*Proof.* Suppose that it is, and let $y = \lfloor h/E \rfloor$ be the epoch of the first block. Then $y \ge b$, since $\ell \le h$. We have $e = \mathsf{ep}(\ell) \le y$, and [age] gives $y \le e + 1$. So $a$ stores $`\mathsf{nf}_y`$ in $F_y$. In the same way, $y \le \lfloor h'/E \rfloor \le e' + 1$.

If $y \ge e'$, then $a'$ also shows $`\mathsf{nf}_y`$, dated $y$. The set $F_y$ is still held, because $\mathsf{exp}(y) \ge \mathsf{exp}(e') \ge h'$. So [p0] or [p1] refuses $a'$.

If $`y < e'`$, the anchor of $a'$ has length $\ell' > e'E \ge (y + 1)E$. So $F_y$ is complete, and lies under $`\mathsf{hist} = c_{e'-1}`$. As $`b < e'`$, [cover] makes $a'$ pick a port in use, with $`\mathsf{ka} = H_{\mathsf{ka}}(\mathsf{mk})`$ and $\mathsf{lo} \le b$. That port ends a run of live reads on this $\mathsf{ka}$, starting from $\mathsf{hist}$. Epoch records open in only one way, so the run reads the epochs $e' - 1$ down to $\mathsf{lo}$, and $y$ is among them. Below the record of $y$, each block of the read holds four true nodes of the tree, since tags tell leaves from inner nodes and an absent node, being 0, has no opening. So $Q_0$ holds consecutive words $z_i$ of the sorted set. The read puts $`\mathsf{nf}_y`$ strictly between two of them, yet it is in $F_y$. ∎

*Proof of Theorem 1.* Assume that the list of calls is clean.

*Openings.* A hash value now fixes its tag and its arguments. So an item fixes its statement, and a txid the effecting data. A descriptor $A_j$ fixes its opening, the $\alpha_i$ and $`\alpha_{\mathsf{fee}}`$. Each $\alpha$ fixes a kind and a $\mathsf{cm}$, and $\mathsf{cm}$ fixes $(\kappa, \psi, v)$. Two spends of one $\mathsf{cm}$ have the same $\mathsf{mk}$, and $\mathsf{mk}$ fixes $\psi$.

*Part (b).* Block $h$ names only held anchors. A lift opens a true anchor and climbs to its span from a nonzero word, which must therefore be an earlier anchor. So $V_j$ opens $`\mathsf{anchor}_\ell`$ for some $\ell \le h$, and $e = \mathsf{ep}(\ell)$, as the window lemma requires. A spent $\mathsf{cm}$ climbs to $\mathsf{rt}$, so it is a leaf of the block $`i < \ell`$ that its path names, and $b = \lfloor i/E \rfloor$. By its tag it is a made note, and not one of the nullifiers among the leaves.

*Part (a).* Neighboring groups open $A_j$ alike, so the running totals cancel around the ring. Hence $\text{inputs} - \text{outputs} - w - \mathsf{vbal}$ is 0 modulo $2^{64}$. Its size is at most $`(n + 2) \cdot \mathsf{MAX} < 2^{64}`$, so it is 0. The change $w - \mathsf{fee}$ does not wrap, since $\mathsf{fee} \le \mathsf{feemax} \le w$.

*Every group has a ground.* Call a group *good* if $`\rho = H_{\mathsf{rho}}(\tau, g)`$, where $g$ is the bundle's $u$ or a $\mathsf{cm}$ that the bundle spends. A group with $\mathsf{clear}$ set is good. A group that neither owes nor clears is not new. So it has $j > 0$, and group $j - 1$ owes nothing and has the same $\rho$. By induction upward, every group that owes nothing is good. Group 0 is new, so group $c - 1$ owes nothing, and the successor of a group that owes keeps its $\rho$. By induction downward, all groups are good.

*Equal nonces have a common source.* Equal nonces have one tag, so both are pads, both are descriptors or both are mint words. Equal pads or descriptors give equal $\rho$, and hence a common ground. Equal mint words give one id. Equal $\mathsf{cm}$ give equal $\psi$, and equal txids give equal $A_0$, so the same holds for them.

*The induction.* We show that the made $\mathsf{cm}$ are distinct, taking the mints first and then the bundles in order. Mints differ by their ids. Now add a bundle, and take any two spends of one $\mathsf{cm}$ so far. By (b) both open notes made earlier, and by induction these are one note. So the spends have one $\mathsf{mk}$ and one $b$, which the window lemma forbids.

Hence no two bundles so far share a ground. They share no spent $\mathsf{cm}$, as just shown, and no $u$, since ids do not recur. A $\mathsf{cm}$ differs from a $u$ by its tag. So the new bundle's $\mathsf{cm}$ and $\psi$ differ from all earlier ones, and by [nodup] and tags they differ from one another. This proves (d) and (e). It also proves (c), because equal $\mathsf{mk}$ give equal $\psi$, and so one note.

*Part (f).* By (d) the made notes are distinct, and by (b) and (c) the spends map injectively to made notes of equal value. Sum (a) over all bundles. ∎

### Theorem 2 (no burn, no roadblock)

A validator refuses any word that it has already stored, which suggests a way to do harm without stealing. An attacker who published Alice's nullifier would *burn* her note. One who copied a tachygram from her pending payment, and was mined first, would put a *roadblock* in its way. But virtual actions apart, every tachygram is proved to derive from an input. So either attacker would have to use up an input of hers.

**Theorem 2 (no burn, no roadblock).** On a witnessed chain, the following hold up to a collision. The chain *shows* a word if that word is in the pair of a mined action.

- **(a)** Take a note, with keys $(\mathsf{avk}, \beta, \mathsf{nk})$ that give its $\mathsf{pk}$. If its $\mathsf{cm}$ is a leaf and the chain shows one of its nullifiers, then a bundle of the chain spends this note (`Fam.Ok.noBurn`).
- **(b)** Let $Y$ be a bundle with no virtual action that passes [count], [nodup] and [vbal]. Let it have witnesses of $V$ and $S$ under the branch row of some height, at anchors of the chain that are not above that height. If the chain shows a tachygram of $Y$, then a bundle of the chain spends an input of $Y$, or has the same nonzero $\mathsf{id}$ (`Fam.Ok.noRoadblock`).

*Proof.* By their tags, the word on the chain and the word that it equals are of one kind. The action that shows it is not virtual, since a virtual action's words, or the $\mathsf{mk}$ behind them, are values under the slot's own tags (*Names in Lean and tags*). Equal nullifiers give one $\mathsf{mk}$, hence one $\psi$, and by Theorem 1(d) one made note. Equal $\mathsf{cm}$ or equal pads give a common ground, which is a common input or a common $\mathsf{id}$. ∎

### Theorem 3 (authority, non-malleability)

The statement $V$ knows the note but no account, and $S$ knows the account but no note. The descriptor that both open ties them together, and the txid ties that descriptor to what the device was asked.

**Theorem 3 (authority, non-malleability).** Take bundles that lie on witnessed chains, or that pass the same tests and have witnesses as $Y$ does in Theorem 2(b). The following hold up to a collision.

- **(a)** Let $S$, in every branch row, be the quorum or the spread of §15 on the signing keys. Let a bundle spend a note of an address of $\mathsf{avk}$, and take a policy that hashes to $\mathsf{avk}$, with threshold $t$. Then the witnesses of $S$ hold signatures under the keys of $\max(1, t)$ distinct seats. They are on one $\mathsf{msg}$, made from this txid and a range that holds the note's group. Every device run that signs $\mathsf{msg}$ ran under $\mathsf{avk}$ on this bundle's effecting data. Its request listed the note, and held the true actions of the range.
- **(b)** Bundles with one txid, on any forks, agree in their effecting data, inputs, outputs and $`(\kappa_{\mathsf{chg}}, w, \mathsf{feemax})`$. Only $e$, the pairs, $\mathsf{fee}$ and $`\mathsf{cm}_{\mathsf{chg}}`$ can differ.

If one of those seats has a signature that no device made, it is a forgery, or the key was lost or belongs to a malicious member. The hypothesis on every branch row is why upgrades are trusted: a weaker $S$ in any row would open every account. On the cycle, the seats form a quorum once they are sorted (Theorem 5(c)).

The theorem speaks of the request, and Theorem 6 goes on to the screen. In Lean, (a) is `Fam.authority_seats` for the quorum and `Fam.authority_spread` for the spread, and (b) is `Cx.same_id` and `nonmalQ`.

*Proof.* Let the note lie in group $j$. Since $V_j$ and $S_j$ open $A_j$ and $\mathsf{rk}$ alike, the note's $\mathsf{ak}$ opens to the account of $S_j$. The note's $\mathsf{pk}$ fixes $\mathsf{ak}$, so that account is $\mathsf{avk}$. The message fixes the txid and a range with $`\mathsf{lo} \le j < \mathsf{hi}`$. A device that signed it recomputed the descriptors of that range, and they open in only one way.

If $t \le r$, check [59] gives $t$ distinct seats. If $t > r$, then $S_j$ also opens $`A_{j-1}`$ to the same $\mathsf{avk}$. So the group before has the same $t$ and range, the index $j - 1$, and the bound $b'$ that $S_j$ used. Going around the ring, all groups sign one $\mathsf{msg}$, and group 0 forces $\mathsf{lo} = 0$ and $\mathsf{hi} = c$. Seats rise within a group and across each bound, over the signature checks numbered 0 to $t - 1$. These exist because $t \le rc$.

For (b), the txid fixes the effecting data, and so every $A_j$. ∎

**What a forgery takes.** Model BLAKE3 as a random function on whole inputs. Then Theorem B′ of [our analysis of the hash signer](../signing/recursive-hash-signer.md) shows that the signer is unforgeable for $2^{30}$ keys with $2^{64}$ messages each, even against quantum hash queries, provided that signing queries are classical (`eufW_std`). With BLAKE3 itself put back, the keys and verifier of that game are the ones that $S$ checks (`forged_wins`).

Theorem A′ there treats fixed functions. It needs published security games for hashes, two of them on maps of our own, and a counting assumption that cannot be tested. If each game is taken at 128 bits, that bound covers $2^{64}$ messages under one key against classical attackers, but not under all $2^{30}$ at once. With the games' generic quantum values, it is vacuous at $2^{64}$ messages even for one key.

Neither result covers faults, two different builds of the signer (Appendix G), or a seed that also serves another derivation. And Theorem 3 counts seats rather than signers. A member's key depends only on its seed and the label (§7). So if a label is reused, a malicious member may hold a signature under an honest member's key before the account is founded. From it the malicious member can make a *mirror key* for its own seat, under which the honest member's signatures pass too (Appendix G, *Hash signer*).

### Theorem 4 (state, liveness)

A ledger that refused everything would satisfy Theorems 1 to 3. We also want pruning to lose nothing that a validator needs, and an honest owner to be able to spend.

**Theorem 4 (state, liveness).** Part (a) holds for any hash. The other parts hold on witnessed chains, up to a collision.

**(a) State.** The pruned state is a function of the chain, and accepts exactly what the unpruned rule accepts, which keeps every anchor and every set $F_y$. With at most $\nu$ actions per block, it holds at most $(2E - 1)\nu$ stored words and $2E$ anchors, besides the height, the trees' frontiers and the last epoch records (`ChainS.spec`, `quad_accepts` and `quad_state`, joined for the hashes on bytes in `chain_accepts`). Undo data are extra. As deep as they are kept, applying and undoing blocks gives the shielded pool the same state as a replay (`Nd.run`, `hQuad_law`). A block has only one accepted encoding for given bytes of its proofs (`bytes_canon`).

**(b) Join.** Let the parameters be fixed, and the newest anchor's epoch be past 0. A new validator can rebuild the shielded pool's state from trusted headers and two things more (`join_hQuad`). One is the true pairs of the last block's epoch and of the one before, by block and with their $e$. The other is the openings of two anchors, the newest and the last of the epoch before its own, down to the note tree's frontier and the two roots in $\mathsf{span}$. The transparent pool is treated apart (`join_ok`).

**(c) Spend, re-prove, bump.** Take a plan that the wallet's rules made for the current branch, and suppose the following.

- The account is a plain quorum with $t \le r$. Each of $\max(1, t)$ seats has approved once, and its signature verifies. If the plan spends no note, the host's key signs instead.
- The plan has not expired, and its $\mathsf{id}$ is unused. Its inputs are unspent and were born under a live anchor. If $\mathsf{win} \ne 0$ (*Wallet and policy*, part 1), that anchor's epoch is at most $\mathsf{win}$ past the plan's.
- Each input's age in epochs, times the smaller of $C$ and the number of inputs, is at most $K$.

Then, at any $\mathsf{fee} \le \mathsf{feemax}$, a version can be proved from those signatures, the plan, $\mathsf{nk}$, the policy's opening and key paths (§15), and an archive. It is accepted alone in the next block, check [85] apart, if it fits the size limits and [room], the back end is complete and the transparent pool accepts it (`whole_live`).

**(d) Recovery.** Let the signer be correct, and the chain have room for another block. Let the current branch row list the default memo and pass the tests of *Wallet and policy*, part 4, with the either-order and $\mathsf{cc}$ options off.

From the seed, the branch table and the chain, the device of §7 reissues an account's keys. Take one note, at most $K$ epochs old, that a scan finds with these keys and that the wallet credits to the account. The device signs a sweep of it into the account's own change, and the sweep is accepted as in (c) (`seed_back`). A shared account needs its member list, its transparent keys and terms, and the seeds of $t$ enrolled seats (`group_holds`, `group_back`). If $t > r$, which only the spread statement allows, the sweep has the weaker form given below (`wide_back`).

**(e) Survival.** Take a version with no virtual action, whose $e$ is its anchor's epoch, which has witnesses at that anchor (after lifts) and once passed the checks outside the circuit. It keeps passing the shielded pool's checks outside the circuit for at least $E - \mathsf{lag}$ blocks from its first anchor (`survival`). This holds within its expiry and branch and below height $2^{\mathsf{dH}} - 1$, as long as its anchor stays on the chain and its inputs and $\mathsf{id}$ stay unused.

Such versions, if they have no input or $\mathsf{id}$ in common, pass those checks together, in any sorted grouping with one anchor per stamp and room for the leaves (`block_pool`). Byte limits, proofs, the transparent pool and [85] are not covered.

**(f) Upgrades.** The theorems for (a), (c), (d) and (e) take any schedule of the changeable parameters that obeys §16. Plans and versions are read under the row of the next block. An archive built along the schedule is sound under every row (`archS_ok`).

*Proof sketch.* A bundle of epoch $e$ is tested only against $F_e$, $`F_{e+1}`$ and an anchor of epoch at least $e$, and only up to height $\mathsf{exp}(e)$. None of these is dropped before then, so pruning changes no verdict. The words held come from the blocks of two epochs, and the older set goes with the last block of the newer, which gives the count in (a). In (b), the headers fix the anchors' openings, and the pairs give the stored sets.

Liveness is Theorem 2 read backward. No nullifier of an unspent note is on the chain, so each falls in a gap of its epoch's tree, and the history reads exist. A bundle whose inputs and $\mathsf{id}$ are unused has no tachygram on the chain, so it passes [p0] and [p1]. For the same reason, two bundles with nothing in common do not block each other. An anchor of epoch $e$ has length at most $(e + 1)E + \mathsf{lag}$, which leaves at least $E - \mathsf{lag}$ heights up to $\mathsf{exp}(e)$. ∎

Part (c) has a weaker form for the spread quorums of the bounded-depth variant. There a plan of any threshold that meets the other hypotheses has true statements and passes the checks outside the circuit. This is proved from the bytes of the chain, under the hypotheses of part 2 of Theorem 5(d) (`span_live`). It takes the building of the plan, the signatures, the transparent pool and the stamp as given, and above $t = 2$ the plan limits who can sign.

Apart from this, parts (c) and (d) start from witnesses and are not composed with Theorem 5. Liveness across a change of signer or back end is unproved.

The hypotheses of (d) can be met. At the settings of §16 and with the real hashes, Lean proves them of a chain of two blocks with clean lists, on which a stranger pays a single account. The scan finds the note, the device signs the sweep, and the validator accepts it as bytes (`seed_std`). The KEM, the signing keys, the proof check and the transparent pool are stand-ins. At toy settings, a note two epochs old is swept, with the conclusion of (c), and the validator accepts the sweep as bytes (`seed_ex`). The proof goes through (c), whose hypotheses it meets on the way.

Both parts also cap a note's age, at the $K$ reads that a witness of $V$ holds (§13). They take the back end's completeness as a hypothesis, and the history proof stops one read short of that cap: its table of $K$ rows is proved to fit $K - 1$ reads (`child_complete`, and Lemma 4 of [the page on non-spend](../sets/pruned-epoch-nonspend.md), under its conditions). A group that needs all $K$ reads has a witness, but we have not shown that it has a proof, so the wallet's rules ask for fewer than $K$. We conjecture that on the cycle, cached history proofs give a note of any age a witness. None of the wallets or games relies on this.

### Theorem 5 (from bytes to witnesses)

Theorems 1 to 4 are handed a witness for every item, but a validator sees only bytes. Two steps lie between. An accepted proof must yield an *assignment*, a value for each wire, that satisfies the circuit's constraints. And that assignment must decode to a witness of $V$ or $S$ or, where the circuit verifies other proofs, to proofs that pass. The first step is extraction, which we assume. The second is where a forgotten constraint could create money, and it can be checked.

We check it without trusting the program that built the circuits. A *mechanical check*, written in Lean, reads the circuit files as untrusted data and says yes or no, and the theorems are about any files to which it says yes. Its verdict is a hypothesis of the theorems. We meet it by running the check as compiled code, so a claim about given circuit files trusts Lean's compiler.

The simplest case is a wallet's proof in the bounded-depth variant.

**Theorem 5(a) (constraints and statements).** Let the mechanical check accept one of that variant's circuit files for $V$ or $S$, with its layout of wires.

1. Every assignment that satisfies the constraints, with true BLAKE3 calls, decodes to a witness of its item, apart from the reads for which its history proof stands. Its signatures and its history proof pass their verifiers (`unitV_ok`, `p_out`, `sS_ok`).
2. Conversely, a witness without lifts gives a satisfying assignment, if its history proof satisfies the constraints of that proof's verifier and its signatures are as the signer makes them (`named_h`, `named_w`, `sS_fills`). For $V$ this is at the specified $K$, $D$ and $m$, and the witness includes its reads.

The condition on signatures is there because our signer keeps its chain steps within windows (Appendix A, *Parameters*), which the signature's verifier does not test. Completeness stops at assignments, short of the proof's bytes. The missing reads are recovered in part (d).

Next we need the right conclusion to aim for. At bounded depth, the argument replaces the attacker by a new one at each layer, and witnesses from one attacker's run say nothing about another's. So we restate Theorems 1 to 3 as they look from outside, in terms of the chain's public words and what honest parties hold.

**Theorem 5(b) (safety on public words).** Take a witnessed chain on which every branch authorizes by the quorum or the spread of §15. Name some honest notes, each with keys $(\mathsf{avk}, \beta, \mathsf{nk})$ that give its $\mathsf{pk}$ and a policy that hashes to $\mathsf{avk}$, and list some runs of devices, each of which passed the checks of §7, under the signing key that it used. The following hold up to a collision.

1. The shielded pool's counter covers the total value of any distinct named notes that are in the note tree and have had no nullifier shown.
2. No txid repeats.
3. A named note is in the tree at most once, and at most one pair shows a nullifier of it. Distinct named notes in the tree share neither $\psi$ nor $\mathsf{mk}$.
4. If a body shows a nullifier of a named note in the tree, then the witnesses supply signatures by $\max(1, t)$ seats of the note's account, on one message for that body's txid. For each of these seats, either a run listed under its key signed the message, and that run agrees with the body and lists the note, or no such run signed it.

If the list holds every run of an honest device, the last case means a forgery, a lost key or a seat held by a malicious member. Seats are counted, not keys, so a policy should name each key once. Lean proves this theorem from witnesses (`Hon.words`, `Hon.safe`, `Hon.Safe.seats`, `Hon.safe_spread`), and from bytes for the quorum (`endQuad`).

#### On the cycle

A step of the cycle verifies its children except for some claims about the circuits' matrices. It *folds* these into one claim, which it passes up, and the validator decides the claim at the top. So to descend from a block proof to the wallets' witnesses, we need an assignment for each proof on the way, we need each fold to be sound, and we need the descent to end.

**Assumption (extraction at any depth).** An efficient extractor, which has the provers' views but no device's seed and no new reply from a device, outputs a finite list of the real hash calls that it and the provers computed, with these properties.

- The list has no collision, under any keys.
- Each proof met on the way down from an accepted stamp determines, through the list, an assignment that satisfies its circuit.
- Each fold is sound: if the folded claim is true, so are the claims that went into it.
- The descent ends, so that the proofs met form a finite acyclic graph.
- Every history proof and every proof of a sync service in the list decodes, whether or not it is met, in any assignment that satisfies its verifier's constraints.

We put no bound on the list's size. That the extractor is efficient matters, since the bare existence of such a list binds no attacker. Lean takes the list as given, and does not time its decoder.

**Theorem 5(c) (from blocks to safety, on the cycle).** Let the mechanical check accept the branch table and the cycle's 16 circuit files. Let the Lean validator, with the Lean verifier, accept a chain of blocks from the empty state, with the transparent pool of §15.1 at constant issuance. On the cycle's rows, a stamp's evidence field in this validator holds only a BLAKE3 digest. The proof, behind a byte 1, comes from any store and is tested against that digest (`sealOk`). Given a list of calls as in the assumption, one of the following holds (`rec_chainP`).

1. The chain is safe. That is, the conclusions of (b) hold, and so do the transparent pool's duties named under *Setting*. For approvals that meet the hypotheses of Theorem 6, its clauses hold too, with the exceptions listed there.
2. Among the ledger's own hash calls, two inputs have one value, or an input hashes to 0. These form a second list: the calls of $H$, of the epoch trees' $`H_{\mathsf{ts}}`$ and of the transparent pool's SHA-256 that the validator and the witnesses make. The list also has the calls of the named notes, keys, policies, enrollments and device runs, and those of proof headers and keyed hash chains.
3. The constant of the simulation trapdoor, a hash of $\mathsf{chainid}$, has a preimage.

The assumption is close to the conclusion. What the theorem adds is that the parts fit: the circuits do contain the verifier, the fold and the statements, and what they prove is what the ledger's rules need. It is a statement of soundness for mined blocks, and bounds no probability for the chain. The decoded witnesses of $V$ may list more than $K$ reads, because caches chain. Lean states the conclusion for every large enough number of reads, and nothing else in it depends on that number (`cap_free`, `screened_X`). In case 3, and for collisions in proof headers and keyed hash chains, Lean shows that the offending values are among the listed assignments, but has no program that finds them. The table may also have rows of the bounded-depth variant, under the hypothesis on logs in (d).

Compiled and run, the mechanical check accepts the 16 circuit files of [our prover](../../code/shared/recursive-proof/), for one test network at the specified settings. Since the check fixes a hash constant of that network in the verifier of service proofs, a table with a row on the cycle passes it on that network only. Appendix G has a chain on which the other hypotheses are met too.

The theorem covers the 81, 104 and 128 kB variants (section 6 of [the page on the coding step](../short-proofs/self-verifying-proof-coding.md)), and the last also has [a theorem of its own](recursive-design-theorem.md). The other options lie outside Theorems 5 to 8, and the Lean proof does not carry over to [plain BLAKE3 calls](../short-proofs/plain-hash-calls.md).

The step from bytes to witnesses depends on three conditions, which stand on different footings.

- *Condition 1: the circuits contain the verifier and the fold, and wires are committed before challenges are drawn.* Lean checks the verifier and the fold as part of the theorem. It checks the order of commitments and challenges too, for the BLAKE3 wires from which challenges are drawn, though only as a fact about the transcript's structure, on lists of calls in which no new digest appears in its own input or an earlier one (`Gt.first`). This says nothing of the Keccak rounds inside history and service proofs, whose wires are never committed. They supply no challenge, but uncommitted wires are also a feature of the protocols that [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack.
- *Condition 2: proofs extract at any depth.* This is the assumption above, which speaks of the real hash. No theorem gives it. A step's circuit computes the hash that drew its children's challenges, so a model that treats this hash as ideal does not contain the cycle. For a single proof and its fold, Lean proves extraction with one ideal cipher and a crude bound (`Gt.good`; Appendix G). That result stops at depth one and is not composed with the theorem.
- *Condition 3: cached history proofs and the sync service are sound.* Their five circuits belong to the cycle, so supply integrity rests on them even if every wallet scans. Lean connects them to the ledger (`rec_all`, from which `rec_chainP` follows, and separately `bytes_HA`), for one format of inner proof and up to the breaks of cases 2 and 3.

The nearest result at any depth is about four [twins of the cycle](../recursion/proof-cycle-twins.md), after an idea of [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646). A twin gives up succinctness and sends its circuits' hash calls along with the proof, for the verifier to check against a random oracle. Theorem 1 there shows on paper that twins extract at any depth. It assumes correct circuits that are fixed in advance, our coding bounds, a layout of the history proof and, for two of the twins, a uniform trapdoor constant. Twins keep the cycle's challenges, Merkle trees and folds, so under its hypotheses the theorem tests the order of hashing and the way that a fold binds its children, although some faults escape all four twins (Section 9 there). It cannot see an attack that uses a circuit's power to compute its own challenge hash, and it gives no figure for the cycle itself. [Chakraborty et al.](https://eprint.iacr.org/2025/311) reach any depth by another route, from fast extraction and a further one-way primitive.

#### At bounded depth

The bounded-depth variant has three layers: the seal, the wallets' proofs of $V$ and $S$, and the history proof. With the tower of §20 as its back end there is a fourth, of batches. Neighboring layers draw their challenges from different hashes, so we can peel them off one at a time. We treat the top layer's hash as ideal and all the others as ordinary code, extract the proofs below, and repeat. A *log* lists the calls to one layer's hash, and it is *good* if any evidence that passes on it decodes to evidence one layer down.

**Theorem 5(d) (from blocks to safety, at bounded depth).** Let the mechanical check accept a branch table whose rows name seals and towers in any order, each with the circuit files of its circuit digest, and all with the spread circuit for $S$ (§15). Let the validator accept a chain from genesis, under the row of each height.

1. Fix the circuit files first, and take one layer's hash as ideal and all else as real. After $q$ queries that layer's log is good, except with probability at most $q^2/2^{256}$ plus the term in the table below (`relY_end`, `relSpread_end`).
2. Suppose that every branch row has good logs of real hash calls, which contain the calls made in checking its proofs, and those to the layer's hash inside the evidence decoded one layer up. Then, up to a collision, every item has a witness that is decoded from the logs, also across changes of row, each signature passes the verifier of its block's row, and the conclusions of (b) hold (`span_mixS`). This is so for any transparent pool whose identifiers never recur. With that of §15.1 at constant issuance, its duties hold too, as in (c).

| Layer | Ideal hash | Term | Does a circuit of this layer or a lower one compute this hash? |
|-|-|-|-|
| Seal, or top of the tower | BLAKE2b | $q/2^{132}$ | No |
| Batch (tower only) | BLAKE3's cipher, in keyed modes | $q/2^{136} + q/2^{215}$ | Yes |
| $V$ and $S$ | Keccak-f | $q/2^{136}$ | The history proof computes 12 of its 24 rounds, as TurboSHAKE's permutation |
| History proof | BLAKE3's cipher, in keyed modes | $q/2^{160}$ | Yes |

Where a circuit computes its layer's hash, part 1 reads those constraints as the real function, unrelated to the ideal one. So it says nothing of attacks that use them. The terms rest on our own coding bounds (Appendix A, *Parameters*). Part 1 is proved for the ideal models in Lean, which Appendix D of [the analysis of the seal and tower](../short-proofs/graded-tower-seal.md) describes. Lean's decoders here are not algorithms. Each picks its output by the axiom of choice, and a log determines that output only if it opens enough points. So part 2 gives the witnesses, but not the efficient extractor that *Setting* asks for. The mechanical checks of part 1, which contain those of part 1 of (a), run as compiled code and accept the files of [our tower](../../code/short-proofs/graded-tower-seal/proofs/test.out) and [our seal](../../code/recursion/masked-wallet-aggregation/circuit/release.out) at the specified settings. A table with these two rows then passes the check of part 2 (`mix_std`).

The two parts do not meet. Part 1 is about logs of an ideal hash, whereas part 2 needs logs of the real one, and we have no example of good logs. So we assume a *hand-off* at each layer: three for the seal, four for the tower, and for theft one more about the signer. Only the public events of (b) and Theorem 6 survive a hand-off. The balance of a single version does not, and nor do Theorems 2(b), 3(b) and 4.

How much is that to assume? If a hand-off says that the attacker's real calls form a good log, it is a knowledge assumption with no time bound, and is false for an attacker that replays a proof or hashes in private. We can instead let it say that an attacker on the real hash yields one on the ideal hash. For supply integrity, the hand-offs together are then equivalent to their conclusion, to within 2 bits of work at success probability 1/2 and 6.7 bits at $2^{-20}$. Appendix A of the same analysis proves this under three unproved assumptions, and N3 of [the tower theorem](../recursion/tower-theorem.md) is a similar result. Against quantum attackers the hand-offs assume more than they conclude.

So the table checks our parameters in an ideal model, and gives no security level. What bounded depth does settle is that the descent ends.

#### What both theorems leave out

Parts (c) and (d) follow one line of blocks from genesis, on one network, with the hash signer and one account per bundle. Undoing blocks and joining the chain late are left to Theorem 4, and that a wallet finds its mints is also proved separately. Rows of the cycle also fix $K$, $D$, $m$ and $r = 16$. Each row needs a circuit digest of its own, so one checked digest covers no upgrade. We give no probability for a failed decapsulation, a forged enrollment tag or a lost key.

We also assume that every branch row is sound and that signatures are unforgeable. The theorems are about the validator and verifier written in Lean. For any other implementation, that it agrees with them can only be tested, as we do for [our verifier in Rust](../../code/shared/recursive-proof/).

Constant issuance, which means no cap on supply, seems the easiest limit to remove. Given witnesses, `whole_lane` already allows any schedule.

**Conjecture (any issuance).** Theorem 5(c) holds for the transparent pool of §15.1 under any issuance rules, on one line of blocks from genesis with one branch row for each circuit digest. That is, given those rules and the transparent pool's signature checks, value is conserved and each mint is new.

### Theorem 6 (the device)

Theorem 3 ties each spend to a request that a device signed. But the user never sees that request, which an untrusted host wrote. The user sees pages on a screen, and compares them with what was meant, by the *user's test* of Appendix A, *Memo*. We want the chain to do what those pages said. We also want the payee to find the money, since the right note under the wrong memo is as good as lost.

**Theorem 6 (the device).** List the enrollments and approvals made with the device of §7, and count whatever the list omits as forged. Suppose that each listed approval passed the user's test. Suppose that each device's branch rows are rows of the chain's own table, and at enrollment are its first rows, and that a memo version names one KEM in that table, which no check tests. Take the hypotheses of Theorem 5(c), or those of part 2 of 5(d) with a mechanical check of the table (`span_device`). The following hold up to a collision, a failed decapsulation, a lost key, a forged signature or enrollment tag or, on the cycle, a preimage of the trapdoor constant.

1. An approved txid is mined at most once, and not after the deadline meant. If the deadline is a last epoch, this means by the end of the next one.
2. If it is mined, it pays exactly the triples (fingerprint, value, text) meant. The payer finds these payments from its keys, the chain and the branch table. So does a payee whose address was derived from its own account at a listed memo version. Every other output is the payer's own or is void, and the fee is at most the cap meant.
3. An honest note in the tree is spent at most once, and only on signatures by $\max(1, t)$ seats. Each signature came from an approval for this account and txid, or from no listed approval.
4. Approvals that share the name of an input are mined as at most one body, provided that their common input notes are among the named honest notes.

Lean proves these clauses given witnesses (`dev_words`, `DevicePress.rel_of`, `enr_of`, `again_once`), and writes them out in `dev_paid` and `dev_spent`. At the settings of §16 and with the real hashes, a mined payment from two notes satisfies the hypotheses of `dev_words` and is found by its payee (`device_std`); the chain of `seed_std` has an enrollment and an approval by the device of §7. Both use a stand-in for the KEM.

To *find* a payment means that the memo's scan finds it, and a wallet may still fail to display it. Each named payee finds its payment if decapsulation under the named payees' keys succeeds on the randomness derived for every place of the body (`dev_found`). A failed decapsulation here is a failure on the randomness derived for the place of that output in the mined body. An attacker may steer that randomness or choose the view root, so the average rates of FIPS 203 do not directly bound it.

Three further results round this out. Lean proves that the hypotheses of the first two can be met, by a withdrawal and by the spend of a coin, on toys for the hash, the KEM and the signature ([`one_met`, `own_met`](../../lean/shared/recursive-ledger/LedgerRules/DeviceEndInstances.lean)).

- *Transparent value adds up.* Count a bundle together with the transparent section mined beside it. The notes and coins that go in equal the payments meant, plus the payer's own notes and change, the transparent outputs kept, the fee and a surplus of at most that shown (`one_end`, which starts from the conclusion of `dev_words`).
- *Transparent coins need their keys.* An account's coins leave only under distinct keys of that account, as many as the threshold of a policy whose height has come (`own_end`). This needs that no signature pass under the type number of the view leaf (§15.1), which is true of our transparent pool (`vf_net`).
- *Honest plans pass.* The user's test of a payment reads only the bytes drawn (`DevicePress.seen`). Take an honest plan for a whole bundle, with $t$ at most $r$ and the table's limit, a deadline, and at most two extra outputs of value to itself. If the user means what it pays, and the limits meant on the fee, deadline, surplus and number of groups cover it, its pages pass the test (`build_release`). If it spends a note, has no transparent section and meets the test's clauses on an input's name and on the value of the inputs, and the either-order and $\mathsf{cc}$ options are off, the device sends the signature (`build_give`).

**What a malicious host can still do.** The theorem says nothing about transparent receipts, and does not tie a payment to an invoice or a debt. The device counts a transparent output at any of the account's addresses as kept, so the host can send change to an address that the user gave out on an invoice, and the invoice looks paid. And if the user owes one payee the same amount twice, the host can put one request to the device twice, so that two approvals make one payment. Both attacks [succeed in the wallet games](../../code/systems/recursive-design-specification/wallet-games/) with no flag. On the shielded side, a shop that skips the memo's scan has not tested the address index $j$, and can be fooled by a false one.

A second approval is also a second payment, unless the user compares an input's name. The members of a shared account must compare one by a route that avoids the host, or else two quorums with a thief in common can be made to pay twice. Three more gaps bear on paying twice. Nobody compares block heights with a source other than the host. Sweeping an account need not cancel an approval that the host withheld. And the proved duties of the transparent pool omit the expiry and branch of a section without a bundle, although its rules test both (§15.1).

**From function to firmware.** In the wallet program's model of the device, each reply is one that the function of §7 allows, with the signer applied to the message that it releases (`outps`, `outp_give`), although the converse is not proved. Nothing is proved of firmware. A device that reads a long request from the host more than once must make sure that it shows and signs one and the same message, or the host can steal, and §7 gives no protocol for that. Branch tables must pass a software release's tests and only grow, so that an old enrollment stays good (`restore_later`, `DevicePress.rejoin`).

We have no reduction for the enrollment tags. Lean does not show that keys are the signer's or that what is kept can be spent. The channel wallet's device and memo are not covered.

### The wallet program

Theorem 6 protects one approval. Asking for the right approvals, and telling the user the truth about them, is the wallet's job, for which Appendix B has nine games. Our wallet program meets six, loses two and meets the last only by assumption.

**Theorem (six wallet games).** Take the specified settings of the scanning wallet or of the bounded-depth variant, on branch 1 with no upgrade. In the model described below, the program's step function meets LOSS, ONCE, CONSENT, KEYS, SHOW and TOLD, unless there is a clash among one explicit list of calls (`std_run`).

Roughly, no funds leave beyond what was approved, one act is not paid under two txids, nothing is sent without an act, keys and addresses are the account's own, and the screen and the history agree with the chain. Each of these comes with the excuses of Appendix B. They are safety properties, which a wallet that never pays would meet too.

A *clash* is a collision, a hash value below $2^{128}$, a cycle of calls or a failed decapsulation, and one clash voids all six results. [Computed](../../code/systems/recursive-design-specification/wallet-games/) on the 23 of our plays that have at most 125 moves, 13 of them with mined payments, the list has 1,800 to 2,800 calls and no clash. One kind can be had for $2^{64}$ work, the birthday bound on the 16-byte hash values in transparent keys. It takes an attacker who picks the seeds of both keys, and so says nothing about forging under an honest key.

**The other three games.**

- LIVE is lost in its clause on locked inputs. Let the user refuse a plan, let a second plan meet it and be refused too, and let a clone of the host get the first plan approved after all. The host has marked that plan as stopped, so a third act takes its input, which the game now counts as locked. The clauses on screens and addresses are proved, barring a clash, on readable chains and unedited files (`PlanLaws.screen_end`). With shared accounts, the hosts of one that has no malicious member must hold only its members' own parts, and the clause on addresses covers runs that ask for no transparent address of a shared account (`group_end`). In runs without shared accounts, a new shielded payment of the scanning wallet with the default life also leaves in time if planning and proving succeed (`pay_B`). Its premises on the primitives are proved, among them that the transparent pool's signer is correct (`pay_std`, `StatelessSigner.correct`), but its further hypotheses on the run have no instance. That the wallet pays at all is tested.
- QUIET is lost in the choice of inputs. Let the user drop an approved act and then repeat it to two copies of the host, of which one has a stale tip and ignores the order. For the next act, that copy meets the dropped plan and the other avoids it. Lean proves the remaining clauses, except those on shared randomness and on jobs for acts on transparent coins (`PlanLaws.quiet_K`). Beside a clash, it excepts runs in which two acts get one txid, one random word serves two proofs, a host's one-time key is a device's secret, or a host makes a job for an act on transparent coins.
- HUSH, that no secret appears in a reply, is proved only under an assumption that is part of the claim (`hush_end`). We assume that the seed itself does not leave, and that no secret appears among the words that no hash call names, such as signature bytes, or that the device computes from the request alone.

Both losses are [played](../../code/systems/recursive-design-specification/wallet-games/) on the program itself, with real hashes and a stand-in for the KEM. The plays lower $K$ from 16,384 to 1,024, the least value that `std_run` covers.

**The model is kind to the wallet.** Signatures, proofs, the sync engine and saves to disk are ideal, and the keys are stand-ins, with KEM keys of the compiled lengths. The chain has one branch row, constant issuance from genesis and forks of at most 100 blocks. The clock is true, links to devices are authentic, and there are fewer than $2^{32}$ moves and clock steps. Seeds and labels are distinct, a shared account has fewer than $t$ malicious members, and in the bounded-depth variant only honest members are asked to sign. The user acts from a current screen, and asks for the default life or a hidden last epoch, never a later public expiry.

Above all, every block served is valid. Real hosts check no proof or signature, so invalid blocks with a proof of work can make them pay twice, as can ten valid blocks mined in private.

**ONCE is weaker than never paying twice.** It excuses or leaves out a new act beside a live plan, other accounts and hosts, and a block that arrives between the user's look at the screen and the order to pay. It also excuses lost or mixed files, and so clones, restores and rollbacks.

It assumes, moreover, that the user never repeats an act that the chain has mined. A real user can only go by the screen, and under that rule our wallet loses the game to the malicious payer of Appendix B. That payer must fund all of a payment's inputs, and show a valid fork to a wallet without its plan file. In our play the fork has 13 blocks and overtakes the chain. This is the first way of paying twice in Appendix I.

**A wallet is more than the step function.** The games drive the step through an ideal shell. A real shell, with its sync engine, provers and disk, lies outside the theorem. So does the wrapper around the step, which vetoes some payments and adds drops, waits and refusals (Appendix G). For the wrapper Lean proves only that two invariants are kept (`gate_run`), and whether the six games survive is open. Seven primitives, such as the host's hash and the KEM, are parameters in Lean. The theorem's premises on them and on the settings are proved to hold on both rows, for BLAKE3 and a stand-in for the KEM (`Standard.run_B`, `run_A`). The channel wallet has no such theorem, and loses three of the games (Appendix G).

### Aggregation lemma

Why can strangers not merge in the bounded-depth variant? The ledger would allow it. The trouble is that an operation which can always be repeated leaves no bound on depth.

**Lemma (aggregation).** (a) Merging and cutting need no new statement, since the items of the result are among those of the stamps that went in. A lift is sound, and anyone with the chain can make one, to a later anchor of the same epoch or the next (`facts_sub`, `lift_sound`, `lift_some`, `lift_valid`).

(b) Let strangers make proofs from stamps alone, each one deeper than the stamps that it verifies. Call a set of accepted stamps *closed* if such a step applies to each member and gives another member. On a nonempty closed set, no bound holds on the depth (`Merge.no_cap`).

For (b), repeat the step. Closure is hard to avoid if stamps are to hide their history. Suppose that a wallet's stamp can be rerandomized, and that the list and the anchor fix a stamp's distribution. Then the result looks like a wallet's stamp, and so it can be rerandomized in its turn.

So something must go, and the cycle gives up the bound on depth. The bounded-depth variant gives up both the strangers' step and the single distribution. Between them lie proofs with a *rank*, which must exceed the ranks of the proofs that they verify. Merging two at a time, proofs of ranks $k_i$ fit under a cap $R$ exactly if $\sum_i 2^{k_i} \le 2^R$, which is Kraft's inequality (`Merge.kraft`, `Merge.Reach.le`). A freely chosen rank shows something of how the proof was made. [A rank that is read from the list](../recursion/bounded-depth-merging.md) keeps the single distribution, but bars every move that does not raise the rank, rerandomizing included. That is Theorem 1, Corollary 2 and Theorem 6 there, and the last assumes true randomness, unproved hypotheses on the circuits and a lower bound on the chance that a maker releases.

### Theorem 7 (games)

Appendix B has thirty games for a ledger: 26 hard ones, which a design should meet, and four soft ones, whose loss it may declare. We play them on a model of each configuration. A model has the core, a host whose disk holds the chain's public words but no notes or plans, and a signer with no pages, transparent section or memo. The mask of the running total (§5) is 0, and the two halves of the nullifier hash (§13) have tags of their own. Proofs, signatures, private reads and delivery are ideal. So the results are about the core, and do not extend to the device of §7 or to the channel wallet's state.

**Theorem 7 (games).** At the specified settings, but with anchors 0 blocks deep, each game is met or lost as in the table (`LedgerRules.HostCore.table`). So the channel wallet's model meets all 26 hard games, the scanning wallet's 25, and the bounded-depth variant's 24.

| Games | Roughly | Scanning | Channel | Bounded-depth |
|-|-|-|-|-|
| `balance`, `oneSpend`, `supply`, `phantom`, `authority`, `nm`, `faithful`, `prune`, `canon` | Integrity, with a small state | Met | Met | Met |
| `key`, `once`, `graft`, `refee`, `twin` | Keys stay secret, and honest payments are not copied or altered | Met | Met | Met |
| `stateless` | The disk is only a cache | Met | Met | Met |
| `pay`, `burn`, `spend`, `receive`, `survive`, `roadblock` | Honest payments go through | Met | Met | Met |
| `reprove`, `bump`, `deleg`; `refork` (soft) | A payment can be proved again, or by a delegate | Met | Met | Met |
| `agg` | Strangers lift, merge and cut, adding few words | Met | Met | **Lost** |
| `sync`; `syncList` (soft) | After a sync, a spend needs no discarded blocks | **Lost** | Met | **Lost** |
| `order`, `delegAll` (both soft) | All proving can precede the approval, or be delegated | **Lost** | **Lost** | **Lost** |

The nine games of the first row are met for any hash, up to a listed collision, where a claw on the split key $\mathsf{ka}$ of §13 counts as one (`OwnFileObjects.games`, `OwnFileObjects.games_own`). The others are decided on free terms, with hashes as symbols. For those that are met, the proposition in section 5 of Appendix B bounds a classical attacker's success when the hash is a random oracle, given three properties of the models that we check by reading.

Each loss has a plain cause. $S$ must follow the signature, which loses `order`. A delegate gets only the *short job*, the statement and witness of $V$ less what the chain supplies, and so cannot prove $S$, which loses `delegAll`. The scanning wallet, in the bounded-depth variant too, asks no service and makes no private reads, so with an empty disk and a pruned validator it cannot prove an old note's history. And in the bounded-depth variant a stamp in the mempool keeps each payment's own proofs. The model counts these as one new word per payment, and the anchor is another, so a merge of 16 payments passes the 16 new words that `agg` allows.

No game is met for lack of a way to win it. We give the channel wallet's model one fault at a time, twenty in all, and Lean plays a run against each at the specified settings. Among the faults are a validator that forgets spent nullifiers, a relation that skips the signature, the running total or the first word of a pair, a txid without the memo, and a host that credits without reading the chain. Each of the 25 games that all three models meet is lost to some fault (`Faults.every_game`), and each of the first nine is lost whatever calls are listed (`Faults.every_classI`).

Still, a game that is met can say less than its name suggests.

- `pay` skips requests with neither an input nor a transparent coin, which are worth zero, and those with no action at all. The core refuses both kinds. Six games stop at the first replay of randomness (Appendix B).
- The model's host ignores what a service sends, so `sync` shows only that an honest service's answers would suffice.
- The wallet program keeps plans on disk. A model that does so loses `refee`, since whoever steals a plan file can prove $V$ at another fee (`Faults.lost`).
- On bytes, `deleg` and the clauses about words in `prune`, `agg` and `sync` have content only when read on a log of hash calls (section 5 of Appendix B), and any history slot meets §15. So a replacement for §13 needs a theorem of its own.

The core declares its lag, approvals that last two epochs, and a chain life of $2^{24}$ blocks, for which $K = 16{,}384$ reads are just enough. On free terms, the channel wallet's column of met games also holds for longer approvals (`OwnFileObjects.met_C`). The models read the epoch trees through a slot that equals that of §13 on bytes, field by field, although we have not shown the resulting cores equal. The games do not play a wallet's own epoch trees, the caps, the branch table, quorums, the seal, the cycle's circuits for cached history and for the service, or a lying service.

No configuration meets all thirty games, and we do not know whether any design can.

### Theorem 8 (privacy)

Privacy is stated by a *leakage*, a list of what each observer may learn. Two runs with the same leakage should look alike, in the sense of clauses (A), (B) and (C) of Appendix B: a view of one run can be matched by a view of the other, the coalition can make the same moves in both, and the matches can be counted. Appendix C sets the target $L_0$ and the wider $L_0^+$. The core misses both, for simple reasons. On restricted classes of runs it meets a larger leakage $L_K$ of its own, and on a narrower class it meets $L_0$.

We use the cores of Theorem 7's models on free terms, without disks, and with hosts that read old epochs privately. Proofs, signatures, memos, private reads and the shuffle of actions are ideal, and we do not show that the real ones can take their place. The cycle's hiding, for one, is computational and relies on a duty of the block prover (Appendix G). Released seals, replayed randomness and stolen disks are left out.

**Theorem 8(a) (losses).** The core and the three models of Theorem 7 lose clause (A) at $L_0$ and at $L_0^+$ (`Lost.target_lost`). So the core misses `Criterion` (`ViewLosses.not_criterion`, `NodeLosses.not_criterion`). At the specified settings it also loses each of the four notions of Appendix B (`TakenNotions.each_lost`).

*Proof sketch.* Reveal the host keys of two addresses. Each contains its account key, so they show whether the addresses belong to one account, which neither leakage allows. For the notions, take two plans with two actions and a fee of 0, and send each to the mempool. One spends a note. The other has no coin and no input, and makes two notes of value 0. Both balance, so the tally takes both, and they have the same shape. But the core refuses the second, for lack of a ground, and the mempool sees the refusal. ∎

So the notions are lost on a request that is worth zero, which the game `pay` skips, and case 3 below has what holds without such requests. Two more losses need no such request. On runs in which nothing is revealed, both leakages are still lost (`Cycle.pool_anchor`, `NodeLosses.at_standard`), and in the proof the mempool sees which block an anchor names. And if change is folded into the fee note, the chain tells a second output to oneself from one to another party, which loses note privacy (`Own.Standard.folded_lost`, on the cycle).

Two others are argued only. The window of an approval shows its age. And the core accepts a version that is anchored at a block and mined above a forged copy of it, which the tally of Appendix C refuses for a reason that we do not declare lax.

**The leakage $L_K$** has the entries of $L_0$, read on the core's ledger, and adds the following.

- Each version shows its epoch $e$ and its anchor, which names a block.
- The core's own refusals show, with their kind: no ground, past a capacity or a window, or a spent input.
- Whoever holds a job, a request or a plan learns $\mathsf{feemax}$, $u$, the ground's position and $`e_{\max}`$, and so the class of the approval's life. All of them but the prover of $V$ also learn the account, as do holders of a host key and malicious hosts.
- Reads show their kind, range and number.
- A note seed that is used again shows.

Padding also shows the number of groups, $\max(m, \lceil (i + m + 1)/4 \rceil)$ for $i$ inputs and $m$ payees, which the number of actions in $L_0$ does not determine. Where change is folded into the fee note, $L_K$ counts only the actions that are left, so it can show whether an output went to the change key. Appendix H lists what leaks outside the model, through memos, thresholds, mints, servers and timing.

Call a run *honest* if the coalition writes nothing and drives no device, no part is shared, accounts are paid by name, every cut keeps a payment, every lift stays within the tip's epoch, no lifted stamp holds one body at two anchors, and no sibling block regroups or reorders the same bundles. Lean's `inPool` and `Cut.keeps` have the full list of conditions. Such a run may still have forks, many stamps, new proofs of old plans, and merges and lifts that the coalition does not see.

**Theorem 8(b) (what is met).** Clauses (A), (B) and (C) hold in the following cases. Except where a case says otherwise, they hold on the cycle for every coalition, and in the bounded-depth variant for *observers of the chain*, which are shown no stamp outside a block and offer none.

1. *At $L_K$, on honest runs* (`SettingsPrivacy.honest`).
2. *At $L_0$ itself, for observers of the chain* (`SettingsPrivacy.at_target`), at the core's lag and with four of the tally's refusals declared lax. The run must be honest, with one payer per plan and change not folded, and at each step the core must agree with the tally. Block provers anchor at multiples of 16, with one block prover per release. No job or approval is handed out, no list or read of a birth epoch is served, and no payment crosses a change of epoch.
3. *At the leakage of the four notions, against malicious blocks, offers and deliveries* (`SettingsPrivacy.four`). The run must be plain in the sense of Appendix B, so it has no delegate, co-payer or retry, and reveals nothing beyond what each notion shows. Randomness must be fresh, each note seed mined once per chain and change not folded, every cut must keep an honest payment and remove no offer, and the core must refuse no honest step. No list is asked, so spend unlinkability faces only ideal private reads, and no sync service. Either every block holds at most one stamp, in which case we do not claim (C), or the coalition sees the stamps. In the second alternative strangers may also merge, lift and cut, and each such step is added to the leakage.
4. *At $L_K$ with malicious moves* (`SettingsPrivacy.active`), on the classes of runs that Lean calls `pinned`. Their main conditions are that strangers, block provers and miners of several stamps work only on stamps that an honest block holds, that the coalition has seen or that are made from such, that the coalition's offers are not sent on, merged, lifted or cut, that no part is shared, and that every cut keeps a payment. One class (`inFree`) adds conditions on the requests, the names and the blocks accepted. The other (`inLed`) also takes runs on which the core's verdicts are tested to be those that $L_K$ predicts, so on these runs it is assumed that a refusal leaks no more. A single move can leave these classes.

Nothing is proved at $L_0$ after a malicious write. Nor is there a theorem with malicious moves for the default flow, in which block provers lift stamps that the coalition has not seen.

The first two cases extend to more observers, at a larger leakage. Case 2 covers the cycle's mempool if the anchor's block is leaked (`SettingsPrivacy.block_`). Case 1 covers the bounded-depth variant's mempool, which sees each wallet proof as if it were sent alone (the last part of `SettingsPrivacy.honest`). It also covers a passive sync service, which learns what Appendix C allows for a list, and whether the real list was sent (`SettingsPrivacy.served`). The lists shown must then be on the account's own notes, with fresh decoys or none, and the result is not spend unlinkability. Case 1 further allows unpadded payments to keys that the coalition makes from its own words alone (`SettingsPrivacy.paid_`).

History is kept either in the games' own form or in the epoch trees of §13, with $`H_{\mathsf{nf}}`$ not split and the words 0 and $2^{256} - 1$ first and last in the order (`SettingsPrivacy.built`). The results on the service and on the bounded-depth variant's mempool hold only for the first. For the second, case 4 has no deliveries and always tests the core's verdicts. Cases 1 and 2 also hold for the scanning and bounded-depth models of Theorem 7 themselves, with their disks and $`H_{\mathsf{nf}}`$ split, on runs with no ask (`table_priv`). We have clause (O\*) only on a class of runs and (V) only on honest ones, so we do not claim the general target for equal distributions, `EqualLaws`.

**The classes are narrow.** We chose them and $L_K$ to fit the proofs, and each class is a test on the whole run, so that one move outside it voids the claim for every payment in the run. They are not empty. For each case, and for the service and both mempools, Lean plays two runs at the specified settings that have one leak and end with a spend, and whose last payments differ in payer, note, payees and values (`Pairs.alike`, `table_alike`). In cases 3 and 4, where the class allows deliveries, one side spends a note that the coalition paid in a forged block. All these runs stay within the first epoch. A core that posts each payment's total beside its stamp fails (A) and (C) on a class of each case (`Pairs.shown_lost`). One whose proofs cannot be lifted if they were made just after a restore fails (B) in case 1 (`Pairs.stuck_lost`).

Even the void outputs with which the wallet pads a payment (Appendix A, *Memo*) take it out of the classes. Cases 1 and 2 do carry over to padded payments of the scanning wallet and the bounded-depth variant, at the leakage of the padded payment, in honest runs that begin by showing the voids' key and have no sync request, malicious payee or refused step of a stranger (`table_lit`). This is proved on a copy of the models that renames the voids' owner, with the memo and the voids' seeds ideal. It too has such pairs of runs, for the scanning wallet (`padded_alike`). Cases 3 and 4, the results on the service and the bounded-depth variant's mempool, and the bound below are for unpadded payments only.

**From symbols to bytes.** If the hash is a random function, distinct terms are almost always distinct words, and an observer who only watches learns no more from the words than from the terms.

**Theorem 8(c) (passive observers).** Evaluate the model's terms with a random function as the hash, and $`H_{\mathsf{nf}}`$ not split. Let each seed, note seed, random word and memo word be a uniform, independent 256-bit word, and let address indices be below $2^{64}$. Take an adaptive observer that writes nothing, reads no disk, sees no stamp in the bounded-depth variant's mempool, and keeps its two lists of requests honest and equal in $L_K$. Let its hash calls have tags below 256 and at most $2^{18}$ words. Suppose that either run, whatever bytes the observer sees, has at most $N$ terms, of which at most $M$ are not constants. Both counts include seeds, random words and the observer's hash calls, and $N$ also the words of those calls. Then the observer's advantage is at most

```math
\frac{2M(N + 2^{64} + 2)}{2^{256}}.
```

*Proof sketch.* First give every term that is not a constant a uniform word of its own, and order terms by their words. On honest runs the requests alone fix the ideal execution, and they can be run under every order (`Law.any_V` and `Law.any_N`, whose premise is `twins_Q`). With epoch trees, that is every order with 0 first and $2^{256} - 1$ last (the same names in `EndedOrderLaw`, and `twQuad`). So each list of requests has a single literal leak, the one-to-one matching that section 4 of Appendix B asks for is trivial, and case 1 of (b) makes the two views equally distributed. It remains to put the random function back, which changes nothing while distinct terms have distinct words. Take a union bound, over both runs, on one of the $M$ words being equal to the word of another term or to one of $2^{64} + 2$ constants: the numbers below $2^{64}$, the word of the parameters and the largest word. Other numbers, such as the packed word that holds $\mathsf{vbal}$, occur only at fixed argument positions of a hash, where no other kind of word does (`StandardPayment.quiet_words`, `quiet_Q`). ∎

At $M = N = 2^{80}$ the bound is about $2^{-95}$. At the specified settings and with either form of history, the hypotheses are met by an observer of the cycle's mempool that sees one deposit, made to one of two payees in one of two amounts, and then calls the hash at will (`Games.live`, `Trees.live`). We have no instance with a spend. The step from this model to the code on bytes is unproved, and against active attackers the core has no bound. The real memo can be simulated, under the hypotheses of Theorem MS in Appendix G, but its composition with the core is only Conjecture MJ there.

For [a simplified ledger](recursive-pruned-ledger.md) we get further. There the memo does compose, given ideal proofs. And in [a separate game](recursive-design-end-to-end.md), model wallets that validate every block resist active attackers on the cycle's real proofs. [That argument](../zero-knowledge/recursive-privacy-liveness.md) needs an extractor like that of Theorem 5(c), a randomly drawn trapdoor constant, secure signers, PRFs and KEM, and unproved hypotheses on hiding and liveness. It gives no figure, and covers neither the wallets of Appendix A nor the bounded-depth variant.

## Appendix E. The goals, one by one

[Our goals](../../goals.md) are our reading of what Tachyon promises, together with properties that we added for wallets that can lose their files. This appendix reads the design against each. The goals on funds, pruning and merging largely survive, given extraction. The losses sort, in our judgment, under six causes.

- **Replacing curves** costs all three configurations [signing and proving in either order](../../goals.md#r6) and [short proofs](../../goals.md#r35), although neither loss is shown to be forced. It also weakens delegated proving and the small device, partly through our own choices.
- **Keeping no state** costs the scanning wallet fresh addresses, outsourced sync, scale, and finding payments without a scan. Most of this goes back to the curves too, since ML-KEM has long ciphertexts and no diversified keys.
- **Keeping state** costs the channel wallet several of the properties that we added, above all that losing its files be harmless.
- **Bounding the depth** costs merging and rerandomizing by strangers, and shows an account's threshold.
- **Our own choices** bring a note tree in every block, our own formats, one account per bundle, leaks through grounds and anchors, a service that cannot extend or merge a list alone, and the channel wallet's two-hour waits.
- **Open problems** include a wallet that never pays twice, a dependable record of payments sent, a safe way to found shared accounts, watch-only hosts and a security level.

In the tables, B is the scanning wallet, C the channel wallet and A the bounded-depth variant, and an entry covers all three unless it names some. A Lean name is a theorem given witnesses or on free terms, unless it is one of Theorem 5's. It holds up to a break of a hash among the calls that it lists and, where it reads memos, a failed decapsulation. "The rules" marks an entry that we read off Appendix A, and "computed" one whose figures come from a script linked in Appendix F or G. What we say of C's wallet rests on its rules and on a model of its reads.

### Goals read from Tachyon

| Funds and transactions | Here | Evidence |
|-|-|-|
| [No value is created](../../goals.md#r1) | Proved for the shielded and the transparent pool. From bytes it needs extraction and the other hypotheses of Theorem 5. | `Safe.bytesQuad`, `whole_lane`, `rec_chainP` |
| [No double spend](../../goals.md#r2) | A history proof of up to 16,383 reads shows absence. From bytes only named notes are covered, and on the cycle this also rests on the service's circuits. | `hQuad_once`, `Safe.bytesQuad` |
| [A spend needs ownership and approval](../../goals.md#r3) | $V$ needs $\mathsf{nk}$, and $S$ the signature. Theorem 6 omits C's memo. | `Fam.authority_seats`, `dev_words` |
| [No Faerie Gold](../../goals.md#r11) | Consensus refuses it. | `Fam.Ok.ledger`, `Safe.bytesQuad` |
| [Notes stay bound to their owners](../../goals.md#r21) | Notes and keys are bound by hashes. | On paper |
| [A stable txid](../../goals.md#r9) | Only $e$, the pairs, the fee and $`\mathsf{cm}_{\mathsf{chg}}`$ change under one txid. The wtxid names a version. | `Cx.same_id`; the rules |
| [Raising the fee after signing](../../goals.md#r8) | Up to the signed cap it needs no new approval, but a transparent fee rises only by a new one. | `whole_live` |
| [Proving again without signing again](../../goals.md#r7) | An approval outlives new proofs. In B and A it ends by default after 39 to 46 blocks, and a longer one is visible. C by default sets no expiry. | `whole_live`, `grid_inv` |
| [Quick spends, and crossing an epoch boundary](../../goals.md#r25) | Expiry apart, a version with no virtual action, anchored past block $\mathsf{lag}$, survives the end of its epoch within its branch, while its anchor stays on the chain and its inputs and $\mathsf{id}$ stay unused, although the lag costs it 511 blocks of life. In C, notes and change wait two hours before a spend without expiry. | `whole_live`, `survival` |
| [No trusted setup, and 128 bits](../../goals.md#r10) | There is no setup. Nor is there a security level, since extraction is assumed. | Theorem 5 |

| Signing and proving | Here | Evidence |
|-|-|-|
| [Either order](../../goals.md#r6) | Lost. A proof follows the approval: one proof of $S$ per group in A, and on the cycle one step for up to 16 groups, if any other members approved earlier. A delegated plan is proved wholly after it (Appendix F). | The rules |
| [Delegated proving](../../goals.md#r4) | The prover cannot spend without forging a signature. Proving $V$ needs $\mathsf{pak}$, and the prover of $S$ sees the account. Jobs leave only after the approval, and never for mints. | The game `deleg` (`HostCore.table`), `Fam.authority_seats` |
| [A small device that never proves](../../goals.md#r5) | It never proves and fits a microcontroller, but takes seconds to sign, sends 29 kB and can fall to a single fault (Appendix G). C would need firmware of its own. | Emulated |
| [Threshold custody](../../goals.md#r12) | The circuits take up to 16 signers. Founding an account is not proved safe. It rests on a backup copy and on comparisons that the members make away from their hosts, which nothing enforces (Appendix I). | `quorum_sound`, `spread_sound` |
| [Phones can prove](../../goals.md#r29) | [An Arm server core](arm-wallet-runs.md) makes the proofs and the signature in 1.6 s for new notes, and 3.3 s for ten-year-old ones (Appendix G). | Measured, not on a phone |

| Validators, merging and size | Here | Evidence |
|-|-|-|
| [Cheap validators that prune](../../goals.md#r30) | They prune, and also sort each epoch. A payment costs them about thirty hashes, eight lookups and its share of one proof's check. | The rules |
| [A window of two epochs](../../goals.md#r31) | Kept, at 4 words per payment. The order within a pair shows. | `chain_accepts` |
| [No block-wide accumulator](../../goals.md#r33) | Given up. Validators build the note tree, at five leaves per payment. | The rules |
| [Evidence that anyone can build, in flight](../../goals.md#r24) | Epoch trees are public and need no proofs, but are sorted only once the epoch closes. | `hQuad_law`, `rows_feed` |
| [Anyone can aggregate](../../goals.md#r26) | On the cycle strangers lift, merge and cut, on lists of up to 4,095 bundles, although our relay rules make little use of their work (Appendix G). In A the mempool holds sets of wallet proofs, and a stranger's seal is mined whole. | `facts_sub`, `lift_sound`, `lift_some`, `lift_valid`, the game `agg` (`HostCore.table`); the rules |
| [Stripping is free](../../goals.md#r27) | Bodies never change. | `agg_sub`, `facts_sub` |
| [Little data on chain](../../goals.md#r35) | Lost. The block proof takes 60 kB on the cycle and 85 to 152 kB in A, against 17.7 kB plus the txids for Tachyon. A body with long text takes 2.7 kB in B and A, and otherwise 2.3. In C it takes 0.9 kB, or 2.5 kB at first contact. | Computed |
| [Tens of thousands of payments per second](../../goals.md#r32) | Lost. At one group per payment, relay allows 6.7 per second, blocks hold 12 (in C, 21), and epoch trees at $D = 13$ hold 655. | Computed |
| [Capacity](../../goals.md#r34) | Relay takes 500 groups per transaction and 500 payments per stamp. The memo allows 574 groups, the wallet 22, and our firmware 14 payees. A block of A has room for two seals of 1,024 groups. | The rules |
| [Block rules](../../goals.md#r36) | They hold by the encoding, in formats of our own. A fork past 100 blocks can split the network. | The rules |

| Privacy | Here | Evidence |
|-|-|-|
| [The four notions](../../goals.md#r13) | Each is lost, and Theorem 8 has what remains. The number of groups depends on the number of payees. B also fails [our separate privacy game](../zero-knowledge/privacy-game.md), padded or not. C has no theorem, and the sizes of its posts link them. | Theorem 8; sketch |
| [Spends and outputs look alike](../../goals.md#r14) | Void outputs pad each group, and the memo has one entry per group. So a payment to many payees takes up to 4 times the groups, and their number shows. C pads its memos. | Sketch |
| [Unrevealed nullifiers look random](../../goals.md#r16) | A nullifier is BLAKE3 of a secret key and the epoch. Lean shows only that the key cannot be derived on free terms. | In part `inner_sec` |
| [Note age stays hidden](../../goals.md#r17) | The anchor follows from the expiry. Proving time shows age once it outlasts the wallet's delay of 30 s. A delegate can read how long the host takes to finish. | Sketch |
| [Released proofs are unlinkable](../../goals.md#r18) | On the cycle, hiding is computational, and covers bytes but not timing. A block prover that skips its fresh step reveals which proof it wrapped. In A the mempool passes on the bytes that it received. | On paper |
| [Privacy holds retroactively](../../goals.md#r19) | In B and A, who was paid rests on the KEM's key privacy, which we assume. In C, recorded reads rest on key-dependent Ring-LWE, at [our own parameters](../sets/pruned-epoch-nonspend.md). | Sketch |
| [Sync is blind and keyless](../../goals.md#r15) | B and A use no service. A keyless engine fetches their blocks, although its server can tell wallets apart (Appendix G). C sends lists to a service, with no proof that it learns nothing. | The rules |

| Sync and delivery | Here | Evidence |
|-|-|-|
| [Outsourced sync](../../goals.md#r23) | B and A prove all history at each spend, up to 160 years of summed age. C keeps its history proof, and the service saves a wallet that was offline at best 6 to 9% of its download. | Computed |
| [Fresh addresses](../../goals.md#r20) | In B and A, addresses share our eight KEM keys, so about 22 requests for an address reveal all eight and link the rest. C's addresses are fresh, but each post backs only so many, and the holder of an address can stop the posts with dust. | Computed |
| [Finding payments without a scan](../../goals.md#r28) | At 100 payments per second, B and A scan 20 GB per day. C reads [65 MB](../../code/wallets/file-keeping-wallet/channel_wallet_reads.out), or 159 MB with a year of unswept fee notes, and more if servers lie. Who writes its registry of handles is left open, and a false post can hide notes. | Computed |
| [The core is blind to payments](../../goals.md#r22) | Consensus leaves the memo opaque, but the device parses it. | In part `PlanOk.withMemo` |
| [No raw secret out of band](../../goals.md#r38) | The memo is on chain, under a key sent by ML-KEM. A shared account keeps its member list off chain, and that list gives viewing. | The rules |
| [Viewing and disclosure](../../goals.md#r37) | In B and A, with the gaps listed below. | `view_iff`, `opens_sound`, `tell_opens` |

### Properties that we added

These should hold even after a wallet's files are lost, copied or rolled back.

| Keys and receiving | Here | Evidence |
|-|-|-|
| [Files are only a cache](../../goals.md#r39) | In B and A a restore cures bad files, but plan files guard against paying twice, and a bad or full disk stops the host. C keeps state by design. An honest host can still pay twice, most easily after lost state (Appendix I). | `HostCore.cache`, `std_run` |
| [All keys come from the seed](../../goals.md#z1) | B and A have eight accounts, with no gap rule. A shared account also needs its member list, and C keeps counters. | `seed_back`, `wallet_has`, on stand-in keys |
| [Static viewing keys](../../goals.md#z2) | In B and A they need no list of addresses, but their holders can fake receipts. C lacks the property. | `view_iff` |
| [An address fixes its keys](../../goals.md#z3) | Openings are unique. | `Cx.scm`, `fp_binds` |
| [Unlimited unlinkable addresses](../../goals.md#z4) | As for fresh addresses above. C also needs an index and a gap rule. | The rules |
| [Watch-only hosts issue addresses](../../goals.md#z5) | That needs the full viewing key, and the wallet program has no watch-only mode. | `shw_spec`, for the device |
| [The incoming key sees receipts only](../../goals.md#z6) | Change has its own key, but transparent change can pose as a receipt (Theorem 6). Wallets spend old notes first, so a payer who plants notes can mark later spends by their number of groups. | Sketch |
| [The full viewing key sees every spend](../../goals.md#z7) | The viewer computes one value per note and epoch. | `credit_chain`, `Ok.noBurn` |
| [Nullifiers are the only conflict](../../goals.md#z11) | A note has one nullifier per epoch. | `hQuad_once`, `Ok.noRoadblock` |
| Consensus [stops Faerie Gold](../../goals.md#z12) and [supplies unique values](../../goals.md#z13) | Repeats are refused. | `Fam.Ok.ledger` |
| [Nobody can burn or block a note](../../goals.md#z14) | Kept by consensus, although a paid flood can bar a payment at the relays. In C, copied tags and dust can cost a wallet gigabytes per day. | `Ok.noBurn`, `Ok.noRoadblock`; computed |
| [A note that decrypts is spendable](../../goals.md#z15) | A spend also needs $\mathsf{nk}$ and the history, at a cost that grows with age. | `whole_seed`, for a note at most $K$ epochs old; the rules |
| [The payee recomputes the note](../../goals.md#z16) | In B and A the device also rebuilds each memo. In C a host can hide any payment. | `scan_sound`, `incoming_sound` |
| [Anchors last](../../goals.md#z17) | Paths and reads are only a cache. Under the conditions of Theorem 4(e), a version with no nearer expiry stays valid for 3 to 7 days, and then the rule on age ends it. | `PlanOk.cached`, `survival`, `version_ends` |
| [Receiving needs only keys and ledger](../../goals.md#z18) | Proved for single accounts in B and A. But hosts check no proofs and believe any block with work, so a miner with a server can fake receipts and spends. A slow host falls behind under heavy traffic. C needs its counters. | `dev_paid`, `seed_back` |
| [Reads are independent of secrets](../../goals.md#z24) | In B and A, two hosts with equal public inputs, randomness and clocks and with files neither edited nor mixed make equal requests, barring a clash, in the model of the wallet games, where proofs are ideal and work takes no time. Rescans and restarts show. C's lists go to the service. | `quiet_rowB`, `quiet_rowA` |
| [No visible reaction](../../goals.md#z25) | A payer's dust shows in the pace of a host that is running late. In C, hits drive further reads. | The rules |

| Sending | Here | Evidence |
|-|-|-|
| [Proving and signing are separate](../../goals.md#z8) | As for either order above. | The rules |
| [Authority survives replays](../../goals.md#z9) | It needs bit-exact builds of [our signer](../signing/recursive-hash-signer.md), since a second build reopens one-time keys (Appendix G). | On paper |
| [Custody is invisible](../../goals.md#z10) | The cycle hides $t$ for notes. In A the number of groups shows it, and in all three a spend of transparent coins does. | The rules |
| [Sending needs no state](../../goals.md#z19) | In B and A an address takes 1,664 bytes, and a second payment to one payee waits up to 10 blocks. C needs its channels. | `build_give`, `dev_paid`; the rules |
| [Reusing an address is harmless](../../goals.md#z20), and [the payer is anonymous](../../goals.md#z21) | In B and A, given the KEM's key privacy, and not for mints. C has neither property, and a payee links the payments on a channel. | Sketch |
| [Sent payments can be recovered](../../goals.md#z22) | In B and A the record is not optional. It misses mints and shieldings to oneself, and in the Lean program a payer's private fork can erase it (Appendix I). C has none. | `sent_all`, `sent_out` |
| [One payment can be disclosed](../../goals.md#z23) | In B and A the payer reveals three words. Proofs by payer or owner are an unproved option (Appendix H). C has no disclosure. | `tell_opens`, `DefaultFormat.opens_sound` |
| [Clones need no coordination](../../goals.md#z26) | B and A have the six wallet games, but further guards against paying twice lie outside them. Kept plans steer payments for 100 blocks past their expiry, waits hold a payment for up to 10, and a restored retry does not always conflict with the first attempt. C's clones repeat tags and addresses. | `std_run`, `HostCore.twins` |
| [One shape](../../goals.md#z27) | The number of groups, mints and long approvals show, and in C so do first contacts and posts. | The rules |
| [One approval has one effect](../../goals.md#z28) | Kept, with the fee and the pairs unsigned. But a second approval pays again, even if forged or private blocks brought it about (Appendix I). | `dev_words`, `again_once`, `Cx.same_id` |
| [Balance needs no memory](../../goals.md#z29) | Each plan has a fresh mask. | The rules; `seed_back` for a spend from the seed |
| [Expiry gives certainty](../../goals.md#z30) | In B and A a payment by default expires within 46 blocks. For 100 more, a new payment spends one of its inputs, or the wallet asks the user or waits. C by default has no expiry. In all three, a yes after dropped plans can pay twice. | `grid_inv` and `ApprovalLife.dead_ok` for the heights; the rules |
| [Defaults depend on public data](../../goals.md#z31) | Fees come in classes, and the anchor and expiry follow from the tip. Work that outlasts the release delay moves the time of sending, and two copies of a host can pick different inputs (Appendix D). A small transparent remainder goes to the fee, within the cap. In C an expiry shows. | In part `PlanLaws.quiet_K` |
| [Value moves by public routes](../../goals.md#z32) | The transparent pool's duties on identifiers, funding, counter and values are proved, with the issuance rules as given. | Appendix D, *Setting* |
| [One validity predicate](../../goals.md#z33) | One Lean function decides it for all three. Its rules on words, and the items that proofs must cover, depend on a memo only through its length and Merkle root. A faster validator can only be tested against it. | The rules; `memo_blind` |

## Appendix F. Costs

What does a payment cost? With new notes, its proofs take under a second. The heavier costs are the block proof, which a quiet chain spreads over few payments, and the scanning wallet's download.

Unless we say otherwise, a payment has two inputs, a payee and change, which fill one group. Our relay rules stop honest blocks at 500 such payments, or 6.7 per second, so figures for higher loads look past that cap.

### Time and memory

Timings here are for one warm core of [an x86 server with AVX-512 and GFNI](../../conventions.md#costs), and two runs of the same job can differ by a tenth or more. For the first column we [timed](../../code/systems/build-timings/seeded.out) [our prover for the cycle](../../code/shared/recursive-proof/), and we give more on [the timing page](build-timings.md): the 128 kB variant, AVX2 and cold starts. The second column has the bounded-depth variant's [wallet proofs](../../code/short-proofs/graded-tower-seal/proofs/wallet.out) and [seal](../../code/recursion/masked-wallet-aggregation/prototype/summary.out), measured on the same processor.

| With the scanning wallet | 81 kB variant | Bounded-depth variant |
|-|-|-|
| Proving before approval, new notes | 0.33 s | 0.15 s |
| Proving after approval | 0.33 s | 0.13 s |
| Proof uploaded | 81 kB | 158 kB |
| Checking an upload | 8 to 10 ms | 4.6 ms, or 0.6 ms in sets of eight |
| One merge | 0.7 s | No merging |
| Block proving per payment, at 10 per block | 184 ms | 109 ms |
| The same, at 75 per block | 50 ms | 31 ms |
| The same, at 910 per block | 24 ms | 16 ms |
| Block prover's memory, at 910 per block | 1.9 GB | 4.9 GB |
| Block proof, at those three loads | 60 kB | 85, 114 and 152 kB |
| Checking the block proof | 8 to 10 ms | 4 ms |

The wallet's times are for its proofs alone, and block proving leaves out the checks of uploads. On the cycle one block proof covers up to 4,095 payments, so 7,500 would take two, or 120 kB. [The page on the coding step](../short-proofs/self-verifying-proof-coding.md) compares the times of the 104, 128 and 270 kB variants.

**Old notes cost time.** The history proof has one read for each note and closed epoch, and its prover's work grows with the reads and jumps at powers of two. The first row above includes it for new notes, older notes add the difference, and the upload keeps its size. The table gives medians on model epoch trees, for the history prover within our prover for the cycle and for [a stand-alone one](../../code/sets/pruned-epoch-nonspend/), [timed](../../code/systems/recursive-design-specification/history_times.out) on another processor.

| Age of both notes | Reads | Time, in the cycle's prover | Time, alone | Memory, alone |
|-|-|-|-|-|
| New | 0 | 14 ms | 11 ms | 13 MB |
| 1 year | 206 | 58 ms | 57 ms | 22 MB |
| 10 years | 2,054 | 0.56 s | 0.57 s | 0.1 GB |
| 40 years | 8,216 | 2.7 s | 2.5 s | 0.35 GB |
| Near the cap | 16,380 | 4.0 s | 3.5 s | 0.5 GB |

The channel wallet keeps its history proof in a cache, and extends it at each sync by a short history proof and two steps (`hs` and `up` in Appendix G). It then needs one step before approval, at any age within the same cap on reads. Restored from its seed, it starts over like the scanning wallet.

**Not everything can be proved early.** A proof of $V$ made before the approval serves as long as its anchor and fee stand. A raised fee or a lost anchor needs a new $V$, though no new approval. On the cycle the step that checks the last signature verifies the proof of $V$, so it must be made again too, whereas the bounded-depth variant keeps its proof of $S$. A delegated plan is proved wholly after the approval, since no job leaves before it. The wallet program's step asks for a proof only once a plan is signed, so proving early falls to the shell around it (Appendix G). The two options of Appendix H that free the signing order leave nothing to prove afterward while the anchor and fee stand, the first of them only for a single device.

**The device takes longer than the proofs.** Checking a request and signing it [take](../../code/signing/recursive-hash-signer/device_wallet.out) 317 million cycles on an emulated Cortex-M4, or 504 million with slow flash (Appendix G, *The device's firmware*). At an assumed 64 MHz, with a margin of 12%, these come to 5.6 and 8.8 s. The reply is 29.4 kB.

**Validators have little to do for each payment.** At 910 payments per block, a payment's share of the proof's check is about 10 µs on the cycle. The ledger's rules add about thirty hashes and eight lookups, which with parsing [take](../../code/systems/build-timings/seeded.out) 17 µs. That is for one block of 500 payments on a chain of 1,000 blocks with no payments, held in memory, without the sort and the tree that close an epoch. At 12 payments per second, the two epochs of stored words fill 0.94 GB, counting the words alone, and full blocks without memos [would fill](../../code/systems/recursive-design/figures.py) 7.6 GB.

A node that also relays or mines receives and checks every upload. At 500 payments per block, it [receives](../../code/systems/recursive-design-specification/terms.py) at least 48 GB per day on the cycle, and the checks take about 60 ms of a core in each second. In the bounded-depth variant it receives 92 GB, and the checks take 31 ms, or 4 ms in sets of eight.

### Bytes, beside Tachyon's

A payment's share of the chain is its body plus its part of the block proof. Our body is the shorter, because value commitments, keys and signatures have moved inside the proof. Without a memo it takes 352 bytes, expiry included. [We count](../../code/shared/tachyon-sizes/) 947 for a merged Tachyon payment, with its txid, where both sides make three new notes (payee, change and fee note). Our block proof is the longer, at 60 kB against 17.7 kB. So with the same memo on both sides, a block needs about 70 payments before the shorter bodies pay for the longer proof.

![On-chain bytes per payment against payments per block, on logarithmic scales. Our curves start far above that of Tachyon and fall as the block proof is shared. The channel wallet's curve crosses that of Tachyon with the same memo near 70 payments per block.](figures/recursive-design-specification-2.svg)

In a busy block it is the memo that counts. The scanning wallet puts a KEM ciphertext in every payment, for a body of 2,272 bytes. The channel wallet sends one only at a first contact, so its body takes 2,464 bytes then and 896 afterward, or 4 fewer with no expiry. We assume that one payment in five is a first contact. [A script](../../code/systems/recursive-design-specification/bytes.py) computes [the totals](../../code/systems/recursive-design-specification/bytes.out) from the wire format and the sizes of the proofs.

| On-chain kB per payment, at this many per block | 1 | 10 | 75 | 500 | 910 |
|-|-|-|-|-|-|
| Scanning wallet | 62.2 | 8.3 | 3.1 | 2.4 | 2.3 |
| Bounded-depth variant | 86.8 | 10.7 | 3.8 | 2.6 | 2.4 |
| Channel wallet | 61.1 | 7.2 | 2.0 | 1.3 | 1.3 |
| Tachyon, with the channel wallet's memo | 8.0 | 3.6 | 2.0 | 1.8 | 1.8 |

Tachyon's blocks of one or two payments are counted unmerged, which is shorter: each payment keeps its own proof of 6.2 kB. The table leaves out the channel wallet's posts of its state. One post of 4.1 kB for every 30 payments adds 138 bytes to each.

The crossing point moves with the block proof. It is about 80 payments per block for the 104 kB variant, 150 for the 128 kB variant and 330 for the 270 kB variant. The 29 kB and 15 kB block proofs of Appendix H bring it down to about 20 and 3, but take [longer to make](../short-proofs/short-hash-proofs.md). A payment with one input favors Tachyon, since we pad it to a full group. That moves the crossing from 70 to about 105, or from 150 to about 220. With unequal memos there may be no crossing: the scanning wallet's body alone is longer than a Tachyon payment with the channel wallet's memo, which averages 1.8 kB.

Were the relay's cap lifted, the $2^{21}$ bytes that a block allows for bodies would hold 923 of the scanning wallet's, or 12.3 per second. A second payee or a third input takes another group, of 2,112 bytes, where a third input takes 192 in Tachyon.

All these memos use ML-KEM-1024. With ML-KEM-768 or ML-KEM-512 a ciphertext is 480 or 800 bytes shorter, and so is each of the scanning wallet's groups and each of the channel wallet's first contacts. A transparent spend takes 17 kB, for its SLH-DSA-128f signature. SLH-DSA-128s would take 7.9 kB, at a signing time that suits servers.

Over time the bytes add up as follows.

| Payments per second | 0.1 | 1 | 12 |
|-|-|-|-|
| A year of chain, with scanning wallets | 32 GB | 97 GB | 886 GB |
| The same, with channel wallets | 29 GB | 63 GB | 483 GB |
| The same, in the bounded-depth variant | 43 GB | 120 GB | 924 GB |
| Whole blocks per day, with scanning wallets | 89 MB | 265 MB | 2,425 MB |
| Of which bodies | 20 MB | 196 MB | 2,356 MB |

A scanning wallet needs the bodies. The rest is block proofs, which it needs only if it checks them. To test each block against its header it also needs the stamp digests, and the mints and transparent bytes, which the table leaves out. Malicious miners could raise the whole blocks to about 10 GB per day at most, since a valid block takes at most 8.7 MB if the issuance rules fix no more than 4,096 outputs of the coinbase.

## Appendix G. Modules

This appendix takes the design's parts one at a time. It says how each works, what it rests on, what it costs and where it stops.

### The cycle's circuits

The cycle has to verify its own proofs, and one part of verification is far too large for that. A verifier must evaluate the matrices that describe the circuit, which is about as much work as running the circuit. So a *step* of the recursion does not evaluate them. For each *child*, a proof that it verifies, the step takes the two values that it needs as claims, and checks everything else. It then *folds* these claims and those that the children inherited into a single claim, by a sumcheck. Whoever checks the last proof evaluates the matrices once, outside any circuit. If the folds are sound, that settles every claim in the tree.

Deferring this evaluation is the idea of [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021). [Our proof format](../recursion/self-verifying-proof-format.md) does it with BLAKE3 and Reed–Solomon codes. Sixteen circuits share that format, and together they prove the statement of Check (Appendix A, *The cycle, and either order*).

| Circuit | Children | What it proves or does |
|-|-|-|
| `pay` | 0 | $V$, with its history proof of 16,384 rows |
| `val` | 1 | $V$, from a *cache*, a kept proof of history |
| `null` | 0 | Two signature checks |
| `sgx` | 1 | One more signature check, at an unused seat |
| `rl` | 1 | The last signature check, and $S$ for up to 16 groups. It also lifts, and picks two subtrees of its child's statement. |
| `mg` | 2 | Lifts two proofs and joins them |
| `mv` | 1 | Lifts a proof and edits its list of bundles, 896 words at a time |
| `wr` | 64 | Joins 64 proofs |
| `wc` | 8 | Combines those joins, and lists up to 1,024 bundles |
| `dn`, `imp` | 1 each | Wrap the result twice, back to the mergeable shape |
| `hs`, `hv` | 0 | Start a cache, from the wallet's history proof or a sync service's |
| `up` | 2 | Joins two caches |
| `bd` | 1 | Ties a service's bare nullifiers to the wallet's key |
| `seal` | 1 | Wraps a proof of `rl` or `mv` as the block proof |

The circuits `wr`, `wc` and `dn` are *wide*: they lay out a compression differently, and their proofs are larger and are never sent. These three and `seal` are unmasked. Despite its name, `seal` is not the seal of the bounded-depth variant.

A mergeable proof comes from `rl` if it covers one bundle, and otherwise from `mv`. It takes [80,864 bytes](../../code/recursion/self-verifying-proof-format/levels.out) and a block proof takes 59,840, for up to 4,095 bundles. [The page on the relations](../recursion/self-verifying-proof-relations.md) states each circuit in full, [our code](../../code/shared/recursive-proof/) builds and proves them, and Appendix F has the times.

**Paying.** A bundle of $c$ groups takes $2c$ steps, or $3c$ past 16 groups. A shared account with threshold $t \le 16$ adds $\max(2, t - 1)$ steps. Its members can approve in any order, and the host can prove each signature as it arrives. For up to 16 groups, only one step then follows the last approval. If the approvals all come together, $\max(3, t)$ steps follow.

**Merging.** A merge takes [two steps](../../code/shared/recursive-proof/routes.out), and a cut one or two. Once a list passes 896 words, both can take more, since one step of `mv` reaches no further back. The wide circuits are what make a full block affordable. Merging in pairs costs each payment two steps or more, whereas a wide step verifies 64 proofs at once, and the few steps that close the block are shared by all its payments. A block of 10 payments gains little from this, and a full one a great deal.

**What it rests on.** We assume that every proof in a tree can be extracted, that the folds are sound and that the descent ends, as in the assumption of Theorem 5(c). The error of each round rests on the coding bounds of Appendix A, *Parameters*.

The scanning wallet needs only eleven of the circuits. The other five, `val`, `hs`, `hv`, `up` and `bd`, serve the channel wallet's cache and sync service, but an attacker may run them too, so everyone's supply integrity rests on them. Lean proves that they compose safely with the ledger (`bytes_HA`), on a test network from genesis. It takes as given a derivation for each stamp, a log of hash calls on which the history and service proofs extract, and transparent ids that never recur. The ledger is then safe, or the derivations show a collision, a zero output or a preimage of the trapdoor's constant.

**What it hides.** A mergeable proof should show its list and anchor, and nothing of the merges, cuts and lifts that led there. Corollary 10 of [our analysis of one step](../zero-knowledge/proof-cycle-node-hiding.md) proves this for any hash, if the prover has true randomness, its inputs were checked and no inner step fails. It also assumes three properties of the circuits and provers. For our files these are checked mechanically where they concern the masks, the fold and the header, and are otherwise tested. Zero knowledge needs the trapdoor's constant to be drawn at random, and the ledger's privacy needs further hypotheses.

A prover expands its randomness from a seed, so its hiding is computational, and we have no figure for it. If the random generator sticks, equal inputs give equal proofs. Running time is not hidden, so a prover process should serve only parties who trust one another.

The block proof is unmasked, and whoever holds its child can recognize that child in it. So a block prover must first take a fresh masked step, and release only the wrap. Consensus cannot make it do so.

**Duties.** Software around the cycle must keep these rules.

- Test a stamp's order and proof on receipt, or one stranger can stall a merge.
- Never take a local fault for a verdict on a proof.
- Lift no higher than the block provers' anchor (Appendix A, *Wallet and policy*).
- Delay releases, and give strangers only mergeable proofs and block proofs. The other circuits' proofs, the cache and the prover's raw output show how they were made.
- Keep mergeable proofs until no reorganization can undo their block, since a block proof cannot be merged again.

Each network needs a circuit digest of its own. The history prover can abort, although [rarely](honest-prover-completeness.md), and then tries again under another salt.

### The cycle's verifier in Lean

Theorem 5(c) leads from the bytes of accepted blocks to the ledger's safety. Here we open it up, to show which links Lean checks and which it takes as given. A *table* is an assignment to a circuit's wires. All four results below take as a hypothesis the mechanical check of the 16 circuit files, which runs as compiled code, and section 8 of [the proof format](../recursion/self-verifying-proof-format.md) has more on them.

1. **A step verifies its children** (`Gt.reads`, `Gt.frames`). Take a table that meets a step's constraints and whose header names the circuit key. It contains, for each child, a run that Lean's verifier accepts up to the two claims. It contains an accepting run of the fold's verifier, and the checks on the children's circuit identifiers, circuit key and ranks. And either its statement is the one that the circuit computed, or it holds a simulation trapdoor.
2. **Given extraction, accepted blocks are safe** (`rec_chainP`). This is Theorem 5(c) itself: blocks that Lean's checker accepts from genesis, with constant issuance, satisfy Theorem 5(b) or yield a collision, a zero output or a preimage. In the same way, an accepted mergeable proof has a valid derivation (`poolS`).
3. **One step extracts** (`Gt.good`). If the cipher inside BLAKE3 is ideal, one proof and its fold yield a table, except with a bounded probability. Lean's bound is crude, and becomes vacuous at about $2^{122}$ classical queries.
4. **Commitments come first** (`Gt.first`). The statement and the first Merkle root are hashed before the challenges that test them, and they fix a list of candidate tables. For the real hash this needs a list of calls in which no new digest appears in its own input or an earlier one. The same holds for a fold (`first_fold`), on a list with no collision in which no digest equals the circuit key.

The fourth result bears on the attack of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) (Condition 1 of Theorem 5(c)). Every BLAKE3 wire is a sum of committed bits, in the history and service proofs too, although their Keccak rounds are uncommitted. Even where it applies, the result describes structure, and is no proof that the attack is ruled out.

**The assumption** of Theorem 5(c) is that an efficient extractor supplies the list of real hash calls from which result 2 starts. Result 3 cannot supply it, being about an ideal cipher, and to expect the same of the real hash is the random-oracle heuristic. So the two results are never composed, and no probability is bounded across steps.

Result 2 has the scope given under Theorem 5. It also says nothing of completeness, since a circuit with the constraint $1 = 0$ would pass the check.

**Runs.** The mechanical check of result 2 (`mixAll`) tests the circuit files and the table of branches. Trusting Lean's compiler, the hypotheses of `rec_chainP` [hold jointly](../../code/systems/recursive-machine-checks/instance.out) on a chain of 4,622 blocks from genesis (`chain_met`). Its five stamps use all sixteen circuits at the specified settings, and four of their seven payments spend notes from a closed epoch. The same run finds no collision or preimage among the shielded pool's listed calls, so the 13 notes that it names are safe, barring a collision or a zero of SHA-256 among the transparent pool's calls (`chain_safe`). The run has three gaps. Because the list of calls comes from the honest provers' own tables, no extractor is tested. Since it starts from block proofs, `poolS` is not tested. Lastly, with no device's run listed, the hypotheses on devices are untested, and a spend of a named note counts as authorized if the tables verify enough signatures on it.

**The 104 kB variant** has the same theorem with the same limits (section 6 of [the page on the coding step](../short-proofs/self-verifying-proof-coding.md)), and with the further limits in Appendix H. Proposition B of that page carries the results on hiding over to it, on paper and assuming the three properties of *What it hides* for its own circuits and provers, but those on twins do not cover it. The theorem holds for the 128 kB variant too (Appendix H), where [the same run passes](../../code/systems/recursive-machine-checks/instance-cube-root.out).

**Twins** give up succinctness to prove extraction in an ideal model (Condition 2 of Theorem 5(c)). In [Lean](../../lean/recursion/proof-cycle-twins/), a circuit's twin leaves the outputs of the proof system's hash as free words. They are checked outside the circuit, against one random function, either by a program that reads the log of queries (`endJudge`) or by a verifier who is handed every table (`Gt.visits`). Both ways lie outside the recipe of [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646), so their conjecture, that the real circuits are no easier to attack than their twins, does not apply.

Assume that a mechanical check accepts 16 such twins. Lean then proves extraction at any depth, except with a bounded probability, provided that every hash call a table lists is true and was queried (`endCode`, `endGates`, `endJudge`). Assuming a further check, it reaches the ledger's safety on one branch of a test network, up to forgeries and hash breaks (`endLedger`). It does not bound those, so by itself this rules out no chain. Run as compiled code, both checks [accept twins](../../code/recursion/proof-cycle-twins-census/twin_files.out) made from our circuit files.

This is evidence about [the twins](../recursion/proof-cycle-twins.md) (section 10 there), and it is not composed with result 2. No conjecture that we state covers the passage from these twins to the real circuits, and the trapdoor and the extractor's time are left out.

### Phones

Could a phone make these proofs? The prover [runs on 64-bit Arm](arm-wallet-runs.md), using instructions available on phones. On one core of an Arm server, the proofs and the signature need 1.6 s for new notes and 3.3 s for ten-year-old ones, in about 0.2 GB of memory. Eight cores need roughly a third of that time.

The proofs are not the whole of a wallet's work. The times exclude the wallet program, fetching the reads, storage and upload. And a scanning wallet downloads every body, which at one payment per second is 196 MB per day however fast the phone.

### The channel wallet's costs and faults

The channel wallet trades the scan for state. A payer's first payment to an address carries a KEM ciphertext and opens a *channel*, a key that the two then share. Each later payment bears a tag derived from that key and a counter, so the payee knows which tags to ask for by private reads. From time to time the wallet *posts* an encrypted copy of its state on chain. Appendix A, *The channel wallet*, has the rules. It runs under the scanning wallet's consensus, but would need firmware of its own.

The gain is in the download. We [compute](../../code/wallets/file-keeping-wallet/channel_wallet_reads.py) it for a wallet with 30 channels and 12 notes that syncs three times a day, leaving out the reads for sending and for transparent coins.

| MB per day, at this many payments per second | 1 | 12 | 100 |
|-|-|-|-|
| Channel wallet | 11 | 20 | 65 |
| Without padding its reads | 7 | 12 | 44 |
| With 73 channels | 16 | 25 | 75 |
| With a year's fee notes left unswept | 39 | 56 | 159 |
| Scanning wallet, [bodies alone](../../code/systems/recursive-design-specification/bytes.out) | 196 | 2,356 | About 20,000 |

An attacker can take the gain away, since nothing caps a session. On the same model, blocks full of junk cost each wallet 0.8 GB per day, and attacks on one wallet cost it more. Seventeen copies of an address's first tag per sync make it fetch the table of repeats in the clear, at [3, 34 or 283 MB per day](../../code/systems/recursive-design-specification/channel_costs.py) for the three loads, and 15 GB if repeats fill the blocks. One block has room for nearly 9,000 notes of *dust*, payments of negligible value. If they share a channel, the wallet finds them two in a round, which [costs it](../../code/systems/payment-layer-costs/) 4 to 11 GB over the same range of loads, and then 0.9 to 3.2 GB per day until they are swept.

**Little is proved.** Lean has a simplified model of one channel whose sender keeps its files, under forks of bounded depth. There no act and no nonzero counter value of the channel is mined twice (`run_once`), and what the wallet calls paid or dead stays so (`run_shown`). We conjecture that the first of these holds on the full model too, given true lookup tables and up to collisions and forgeries.

Under the same conditions we conjecture that what the device approves appears in the tables, and that change can be found from a known input. We also conjecture that a scan of the bodies under all $2^{20}$ address keys finds every approved payment whose channel's opening is mined. The full scan of Appendix A is narrower, since it reads the tables and tries only the addresses up to the wallet's counter and gap. The tables hold one repeat of a tag for each bundle, so it can also miss a payment in which a malicious payer repeats a tag.

There is no theorem for the reading session, or for recovery, liveness or privacy. Three games of Appendix B are lost. TOLD, that the wallet's history is true, is lost because a post records nothing of the payments sent. QUIET, that its behavior leaks nothing more than is allowed, is lost because what it finds drives further reads. And LOSS is lost to a malicious host: the device cannot test the counter, the channel's salt or the post, so a host can send a payment under a tag that the payee will not ask for.

**What goes wrong** depends on the state of its files. Appendix I adds three more cases.

- *With its files intact,* it is slow. Unless a payment has an expiry, which shows, it spends only final notes, so receipts and change wait 100 blocks, or 2.1 hours. A second payment to a payee needs an anchor that covers the first contact. Even with another final note at hand, it waits 8 to 15 blocks after that contact is mined, or 100 if it is delegated. Each later one needs an anchor that covers all earlier payments but the last, and these must be final if it is delegated. Unmined or dropped plans make the wallet ask before later acts, and a yes on a corrected payment can pay twice.
- *It needs upkeep.* Each payment leaves a fee note to sweep. Each post takes a note, an approval and a fee, and backs 64 addresses. A post holds at most $2^{14}$ words, so at three words per note it fits fewer than 5,500 notes, and a block of dust overflows it. A shared account can have only one host.
- *After a restore, rollback or clone,* tags and addresses repeat, the history is gone, and a full scan can be forced. An undated approval lasts until one of its inputs is spent or the branch changes, so a retry on other notes can pay twice.
- *After a false post,* which any holder of the viewing key can make, notes hide until a full scan and addresses run out. After a fork more than 100 blocks deep, later payments on a channel can hide for good.

**What it leaks.** The chain shows which payments are first contacts, and whoever holds an address can find its first payment. The payee, or any holder of a channel's key, can link that channel's payments. Tags repeat after a retry, a clone or stale state, and a counter value that is reused after a canceled payment links two bundles. Posts are recognizable, requests for addresses can time them, and dust sets their size, which links addresses. The wallet spends its oldest note first, to curb paying twice, so a payer can plant notes that mark its later payments.

Servers see the times and epochs of syncs, and the counts of reads and their size classes. They see when a sync needs further rounds of reads, which an attacker can force. They also see reads of the address registry, the ages of notes after a restore, and the wallet's transparent activity. Three copies of a first tag need more reads than a padded round has, which is two in our model, and so identify a session. Whoever steals a host can read its later addresses and payments.

The tables' digests are off chain, so the wallet has to compare two servers. One liar can spoil any session in which it takes part, and the wallet cannot tell which of the two lied. Two liars can hide entries unnoticed, show spent notes as live and, through a rescan, get an act paid twice.

**The sync service** proves absence for a wallet that has been asleep, for up to eight notes per epoch. Reads of absence are a small part of what a wallet downloads after a long sleep, so [we compute](../../code/systems/recursive-design-specification/channel_costs.py) that the service saves at best 6 to 9% of those bytes. It cannot extend or merge its lists.

We have no proof that the service learns nothing. If it refuses, lies or stays silent, or if the wallet has a mint or a ninth note, the wallet must do its own reads, and that shows. Together with a lying server, the service can identify spends. A wallet that uses it waits up to 12 blocks before sending, and keeps keys on disk.

### The eight-key memo

The eight-key memo (Appendix A, *Memo*) is the scanning wallet's payment protocol, and its users keep no state. From the seed and the chain, a wallet recovers its receipts, its change, its mints and the payments that it sent. A memo has one *entry* for each group, with fillers where there is no payee, so its shape shows only the number of groups.

**The idea.** With a KEM key for each address, a wallet would have to try every entry under every address that it had ever issued. So an account has only $g = 8$ ML-KEM-1024 keys, and each address $(j, \mathsf{pk}, \tau, \mathsf{ek})$ takes one of them as its $\mathsf{ek}$. The payer encapsulates to $\mathsf{ek}$ and hashes the shared secret to a key $k$. This masks the index $j$, the note's position in the bundle, $\mathsf{pk}$ and a word $r$. In turn $r$ unmasks the value and text, and keys the note's seed. The payer can recover $k$ with its outgoing viewing key $\mathsf{ovk}$.

Sharing keys has a consequence: a sender who holds one address can also encrypt to every other address on the same $\mathsf{ek}$. The *address tag* $\tau$ closes that gap. It is a PRF of $(j, \mathsf{pk})$ under the incoming viewing key $\mathsf{ik}$, and it enters the note's seed through the hash $\mathsf{hr}$ of the address. A sender without $\mathsf{ik}$ therefore cannot make an accepted entry for an address whose $\tau$ and $\mathsf{hr}$ it lacks. Nor can it show a viewer who has only $\mathsf{ik}$, and so cannot test $\mathsf{pk}$, a payment to someone else's $\mathsf{pk}$. The fingerprint $\mathsf{fp}$ could not do this job, since the device prints it. Proposition (address tag) and hop 7 of Theorem MS, below, make this precise.

By test [109], readers refuse a ciphertext that does not re-encrypt. That allows a [fast scan](../delivery/trial-decapsulation.md), which decrypts under every key, picks the one whose result unmasks a well-formed index and position, and re-encrypts for that key alone.

**What it rests on.** We need ML-KEM-1024 to be IND-CCA secure, weakly key-private and weakly robust, and we take SHA-3 as ideal and our keyed hashes as PRFs. [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708) met barriers in proving Kyber anonymous, and [Maram and Xagawa](https://eprint.iacr.org/2022/1696) then proved it in a post-quantum setting. ML-KEM derives its key differently, and Appendix D of [the standard-parts design](standard-parts-design.md) lists what is proved of it. For honest keys and randomness, FIPS 203 puts the failure rate $\delta$ at $2^{-174.8}$, a heuristic estimate ([Barbosa et al.](https://eprint.iacr.org/2025/1562)). The memo also needs correct decapsulation when a host chooses the randomness, and under the keys of shared accounts. That average does not cover these cases, so we assume them.

A payer's privacy against a malicious payee needs one more assumption, that ciphertexts do not repeat under any key that a host accepts. It holds for ML-KEM-1024 if the PRF that draws its noise is ideal (*Memo simulation*, below), and a change to one mask would remove it for any KEM (Appendix H, *Parameters fixed at genesis*). Finally, users must keep the duties of Appendix A, and the branch table may only grow.

**What Lean proves.** These results treat the KEM abstractly, with the $\mathsf{cc}$ option off. They hold up to hash breaks, failed decapsulations, and lost or forged keys and device tags.

- *An approved payment pays what was meant* (`dev_words`, `dev_paid`, Theorem 6). The payer and the true payee find it from their keys, the chain and the branch table, by trying every key in full. This is given witnesses, and from bytes it needs the hypotheses of Theorem 5(c) or 5(d). Payments with a transparent section are treated within the wallet games, for one branch row and ideal proofs (`page_spec`, `sent_spec`, `loss_end`, `told_end`).
- *An honest payment gets signed* (`build_release`, `wide_release`). If the core builds a plan for a whole bundle within Theorem 6's limits on the deadline and on own outputs, then its pages pass the test of a user who means it, at any threshold that the branch allows. If the plan spends a note, has no transparent section and meets the test's clauses on an input's name and on the value of the inputs, $t \le r$ and the either-order option is off, the device sends the signature (`build_give`).
- *The seed is enough* under the hypotheses of Theorem 4(d). The device reissues the account's enrollment and viewing key, and signs a sweep of any one note that the scan then finds and the wallet credits. That the prover then produces a proof is assumed.
- *The fast scan is faithful* (`creditH_eq`). It credits nothing that the full scan would not. For an account among those scanned, it misses a payment only if two keys pass its first test on some entry of the chain. Outside Lean, Theorem 1 of [the page on the fast scan](../delivery/trial-decapsulation.md) bounds that by about $2^{-60}$ at $2^{64}$ classical queries to ideal hashes. Its bound for quantum queries reaches 1 at $2^{60.7}$.

Privacy is proved on paper. Theorem MS, below, simulates the memos in a restricted game, and its composition with the core is Conjecture MJ. Neither covers what provers, members of a shared account or clones can see. [The pruned ledger](recursive-pruned-ledger.md) and [its privacy proof](../zero-knowledge/recursive-privacy-liveness.md) treat memos on a simplified ledger.

**Costs.** The memo is specified with ML-KEM-1024, and we [compute](../../code/systems/recursive-design-specification/bytes.py) the sizes for the other two sets as well. Those would need a new memo version, with separate lengths for key and ciphertext.

| Bytes | ML-KEM-1024 | ML-KEM-768 | ML-KEM-512 |
|-|-|-|-|
| Address | 1,664 | 1,280 | 896 |
| Body, with the default 64 bytes of text | 2,272 | 1,792 | 1,472 |
| Body, with 512 bytes of text | 2,720 | 2,240 | 1,920 |

Each payee needs an entry and so a group, which makes a large payout take up to four times the groups that its actions would fill. For each payee the device repeats one encapsulation, which is small beside the signature.

A wallet scans all eight of its single accounts, which makes 64 keys. [Our code for the fast scan](../../code/delivery/trial-decapsulation/) [takes](../../code/delivery/trial-decapsulation/timing.out) 6.7 µs per entry for one account and 27 µs for all eight, on a server core with AVX2 (section 5 of [its page](../delivery/trial-decapsulation.md)). A year of chain at one payment per second then takes 14 minutes. The fast scan does nothing for the download, which is 72 GB of bodies for that year, and 20 GB per day at 100 payments per second.

ML-KEM expands a matrix from the public key by rejection sampling, in a time that depends on the key ([Arriaga, Barbosa and Jarecki](https://eprint.iacr.org/2025/1399)). The memo hides which public key is in use, so our rules require a sampler that does fixed work. Its four blocks of SHAKE128 fall short for one polynomial with probability $2^{-105}$, if the output is uniform.

**What it gives up,** beside long bodies and a scan that grows with the chain's traffic:

- *Addresses can be linked,* because we share keys among them. Two addresses of an account have the same key with probability $1/g$, and about 22 addresses reveal all eight keys. Raising $g$ only puts this off. With 256 keys it takes about 1,568 addresses, and the fast scan slows to 97 µs for one account.
- *Viewing keys can write.* Holders of $\mathsf{ik}$ can fake receipts to one another, and holders of $\mathsf{ovk}$ can plant payments in the list of those sent. Wallets refuse the first and hide the second. But the rule that hides them also hides a real payment if a payer's fork removes the memo of its input, and then a retry pays twice. The further rule of Appendix A, which lists such a payment by its change record, lies outside the Lean program, and lets holders of the full viewing key plant payments again.
- *Viewing keys see too little and too much.* Neither $\mathsf{ik}$ nor $\mathsf{ovk}$ finds mints. Disclosing a payment, or $\mathsf{ovk}$, hands over the payees' addresses.
- *Keys belong to a memo version.* A memo version once listed must be scanned forever, and retiring one invalidates its addresses.
- *Some proving cannot be delegated.* The prover of $V$ can link two plans for one shielding and, given one mint, all spends of that mint's address.
- *Sizes and pace show.* The number of groups can reveal a threshold above the number of signature checks in a group, and is not fixed by the number of real actions. A payer who floods an address can make its scan fall behind.

#### Memo simulation

What can an active attacker learn from the default memo? Theorem MS answers with a simulator, which does the memo's work from a stated leak. The attacker must say, when each secret is made, whether it will be revealed. The theorem is about the memo alone. The core runs with real keys and proofs in both games, and what it reveals is left to the next section.

Recall the shape of an entry (Appendix A, *Memo*). Its ciphertext carries a key $K$, which is hashed to $k$. Words 0, 1 and 3 are masked under $k$. Word 1 holds a word $r$, which in turn masks the *box* with the value and the text. Words 2 and 4 are masked under the payer's outgoing key $\mathsf{ovk}$, and word 2 holds $k$.

So there are two ways in: the payer's, through $\mathsf{ovk}$, and the payee's, through a KEM key derived from its incoming key $\mathsf{ik}$. For an entry whose secrets all stay hidden, the proof closes the first way and then the second. Nothing then reveals $k$, so nothing reveals $r$, and the entry has become uniform words beside a ciphertext to a fresh key. The rest is bookkeeping, for an attacker who learns some secrets, writes entries of its own and sees whether wallets accept them.

**Notation.** Objects and bracketed tests are those of *Memo*. Here $p = 2^{-256}$, a note's position in its body is $\pi$, and the letters $n, u, G, R, N$ are local. An *account* is a view root $\mathsf{vr}$ with all the keys $\mathsf{avk}$ over it, which are enrolled together.

We write $F_s$ for $H$ keyed by the secret word $s$, wherever a word of that kind stands among the inputs. $\mathsf{PRF}$ is the advantage against $F$ under one key. The advantage under all keys of one kind at once, for the worst kind, is $`\mu^*`$, which is at most their number times $\mathsf{PRF}$. Both are taken at the running time of the game, with its provers and scans.

A ciphertext is *valid* under a key if it re-encrypts. Otherwise decapsulation returns $J(z_J, \mathsf{ct})$, where $z_J$ is the key's rejection seed. As in Section 2 of [trial decapsulation](../delivery/trial-decapsulation.md), the *explicit reader* ER is Scan, with [109] refusing invalid ciphertexts. The *implicit reader* IR omits [109], and uses whichever key decapsulation returns.

**Assumptions on the KEM.** Encapsulation randomness, $K$ and the values of $J$ are whole words, only $J$ reads $z_J$, and $\mathsf{par}$ fixes all lengths. Keys from KeyGen pass the key test of [88] and [106], and Encaps answers on them. The notions of the first two items below are those of [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708), with advantages taken as in [the pruned ledger's game with memos](recursive-pruned-ledger.md).

- *Correctness and weak robustness.* Let keys and ciphertexts be made from uniform randomness. A ciphertext is invalid under its key, or gives the wrong $K$, with probability at most $\delta$. It is valid under another such key with probability at most $\varepsilon_x$.
- *Secrecy and key privacy.* The IND-CCA advantage is $`\varepsilon_{\mathsf{ind}}`$, and the weak ANO-CCA advantage is $`\varepsilon_{\mathsf{ano}}`$. The PRF advantage against $J$, under all $z_J$ at once, is $\mu_J$.
- *Spread.* Under every key that hosts accept, even a malicious one, uniform randomness gives any one ciphertext with probability at most $\varepsilon_s$. This assumption is our own, since their notion of spread covers only the keys that KeyGen can output.

For ML-KEM-1024, spread holds with $\varepsilon_s = 2^{-255}$ under all keys at once, if the PRF that draws the noise is a random function independent of the matrix, outside an event of probability $2^{-366}$ over that function. Indeed, under any matrix seed at most two values of the inner encryption's randomness give one first part of a ciphertext (Section 2 of [trial decapsulation](../delivery/trial-decapsulation.md)). For each of them at most one message gives the second part, since a changed bit moves a coefficient by 1,665 modulo 3,329, and compression to 5 bits [merges](../../code/systems/recursive-design-specification/terms.py) at most 105 consecutive residues. So at most two messages give any one ciphertext.

**The real game.** The attacker $\mathcal{A}$ plays the machine of Appendix B on bytes, with real signers, provers and validators. Its moves are to enroll, issue an address, plan, approve, prove, send, mine, forge a block, credit and reveal. Wallets scan only accepted chains. $\mathcal{A}$ sees verdicts, released bytes and what is revealed, but no timing or trace. Moves refer to honest addresses by name. An address string that $\mathcal{A}$ writes means an honest address if it equals a held one (defined below), and is otherwise *foreign*.

The game leaves out delegated proving, sync services, disks, clones and shared accounts with a malicious member. It has three more restrictions.

- The device seeds $\mathsf{sd}$ (the $\mathsf{seed}'$ of §7) and all fresh words $z$ are uniform, and no $z$ is replayed. Token keys come from another child of the seed, which we take to be independent of $\mathsf{sd}$.
- A bundle has one range, fewer than $2^{12}$ actions and no $\mathsf{cc}$ words (Appendix A, *The cycle, and either order*). Its threshold is at most the number of signature checks in a group. A branch row lists one memo version.
- An honest plan has no transparent input, and is released in one version. Honest accounts show no mint address. Hosts accept only strings whose index $j$ has the plan's memo version, and texts of that format's length.

**Declarations.** When a key, index, plan, note or entry is made, at its *birth*, $\mathcal{A}$ declares what of it will be *shown*, and gets that at once. A move is refused if it would show more of an object than was declared at the object's birth, even through a later one, as a note or a request shows the $\mathsf{pk}$ of an index. It may ask for the following.

- The keys $\mathsf{sd}, \mathsf{sk}, \mathsf{avk}, \mathsf{vr}, \mathsf{hk}, \mathsf{ik}, \mathsf{ovk}$.
- Of an index: $j, \beta, \mathsf{nk}, \mathsf{ak}, \mathsf{pk}, \tau, \mathsf{hr}, \mathsf{fp}$ and the string. For a public $j$ under an open $\mathsf{ik}$, also the words $z$ and $y$ from which it was issued.
- Of a plan: $z$, and the *padded request* (whose outputs are the change, the payees and the voids) with all the words in it.
- Of a note: $\mathsf{pk}, v, \psi, \mathsf{rcm}, \kappa$ and the seed. Of an entry: $r$ and the encapsulation randomness.

A word is *known* if it is shown, or follows from shown words by the rules of Appendix A. The declarations then sort everything by how much of it is exposed.

- A key is *open* if it is shown or derived from open keys alone, and otherwise *closed*. Each of $\mathsf{ik}$, $\mathsf{ovk}$ and the change key $\mathsf{chg}$ is declared for all memo versions at once, and $\mathsf{chg}$ opens only with $\mathsf{vr}$. An account with a closed $\mathsf{ovk}$ or $\mathsf{chg}$ has honest devices, which only its honest host asks for approvals. A malicious host requests approvals only for accounts whose $\mathsf{vr}$ is open.
- A plan is *closed* if its $z$ or $\mathsf{hk}$ is. An open plan shows its request.
- An entry is *open* if its string is foreign, or if the payer's $\mathsf{ovk}$, the entry's randomness or, for a public $j$, the payee's $\mathsf{ik}$ is known. Otherwise it is *told* if $r$ is known, as it always is in an open plan, and *shut* if not.
- The ciphertexts of shut and told entries, and of the fillers of closed plans, are *made*. These are the ones that the simulator fakes.
- A void is *shut* if its plan is closed and none of its $\mathsf{pk}$, seed and $\mathsf{rcm}$ is shown.

Addresses need the most care. With an index $j$ are born its *pairs* $`(j, \mathsf{pk}_j)`$, one for each $\mathsf{avk}$. The *class* of a public $j$ is the number of the KEM key that it uses. A $`\mathsf{pk}_j`$ is *seen* if it is shown, or if the $\beta$, $\mathsf{nk}$ or $\mathsf{ak}$ of $j$ is. An index is *computable* if it is shown, or if it is the change index $j'$ of an open plan or an open $\mathsf{vr}$. So is a public index under an open $\mathsf{ik}$ whose $y$ is 0, shown or made from a shown $z$.

Roughly, a pair is *held* if $\mathcal{A}$ may know enough to pay it. Precisely, it is held, from birth, in any of four cases.

1. Its string, $\tau$ or $\mathsf{hr}$ is shown.
2. $\mathcal{A}$ declares it held. An open or told entry to the honest string of an unheld pair is refused.
3. $\mathsf{ik}$ is open, and either $\mathsf{fp}$ is shown, or $j$ is computable and one of its $\mathsf{pk}$ is seen.
4. $\mathsf{ovk}$ is open, and $j$ is inner and computable.

If $j$ is inner, or $\mathsf{ik}$ or $\mathsf{ovk}$ is open, then holding one pair of $j$ holds them all. An index is held if one of its pairs is.

**The stop.** A *version* of a plan is a body that has the plan's approved txid and effecting data and, in place, the plan's tachygrams and $`\mathsf{cm}_{\mathsf{chg}}`$ at the body's epoch and fee. *Stray* is the event that a word of a plan with closed $\mathsf{vr}$ turns up elsewhere. That is, one of its descriptors, or the $\mathsf{cm}$ of one of its outputs, is a descriptor, a tachygram or the $`\mathsf{cm}_{\mathsf{chg}}`$ of a body that is no version of that plan, in an accepted block of any date. Both games end at Stray, before any wallet reads on, and $\mathcal{A}$ then outputs its bit.

**The leak.** The simulator sees what $\mathcal{A}$ is shown, the bytes that $\mathcal{A}$ writes, the released bytes and the blocks scanned. It also gets the leak $L_M$, which holds the declarations that show something, and these facts.

| Of | $L_M$ holds |
|-|-|
| Every plan | Its memo version, its number of groups $c$, and whether it is open. Under an open $\mathsf{ovk}$, its account. |
| An open plan | Its account, $\mathsf{avk}$, branch, the epoch $x$ of its tip, its request and $`A_{c-1}`$ |
| An open or told entry | Its value, text, position, $\mathsf{cm}$ and payee |
| A held pair | Its account, memo version and $\mathsf{pk}$ |
| The held or shown indices | Their memo versions, whether each is inner, and which of them share a $y$ |
| An open $\mathsf{vr}$ | The root, its keys $\mathsf{avk}$, and the fee note, change and $`A_{c-1}`$ of each of its plans |
| An open $\mathsf{ik}$ | The account and memo version of each computable public index |
| An issue whose $z$ is shown | The chain's tip at that issue |

**The ideal game.** The core (§7, §12 and §14) runs on padded requests, with real keys, signatures and proofs. Shut voids pay the $\mathsf{pk}$ of a *sink*, an honest account that never acts, and other voids pay 0. When its honest host asks, a device takes the check [dVirt] as passed, with the plan's lines, and runs the other tests of §7.

Some words become *atoms*: uniform words that the game hands to the core, and that the simulator sees only if they are shown. They are the indices that are neither held nor computable (120 uniform bits under their fixed byte), the fingerprints of unheld pairs, and the note seeds of shut entries, of voids of closed plans and of change under a closed $\mathsf{chg}$.

The game delivers hidden notes itself, from a *table*. For each mined version of a plan, the table lists the notes of made entries to their payees, if $\mathsf{ik}$ is closed. To the payer it lists the plan's Sent rows and own receipts, if $\mathsf{ovk}$ is closed, and its fee note and change, if $\mathsf{chg}$ is closed. The simulator does the rest. It either *derives* a value, by the rules of Appendix A, or *draws* it at random.

- *Keys.* Under an open $\mathsf{vr}$ it derives all keys. Otherwise it draws each open $\mathsf{ik}$ and $\mathsf{ovk}$.
- *Indices.* Under an open $\mathsf{ik}$ it derives each $y$ that is 0 or whose $z$ is shown, draws any other shown $y$, and derives the indices of all these. It derives the $j'$ of an open plan. Under an open $\mathsf{vr}$ it derives an own payee's $j$, $\tau$ and KEM key from its $y$. It draws the other held or shown indices, the public ones once for each account, memo version and $y$.
- *Addresses.* Under an open $\mathsf{ik}$ it derives the tags $\tau$, classes and KEM keys of public indices. Under a closed $\mathsf{ik}$ it draws a class for each held index, a key for each class so met, and a $\tau$ for each held pair. For a held own address under a closed $\mathsf{chg}$ it draws $j$, $\tau$ and a fresh key.
- *Entries.* A shut entry or made filler is a ciphertext to a fresh key, beside uniform words. A told entry is the same, with the real box. An open entry is derived, but with uniform randomness, $`\mathsf{pad}_1`$ and $`\mathsf{pad}_2`$ if $\mathsf{ovk}$ is closed. The change record is uniform if $\mathsf{chg}$ is closed, and otherwise derived.
- *Plans.* In a closed plan it draws the $r$ of open and told entries and, under an open $\mathsf{vr}$, the index $j'$ and the $y$ of own payees. In an open plan it derives these, the fillers and the voids' seeds. It hands the game the indices, strings and seeds that it makes.
- *Readers.* Under a closed $\mathsf{ik}$ it refuses a made ciphertext, which the table covers. It reads any other by IR on its own keys, and refuses it unless it names a held pair. Under a closed $\mathsf{ovk}$ or $\mathsf{chg}$ it refuses every trial, mints included. Under open keys it runs the real readers on all entries, except that under a closed $\mathsf{vr}$, tests [107] and [94] look the pair up among the held ones.
- *Verdicts.* It hands what passes to the game, by the name of its pair or account. On this and on the table's rows, the game runs Accept and the wallet's tests for listing ($v > 0$, an own input, once per note). A malicious host's request meets the device's real check.

**Counts.** These bounds must hold whatever answers $\mathcal{A}$ gets. At most $G = n_K$ KEM keys lie under closed $\mathsf{ik}$, each with at most $n_1$ made entries. Let $n$ be $n_K n_1$ plus the number of all other entries and fillers of plans. There are $n_P$ plans, and account $a$ has $N_a$ indices, inner and default ones included. $R$ counts *trials*. A trial tests an entry against a KEM key or an $\mathsf{ovk}$, for one $\mathsf{avk}$; or a change record against $`\mathsf{cm}_{\mathsf{chg}}`$ or an action; or a mint against an account.

Put $`u = 4\,\mathsf{PRF} + p`$. Last, $\mathsf{Coll}$ is thirty times the largest probability, over the games of the proof and the steps between them, that two words drawn uniformly from all words agree, or that two different calls of $H$ agree on a whole word. (Indices and classes, which are shorter, are paid for apart.) This counts the calls of hosts, devices, validators and trials, including those that the proof replaces or runs on the side.

**Theorem MS (memo simulation).** $\mathcal{A}$ tells the real game from the ideal one with advantage at most $\varepsilon_M$, the sum of the terms in the table, plus $`2\mu^*`$ if there are shared accounts. The bound holds for classical or quantum $\mathcal{A}$, with the assumptions read for the same class.

| Hop | Change | Term |
|-|-|-|
| 1 | Derived values are uniform, and $h$, $\mathsf{cm}$, $A$ and $j$ are new | $`12\mu^* + \mathsf{Coll} + (n + R)^2 \varepsilon_s + \sum_a (N_a^2\, 2^{-121} + 2N_a \mathsf{PRF})`$ |
| 2 | Closed $\mathsf{ovk}$ and $\mathsf{chg}$ read from the table, or refuse | $`R(u + n_P\, 2^{-192})`$ |
| 3 | Made ciphertexts are read without decapsulation | $n(\delta + G\varepsilon_x)$ |
| 4 | Under a closed $\mathsf{ik}$, IR replaces ER on other ciphertexts | $`\mu_J + R(3\,\mathsf{PRF} + 2^{-252})`$ |
| 5 | $K$ is uniform, and the ciphertext is to a fresh key | $`2n(\varepsilon_{\mathsf{ind}} + \varepsilon_{\mathsf{ano}})`$ |
| 6 | $K$, $k$ and then the shut $r$ are replaced | $`3\mu^* + Ru`$ |
| 7 | Other ciphertexts are refused at unheld pairs | $`2\mu^* + Ru`$ |
| 8 | [107] and [94] use the list of held pairs | $`R(2\,\mathsf{PRF} + p + 2^{-120})`$ |
| 9 | Shut voids pay the sink | $`4\mu^*`$ |
| 10 | The core's keys are real again | $`5\mu^*`$ |

The theorem does not need proofs or signatures to hide anything.

To [value the terms](../../code/systems/recursive-design-specification/terms.py), take $n = R = 2^{64}$, and let $T$ count the calls of $H$ in the game, the attacker's included. Each trial makes several, so take $T = 2^{70}$. For ML-KEM-1024, FIPS 203's heuristic estimate $\delta = 2^{-174.8}$ makes $n\delta$ equal to $2^{-110.8}$, and $\varepsilon_s = 2^{-255}$ makes the term for spread $2^{-125}$. Other terms are far larger.

- Hop 8 costs $2^{-56}$, for the 120 bits of an index, and the last term of hop 2 up to $2^{-64}$, since $n_P \le n$.
- The squares in the last sum of hop 1 are a birthday bound on the same 120 bits. Each plan gives its account a new index for its change, so the $N_a$ add up to at least $n_P$. One account with $2^{33}$ indices costs $2^{-55}$, and its term reaches 1 at $2^{60.5}$. With $n_P = 2^{64}$ plans over $2^{30}$ accounts, the squares cost at least $2^{-23}$, their value for an even split.
- The terms in $R$ hold $`17R\,\mathsf{PRF}`$. A search for a 256-bit key makes $\mathsf{PRF}$ at least about $Tp$, or $T^2p$ with quantum calls. So these terms come to at least $2^{-118}$ or $2^{-48}$, and the second reaches 1 near $T = 2^{94}$. The table's $`26\mu^*`$, bounded key by key, is of the same order if one kind has $2^{64}$ keys.
- Validators and trials hash words that $\mathcal{A}$ chose, so $\mathsf{Coll}$ pays for its search for collisions. For a generic hash it is of order $15T^2p$, or $30T^3p$ with quantum calls. That is $2^{-112}$ or $2^{-41}$, and the second reaches 1 near $T = 2^{84}$.
- Hop 5 loses a factor $2n$, where $n$ counts $n_1$ ciphertexts for every closed key, used or not. So the bound says nothing unless $`\varepsilon_{\mathsf{ind}} + \varepsilon_{\mathsf{ano}}`$ is below $2^{-65}$ at the game's running time. We keep these two, $\varepsilon_x$ and $\mu_J$ as parameters. Appendix D of [the standard-parts design](standard-parts-design.md) shows how soon such a factor uses up the known quantum bounds for the KEM's transform.

Several hops refuse a trial because the reader would get a random word from it, and a random word does not open a given commitment.

**Lemma (fresh word).** Suppose that a game refuses a trial, and that the trial, run on the side, unmasks or derives an $\mathsf{hr}$, $r$, seed or $\mathsf{rcm}$ that is uniform and independent of all else. Then its test [95], [97] or [100] passes with probability at most $u$.

*Proof.* The $\mathsf{cm}$ or $\kappa$ to be met is fixed first, since [98] keeps $\mathsf{cm}$. Stop at this trial. Starting from the given word, replace by random functions $`F_{\mathsf{hr}}`$ or $F_r$ (the seed reads both), then $`F_{\mathsf{seed}}`$, $`F_{\mathsf{rcm}}`$ and $`F_\kappa`$. Each makes the next key uniform, whatever the other inputs, and the last value is uniform. ∎

*Proof of Theorem MS.* To *replace* a kind of key is to answer all calls under its closed members by random functions. This costs $`\mu^*`$ if the keys are uniform, and are read only by such calls or *by name*, meaning as inputs of functions already replaced whose points can be told apart without them. A hop passes from values to names before its replacements and back after them, and each passage changes nothing barring a collision. It may set collisions aside once more, in the game that it ends with. So each of the ten hops pays at most three thirtieths of $\mathsf{Coll}$, which the table charges to hop 1. The keys protect one another in an order with no cycle:

```math
\mathsf{sd} > \mathsf{sk} > \mathsf{vr} > \mathsf{ik}, \mathsf{ovk}, \mathsf{chg} > z_J, K > k > r > \tau > \mathsf{hr}.
```

Beside this chain, the parts stand between $\mathsf{sd}$ and $\mathsf{vr}$, and $\mathsf{hk}$ stands below $\mathsf{vr}$. Both $\mathsf{hk}$ and a plan's $z$ stand above $\mathsf{ck}$ and $`\mathsf{ck}_0`$, and these above $\mathsf{co}(a, b)$, $r$, $j'$ and the $y$ of own payees. The $z$ of an issue stands above its $y$.

An *abort* ends a game with no output. Each hop shows, for both bits, that a game outputs the bit with at most the next game's probability plus the hop's term. The first and last games always output a bit, so the sum bounds the advantage, and an abort is paid for once, where it is added. Where a hop refuses trials, the two games agree until a trial passes when run on the side in the later game. We add over trials, so altered words give no related keys.

Apart from token keys, the circuits, signers, validators and the test for Stray read only outputs of replaced keys. These are $\beta$, $\mathsf{nk}$, $`H_{\mathsf{hv}}(\mathsf{vr})`$, signing keys, $\mathsf{hp}$, the core's $\mathsf{ck}$ and randomness, the $\kappa$ of outputs and the $\mathsf{rcm}$ of inputs and fee notes. So every reduction can prove and sign for real. Each runs $\mathcal{A}$ once and queries its oracles classically, which is why $\mathcal{A}$ may be quantum.

*Hop 1.* Replace $\mathsf{sd}$, and then one closed part of each shared account, which [68] reads by name. Replace $\mathsf{sk}$, $\mathsf{vr}$, $z$, $\mathsf{hk}$, the memo's $\mathsf{ck}$ and $`\mathsf{ck}_0`$ (as one kind), the fillers' $\mathsf{co}(a, b)$, $\mathsf{ik}$, $\mathsf{ovk}$ and $\mathsf{chg}$. Under an open $\mathsf{ik}$, replace the $z$ of an issue and then its $y$. The memo's drafts and the core's differ in the input $`H_{\mathsf{chunk}}(\text{memo})`$ of $`H_{\mathsf{view}}`$. The request and the order tell which drafts of one plan share that digest, and $z$ separates plans.

As the words $z$ differ, so do all $\mathsf{ck}, s, \psi, \mathsf{cm}, A$ and $y$, barring collisions. Hence under closed keys $r$, $\tau$, $j$, classes, KeyGen seeds, encapsulation randomness, masks and note seeds are uniform, one for each point. At the start, draw $n_1$ words of randomness for each of the $G$ keys, to be used in turn by its made entries, and draw keys and randomness for made own entries and made fillers. Open entries draw theirs at birth.

Abort if an account with closed $\mathsf{vr}$ gets the same index twice, except from one $y$. A drawn index is uniform at its birth. For a derived one, stop at its birth, where $z$ is fresh, and replace $z$ and then $y$ or $\mathsf{ck}$. The default index is fixed with $\mathsf{ik}$, so we charge the other index. This gives the last sum.

Abort too if a ciphertext on uniform randomness was in a scanned entry before its birth, or is in another entry or filler at its birth. Spread bounds this. Now, under a closed $\mathsf{ovk}$ or $\mathsf{chg}$, each point of $`\mathsf{pad}_1`$, $`\mathsf{pad}_2`$ and $`\mathsf{pad}_4`$ masks one plaintext. Barring collisions, the check [dVirt] passes on an honestly built plan, with its lines. So from here on a device skips it when its honest host asks, as in the ideal game, and recomputes no entry.

*Hop 2.* A Sent trial reads $`\mathsf{pad}_2(\mathsf{ovk}, h, \mathsf{cm})`$. If a plan wrote this point, then the body is a version of that plan, since Stray has not occurred. Its entries have distinct $h$, so the entry is the one written, the masks invert and the row is the table's. Hosts accept no inner string, so the receipts are the own payees. If no plan wrote the point, $\mathsf{hr}$ is fresh.

A trial of a change record at a written $A$ lies in a version of its plan, and gives the fee note and the change. Another action fits only by a collision. At any other $A$, both words unmask to uniform values. Then $\mathsf{rcm}$ is fresh, and so is the seed unless the 192 bits $(j', v')$ are some plan's. A mint's $\mathsf{rcm}$ is fresh too. Apply the lemma to each fresh word. Now words 2 and 4 of entries under a closed $\mathsf{ovk}$, and change records under a closed $\mathsf{chg}$, are uniform and independent of what they mask.

*Hop 3.* Abort if a ciphertext drawn at the start fails under its key, or is valid under another of the $G$ keys. This event depends only on that first draw. On a made ciphertext, ER can now take the stored $K$ under the right key, and refuse under the other closed keys.

*Hop 4.* Under an open $\mathsf{ik}$ the game keeps ER. Under a closed one, ER reads no $z_J$, and the two readers agree until an invalid ciphertext passes on $J(z_J, \mathsf{ct})$. We bound that event in the game with ER. Replace $J$, and for one trial replace $K$, $k$ and $r$. With probability $2^{-124}$, word 0 gives the fixed byte of a public index of this memo version, and a position $`\pi < 2^{12}`$. The box then names that index with probability $2^{-128}$.

*Hop 5.* Drop the abort of hop 3. Take each key's $n_1$ ciphertexts in turn, and each made own entry. Make $K$ uniform, by IND-CCA. Then draw the ciphertext under a fresh key, by weak ANO-CCA, while $k$ still hashes the payee's $\mathsf{ek}$. Only other ciphertexts reach decapsulation, because one that is met before its birth triggers the abort of hop 1 first.

*Hop 6.* Replace the $K$ of made entries, which only $k$ reads, and then their $k$, which word 2 no longer reads. In a version of its plan, a made entry passes all tests for its payee's pair and, barring collisions, for no other. So the table gives its row. Elsewhere its ciphertext meets another $\mathsf{cm}$, since Stray has not occurred. Then $`\mathsf{pad}_6`$ and $r$ are fresh, and we refuse the trial. Words 0, 1 and 3 are now uniform. Replace the shut $r$, which makes their boxes and seeds uniform.

*Hop 7.* All entries to an unheld pair are shut. So under a closed $\mathsf{ik}$ or $\mathsf{chg}$, its $\tau$ is read only in $\mathsf{hr}$, and $\mathsf{hr}$ only in $\mathsf{fp}$, in trials and by name. Replace $\tau$ and then $\mathsf{hr}$, which makes $\mathsf{fp}$ uniform.

Now take a trial, under a closed $\mathsf{ik}$, of a ciphertext that is not made. If it names an unheld pair, its seed comes from an unread point of $`F_{\mathsf{hr}}`$, since the seeds of shut entries are values of $F_r$. If it names an index not yet born, that index's $\beta$ and $\mathsf{nk}$ are unread, and [107] passes with probability at most $`2\,\mathsf{PRF} + p \le u`$. Any other $\mathsf{pk}$ fails [107], and a held index under a key of another class fails [96]. So nothing reads the classes of unheld indices, or the keys of classes with no held index, and the simulator may draw them when needed.

*Hop 8.* Let $\mathsf{vr}$ be closed and $\mathsf{ik}$ or $\mathsf{ovk}$ open, and let a trial reach [107] or [94] at an unheld $(j, \mathsf{pk})$. Read $\beta$ and $\mathsf{nk}$ by the name of the index. If $j$ is unborn, or none of its $\mathsf{pk}$ is seen or stands in a request, then $\mathsf{nk}$ is unread, and the test passes with probability at most $`2\,\mathsf{PRF} + p`$.

Otherwise $j$ is not computable. Indeed, a public pair under an open $\mathsf{ik}$ enters a request only as the payee of an open entry or the address of a credited note, and is then held. If it is only seen, it is held if it is computable, and so is an inner index under an open $\mathsf{ovk}$. So the trial's $j$ is neither held nor computable, and is read only by name. Its $\tau$, $\mathsf{hr}$ and $\mathsf{fp}$ are not shown, and a $j'$ lies in a closed change record. No entry goes to it either: a trial reaches [107] only at a public $j$ under an open $\mathsf{ik}$, and [94] only at an inner $j$ under an open $\mathsf{ovk}$, and an entry to such an index would be open. Hence $j$ is uniform. Barring collisions, the trial's $\mathsf{pk}$ fits at most one name, whose index is met with probability $2^{-120}$.

*Hop 9.* A shut void's seed is read in $\mathsf{rcm}$ and, by name, in the core's $`H_{\mathsf{view}}`$. Its $\mathsf{rcm}$ is read only in $\kappa$, which the device recomputes from the request. Test [102] no longer reads its $\mathsf{pk}$. Replace both, put the sink's $\mathsf{pk}$ for 0 in $\kappa$ and, by name, in $`H_{\mathsf{view}}`$, and undo both replacements.

*Hop 10.* The memo now reads no closed key. At the core's points, undo the replacements of $\mathsf{hk}$, $z$, $\mathsf{vr}$, the parts, $\mathsf{sk}$ and $\mathsf{sd}$, and drop the aborts. What is left beside the core, the atoms and the table needs no secret beyond $L_M$, and is the simulator. ∎

The leak names the account of each held address, because two addresses of an account may share one of its $g$ KEM keys. If the account's viewing keys stay closed, that coincidence is the only reason.

**Corollary (classes).** For accounts with closed $\mathsf{ik}$ and $\mathsf{ovk}$, and pairs with distinct $y$, the simulator can do without the accounts of held public pairs. This adds $\sum_a h_a(h_a - 1)/(2g)$ to the bound, where $h_a$ is the number held in account $a$.

*Proof.* Give each pair its own key, of its memo version, and deliver by the name of the pair. Nothing changes unless two pairs of one account draw the same class. ∎

With the default $g = 8$, that term is already $1/8$ for two addresses of one account, and the bound is vacuous for five.

Shared keys are also why an address carries the tag $\tau$. The sender of a ciphertext knows $K$ and $k$, so the KEM does not tie an entry to a string that the sender holds. Under a closed $\mathsf{ik}$, the tag does. Recall that View is the reader that has $\mathsf{ik}$ alone, and cannot test $\mathsf{pk}$. Parts (b) and (c) attack two simplifications of our memo.

**Proposition (address tag).**

(a) In the real game, let honest holders of a closed $\mathsf{ik}$ also run View, with its verdicts shown and its trials counted in $R$. Then View lists a row $(j, \mathsf{pk})$ whose $\mathsf{pk}$ is none of the $`\mathsf{pk}_j`$ with probability at most $`5\mu^* + \mathsf{Coll} + R(\mathsf{PRF} + u)`$.

(b) Suppose that $\mathsf{hr}$ did not read $\tau$. Then the holder of a string could pay a $\mathsf{pk}$ of its own under the string's $j$ and $\mathsf{ek}$, and View would list the row. Also, take a party that is shown the $j$ and $\mathsf{pk}$ of an unheld public pair, and holds the string of another index of the same account and memo version. It could write an entry for the pair under that string's $\mathsf{ek}$, and Scan would accept it if and only if the two indices have the same class.

(c) Suppose instead that the note's seed read $\mathsf{hr}$ only through $\mathsf{fp}$. Then the second attack would work for a party that is also shown $\mathsf{fp}$, which the device's pages print.

In (b) and (c), hop 7 fails, and the second attack tells the games of Theorem MS apart with advantage about $1/g$.

*Proof.* (a) Replace $\mathsf{sd}$, the parts, $\mathsf{sk}$, $\mathsf{vr}$ and $\mathsf{ik}$ as in hop 1. The reduction computes each $`\mathsf{pk}_j`$ and all KEM keys from their outputs. Let View refuse the rows in question. Scan refuses them by [107], and issuing or displaying an address computes $\tau$ only at $`\mathsf{pk}_j`$. So $\tau$ at such a $(j, \mathsf{pk})$ is uniform, and only trials read it. A listed row passes [95] under the $\mathsf{hr}$ made from this $\tau$. For one trial, replace $\tau$, so that $\mathsf{hr}$ is fresh, and apply the lemma.

(b), (c) $\mathcal{A}$ builds an entry by the rules, on any randomness and any $r$, for a note with $v > 0$ in a body that it signs with open keys. The masks of words 0, 1 and 3 and of the box read only $k$, $r$, $h$ and $\mathsf{cm}$, and trials under $\mathsf{ik}$ ignore words 2 and 4. For the seed, in (b) it computes $\mathsf{hr}$ and $\mathsf{fp}$ from $j$, $\mathsf{pk}$ and $\mathsf{ek}$, and in (c) it needs only $\mathsf{fp}$. Barring a KEM error, all tests but two repeat an equation of the entry. Test [96] asks for the right class, and then the reader gets the sender's $\mathsf{fp}$, and in (b) its $\mathsf{hr}$. Test [107] is skipped by View, and met by the shown $\mathsf{pk}$. The ideal game refuses the trial. ∎

Section 6 of [the pruned ledger](recursive-pruned-ledger.md) runs these attacks on a toy model. The proofs here are on paper. Lean checks some of their deterministic steps, with symbolic hashes or an abstract KEM, among them `out_entry` (hop 2), `recv_blind` (hop 4), `memo_fresh` (hop 6), `void_opq` (hop 9) and `view_sound` (part (a)).

#### Composition with the core

We would like to combine Theorem MS with the core's privacy (Theorem 8), and conclude that two runs with equal leaks look alike on real bytes. We have a route, and no proof.

**The game.** $\mathcal{A}$ sends pairs of honest moves, merges among them, as well as single malicious objects and a matching of names, declared at birth. A hidden bit picks which world runs. It runs as in the real game above, but without the stop at Stray, with one $\mathsf{avk}$ for each $\mathsf{vr}$, and with fees set by $c$. $\mathcal{A}$ also plays the scanning wallets' servers. A host asks for blocks at a pace set by public counts, its *speed class*. Finding a note does not change the pace, and nothing is fetched by note. An *overrun* is a scan that outlasts the pace, which a payer can cause by flooding one address.

The leak $L_J$ has three parts: $L_K$ (Theorem 8) of the padded requests, $L_M$, and what servers see, namely speed classes, birthdays, times, heights, rescans and overruns. It is computed for both worlds on the *ledger on names*. This is the machine of Appendix B with names for words, which reads malicious objects through their extracted witnesses. The game stops before any answer on which the two leaks differ under the matching. The advantage is the difference between the probabilities that $\mathcal{A}$ outputs 1.

Let $q$ count hash queries, and $q_1$ those up to $\mathcal{A}$'s last move on the machine. Let $N$ bound the hash values that honest parties compute from a word unknown to $\mathcal{A}$, and $N'$ the words that $\mathcal{A}$ writes.

**Conjecture MJ (composition).** Let $\mathcal{A}$ be classical, let sibling blocks with the same bundles hold them in the same stamps and order, and model $H$ as a random function once proofs are simulated. Then the advantage is at most a constant times

```math
\varepsilon_{\mathsf{coin}} + \varepsilon_{\mathsf{node}} + \varepsilon_{\mathsf{zk}} + \varepsilon_M + \varepsilon_f + \varepsilon_H + \varepsilon_{\mathsf{sd}} + nqp + \mathsf{Coll} + \varepsilon_{\mathsf{int}},
```

with the last two terms taken at $q_1$ queries and the others at $q$.

The first three terms pay for three hops, which make the provers' randomness uniform, remake each honest merge from fresh wallet proofs, and simulate those proofs. Next, $\varepsilon_f$ is the probability that an approved entry on known randomness fails to decapsulate. The term $\varepsilon_H = (q + N + N')Np$ pays for replacing unknown values by fresh words, and $`\varepsilon_{\mathsf{sd}}`$ is the same with the number of seeds for $N$. Last, $`\varepsilon_{\mathsf{int}}`$ is the error of extracting witnesses from stamps beside honest signers, plus the probability of a forgery, collision or preimage. With the other terms, it pays for Stray and for honest verdicts that depart from the ledger on names.

**The evidence** is a route in four steps.

1. A host must test a block against its header before it uses any key on the block. The test needs no key, and binds the block's bodies and mints to the header, up to a collision (`stream_node`). We assume that requests depend only on the speed class, the birthday, the clock and the replies.
2. In each world, Theorem MS applies to its own moves, up to Stray.
3. The core reads only a memo's length and root (`memo_blind`). Once proofs are simulated, a uniform change record makes the root a fresh word, which we plant in the txid at a cost of $nqp$.
4. If all entries are shut, and voids are read as payments of 0 to the sink, what is left is the core on padded requests. Theorem 8 treats that for honest runs, with symbolic hashes (`table_lit`). Open seeds and change records would enter as known words.

Several gaps remain. Theorem MS must be extended to merges and servers, and Theorem 8's bounds on bytes to padded payments and malicious moves. Compiled proofs must be simulated, and $H$ must be treated as random beside circuits that compute it. The argument must also account for the words of ciphertexts, which we do not assume uniform, for transparent keys and signatures, and for the bytes of stamps, which reach new addresses through the tip's header.

The fast scan, which re-encrypts once per entry, would add in each world its probability of a miss (Theorem 1(c) of [trial decapsulation](../delivery/trial-decapsulation.md), with random oracles). The conjecture says nothing of late declarations, joint bundles, several memo versions in a branch, retries, mempool observers, timing or reactions.

### The wallet program

The ledger sees to it that a note is spent only once. That a debt is paid only once is up to the wallet. Appendix A (*Wallet and policy*) has the scanning wallet's rules. Here we say how its program is put together, and what its caution costs.

**Structure.** The logic is [one pure Lean function](../../lean/shared/recursive-ledger/WalletProgram/), the *step*, from a state and an input to a new state and outputs. A wrapper around it can veto, delay or drop a payment. A host also needs a *shell* of input and output code, which connects the two to the provers and to an *engine* that follows the chain. The program handles eight accounts, shared accounts, transparent coins, fee increases, resends and delegated proving. It has no joint bundles, light or watch-only mode, cached history proof or sync service.

To recover its funds it needs only the seed and birthday, and for a shared account a member's copy of the member list. It also keeps its plans on disk as a guard against paying twice, and an unreadable disk stops it.

**What the theorem reaches.** Appendix D (*The wallet program*) proves that the step meets six safety games (`std_run`). Among its hypotheses are an ideal engine, an instant prover and a save at every step. A real shell and engine, the provers, and the wrapper's waits and drops lie outside it. Seven primitives, such as the hash on bytes and the KEM, are parameters of the theorem, which says nothing of their code.

**The guards and their costs.** The main guard is to make a second attempt conflict with the first. Suppose that Alice's payment to Bob lapses unmined. A fork could still revive it, so her next plan spends one of its inputs, and at most one of the two can end up on a chain. If no such plan is possible, the wallet asks her whether to go on. This lasts until the old plan has been impossible to mine for 100 blocks. It costs some privacy, since the input's nullifier shows again.

A wallet that has lost its files does not know of the first attempt. So plans routinely lead with the oldest suitable note, in the hope that a retry after such a loss picks the same input. That can fail if the note was in use, set aside, too old or not yet spendable at the first attempt, or if an owed plan's input led instead. The rule sometimes adds a group, and lets a payer plant notes that mark later spends (Appendix H).

The wallet also waits. A payment can be held for up to 10 blocks after a restart, after a payment to the same payee, or after another transaction spends an input of a pending payment. The user cannot override this.

These guards do not close the problem. The wallet can still pay twice after its user answers yes to the question above, and two dropped plans can force that question. It can do so silently if its files are lost or old, if a second host is in use, if the retry goes to another of the payee's addresses, or if a malicious host obtains a second approval. Appendix I goes through these cases.

### History and sync

A validator that has forgotten old nullifiers needs the spender to prove that its note was never spent. The history proof of §13 does this, with one read for each note and closed epoch. It is never sent, since it is verified within $V$. Its table always has 16,384 rows, which fit 16,383 reads, enough for four inputs of 39.9 years each, or about 160 *note-years*. A hidden mask makes the idle reads cheap, so young notes are quick to prove. [Proving non-spend without a service](../sets/pruned-epoch-nonspend.md) develops the construction, and [the page on inner proofs](../short-proofs/recursive-inner-proofs.md) gives this format.

**What is proved.** Fix the epoch length and the lag, model the BLAKE3 calls reserved for the history proof as an ideal cipher, and suppose that the mechanical checks of the circuits pass. Then after $Q$ queries, except with probability about

```math
Q/2^{160} + Q^2/2^{257},
```

each witness of $V$ that uses only queried calls has exactly one accepted run of the history proof. The bound reaches 1 at $Q = 2^{128.5}$. That run decodes, from erasures, to a unique table of reads that meets the constraints. Suppose further that a whole chain has such witnesses, along with those of $S$, and that transparent input ids never recur. Then no note is spent twice, unless the listed hash calls include a collision or a preimage of zero.

Lean proves this (`HiddenChild.run_one`, `HiddenChild.child_extract`, `imageBase_endK`; see Section 9 of the page on non-spend, and Section 7 of that on inner proofs). The mechanical checks that read circuit files are hypotheses. With the spread rule of §15, the bound and the claim about a whole chain are parts of `relSpread_end`. Trusting Lean's compiler, its check [passes](../../code/short-proofs/graded-tower-seal/proofs/test.out) on the files of the bounded-depth variant's tower. Neither the decoder's running time nor completeness is proved.

The circuit for $V$ computes the real BLAKE3. So using this bound takes one more random-oracle heuristic, on top of extraction from the block proof. A sync service adds a weaker term to the bound. Hiding the notes' ages rests on $V$ being zero-knowledge, with masks, keys and salts that are bound to its witness.

**Syncing by scanning.** A process that holds no keys fetches blocks at a pace set by public counts, and tests every anchor but no proof. The wallet takes its paths and reads from that process, and tests them before use. [Our code for the trees and reads](../../code/sets/pruned-epoch-nonspend/streaming/) is tested, on toy headers, against lying servers, reorganizations and crashes.

At one payment per second, a day brings 196 MB of bodies (Appendix F) and [1.7 MB of headers](../../conventions.md#working-values). Trying the memos takes 2.3 core-seconds for all eight accounts, with [the fast scan](../delivery/trial-decapsulation.md). Restoring a year of chain from an archive reads 72 GB.

Requests carry only a public cursor. In the model of the wallet games, where work takes no time, two hosts with equal public inputs, randomness and clocks, whose files were neither edited nor mixed, make equal requests, barring a clash (`quiet_rowB`). Outside that model, scanning has three weak points.

- *The server can tell wallets apart.* A note costs its owner more work than a stranger's entry does. A wallet that falls behind stalls or shows its pace, so a payer who floods an address with tiny notes can, with the server's help, link it to a client. Rescans and restarts show too, and a wallet that loses its view of the chain starts again from its birthday, which the server sees.
- *The server is believed.* A host that checks no proofs takes the chain of most work that its server offers. Let the server show an invalid block that spends the inputs of a pending payment, for which it needs only the nullifiers that the payment shows. The wallet drops that plan, and once the block is ten deep it lets the user pay again from other notes. On the true chain both payments are valid. So ten privately mined blocks can make it pay twice, and after a restore, which forgets the plan, one is enough. Validating blocks in full stops this. A valid private fork, which can leave out the blocks that made the inputs, remains (Appendix I).
- *Strangers can fill the disk.* The wallet keeps a path and reads for every note of nonzero value, so dust takes space, and a failed write stops the host.

**Costs at scale.** Take 100 payments per second, which is far more than the 12 that the specified blocks have room for, and less than the 655 that an epoch tree can hold. A validator then stores 7.9 GB of words for two epochs, and a wallet scans 20 GB per day. The page on non-spend prices the rest, and computes 2.2 to 4.9 MB per day of unchecked private reads for the proofs of eight notes. Finding payments by such reads takes another payment protocol, and [a stateless wallet with one](payment-layer-costs.md) reads 36 MB per day in all.

**Private reads** would thus cut the download several hundredfold, but for this wallet they are only a sketch. [The code](../../code/sets/pruned-epoch-nonspend/reads/) has single passes, and no whole session. They rest on Ring-LWE with key-dependent messages, at parameters that Section 5 of the page on non-spend sizes. Even when checked against a true digest of the server's table, they leak more than the target $L_0$ of Appendix C, as Claim 12 of the page on non-spend sketches. The specified header commits to no such digest, so a lying server can test nullifiers, learn ages, link payers and hide receipts.

**What is given up.** In Tachyon anyone can close an epoch by a recursive proof, and a history proof is kept and extended, and adds nothing to the mergeable proof. Our scanning wallet has no incremental sync and no proving by a keyless service. The channel wallet has both, but its service sees lists of nullifiers. The lag also takes 511 blocks from the life of a version with a long approval.

Proving time shows the inputs' summed age unless the work ends within the 30 s release delay. By the times of Appendix F, that delay covers 160 note-years on a server core, and much less on a slow phone. Past 40 years, the number of actions can show age too. The wallet's rules refuse plans past 160 note-years, and in the bounded-depth variant an older note must wait for an upgrade to a larger format.

On the cycle, history proofs can be chained past that cap. Under the assumptions of Theorem 5(c), including those on cached history proofs, the ledger is then safe at any age (`rec_all`). That result does not cover liveness or privacy.

### Hash signer

A signature here never reaches the chain, but $S$ must verify it in a circuit. So the cost to watch is the number of hash calls that the verifier makes. The *default signer* is [a stateless SPHINCS+C variant](../signing/recursive-hash-signer.md) on BLAKE3, with our own parameters and 24-byte hash values. The *17 kB signer* is [a version with 16-byte values](../signing/stateless-hash-signer.md). Those two pages have the proofs. A key may make $2^{64}$ signatures, counted over all copies of its seed, although nothing enforces this.

**The idea** is to make the verifier's work the same for every signature. A one-time key is 77 hash chains. A signature reveals one value on each, from 0 to 3 steps before the chain's end, according to a digit of the signed digest. A circuit is fixed before the digits are known, so it would seem to need three steps on every chain, or 231 in all.

But in SPHINCS+C, by [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778), the signer searches for a digest whose digits have a fixed sum. Ours sum to 84, with the last digit taking up the slack, much as in a construction of [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889). So our circuit provides just 84 steps, and routes each to the chain that needs it. Each step can reach a window of 15 chains, and the signer's search also makes the steps fit the windows. Over the twelve layers of a signature, this takes the verifier from 3,427 hash calls to 1,663. For the bounded-depth variant's circuits, Theorem 5(a) shows, given a mechanical check, that the constraints imply the verifier, and that signatures made by the signer satisfy them.

| | 17 kB signer | Default signer |
|-|-|-|
| Bytes in a signature | 16,736 | 29,436 |
| Hash calls to verify | 1,348 | 1,663 |
| [Proof of $S$](../../code/short-proofs/graded-tower-seal/proofs/wallet.out) at bounded depth, for two signatures | 72 kB, at 132 bits per round | 79 kB, at 136 |
| Million cycles to sign, in two or three passes | [223 or 334](../../code/signing/stateless-hash-signer/device.out) | [301 or 451](../../code/signing/recursive-hash-signer/device.out) |
| RAM to sign | 4.5 kB | 6.0 kB |
| Classical and quantum bits, at $2^{64}$ signatures per key | 126.99 and 62.49 | 151.98 and 74.99 |
| Classical bits, at $2^{66}$ signatures per key | 108 | 131 |

The cycles are means for [the signer alone](../../code/shared/hash-tree-device/), on an emulated Cortex-M4 without wait states. The device signs in several passes and compares them, to catch a fault that does not repeat.

**Security.** Bits of security are rounded down. Those in the table mark where the bound on forging under any of $2^{30}$ keys reaches 1, for 256-bit seeds and with BLAKE3 as a random function (Theorem B′ of the default signer's page; [script](../../code/signing/recursive-hash-signer/figures.py)). In that model a key that overruns its limit harms only itself. Collisions of $\mathsf{msg}$ cap any use in the ledger at about 128 classical bits. Inside $S$, treating BLAKE3 as random is a further heuristic, and there we claim no quantum figure.

Theorem A′ there reduces instead to properties of the fixed hash. It plays the games of [Bernstein et al.](https://eprint.iacr.org/2019/1086) and of [Hülsing and Kudinov](https://eprint.iacr.org/2022/346), some of them on maps of our own, and it needs an untestable hypothesis that the signer's search succeeds often enough. If we suppose that every game costs 128 bits, BLAKE3's target, then both signers get 124.4 classical bits for one key and 94.4 for any of $2^{30}$. The drop is the proof's loss over the keys, and not an attack. The second figure is vacuous past about $2^{77}$ signatures in all.

The default signer reaches 128.4 and 121.7 if the games cost what generic attacks do at its widths, and the PRF has 165 bits on the signer's own inputs, which number fewer than $2^{69}$ per key. That is a hypothesis of the calculation, against a generic value of at least 187. With $2^{64}$ signatures under each of the $2^{30}$ keys, this last bound is $2^{-10}$ before the attacker does any work.

**What the signer needs from the rest.**

- Seeds must have at least 192 bits. With 128, the default signer's figures in the table fall to 97.99 and 47.99. The theorems do not cover a seed that is also used outside the derivations of §7 (Lemma 7′ there), or signing randomness chosen by the host.
- A chain must have one definition of the signer, whose hash prefix differs from that of $H$.
- A host's one-time key $\mathsf{avk}'$ must come from a 32-byte random word hashed with the request, and sign one message. The derivation alone does not ensure the latter, since the memo is made afterward. Appendix E of [the graded tower and the seal](../short-proofs/graded-tower-seal.md) proves these keys unforgeable, for random functions, while the random word or the host's key stays secret.
- Account labels must be fresh, and no test signature may leave the device.
- All builds of the firmware must sign bit for bit alike.

The last two rules answer attacks on our signer.

**Two builds reopen one-time keys.** Two builds that search for the digest differently both make valid signatures. But under one seed, they make the same one-time keys sign different digests. A forger who sees the signatures can then graft a tree of its own below such a key, as in the fault attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102). We [compute](../../code/shared/one-time-key-reuse/) a median cost, against the weakest of the reopened keys, of 57.6 bits after one message signed by both builds of our signer, and about 43 after $2^{32}$. [A count on real signatures](../../code/systems/prime-device-spec/thefts.out) gives 57.7 for the first. Grover's algorithm makes each of the forger's searches in about the square root of the calls.

**Mirror keys.** Our message digest omits the public key. So anyone who has seen one signature and its message can make a second key, by replacing one of the 32 leaves of the top tree. Signatures through the other 31 convert to it, as 122 of 128 did in [our test](../../code/signing/recursive-hash-signer/signer.out). With a little more work all of them convert, and the maker can sign too, so a proof of possession would not help. If such a key is enrolled in a shared account beside the original, anyone who sees that member's signature can fill two seats with it. The mirror must be made before the account is founded, which takes an earlier signature, from a reused label or a test. It also needs a seat that no honest member holds, and so a malicious member or a skipped comparison. Single accounts are unaffected. We do not claim strong unforgeability either.

**What is given up.** $S$ can be proved only after signing, and its prover sees the account key, the policy and the signature. On the cycle, up to 16 members can sign, at about a proving step each. The bounded-depth variant checks two signatures per group, so the spread rule of §15 needs eight groups for 16. The number of groups then hints at the threshold, and a member who drops out can force new approvals.

### The device's firmware

Does §7 fit a small microcontroller? [Our firmware](../../code/shared/device-shell/) is a port of the Lean device to C. It runs on [an emulated Cortex-M4](../../code/shared/cortex-emulator/), which models cycle counts and memory, and it has a latch that makes the device hold one message, show it and sign it once. It serves the scanning wallet, on one branch row. A second build puts the same code around the signer of [the proving device](../signing/signer-proof-payments.md) (Appendix H).

| [For a default payment](../../code/systems/recursive-design-specification/firmware.out) | Hash signer | Proving device |
|-|-|-|
| Million cycles, with the self-tests and the checks of §7 | 317 | 94 |
| The same, on slow flash | 504 | 134 |
| RAM in use while signing | 6.3 kB | 16.0 kB |
| Flash | 74 kB | 96 kB |
| Reply | 29.4 kB | 11.6 kB |

The cycles are means, and the first row is for flash without wait states. The hash signer makes two passes here, and takes 468 million cycles with three. The proving device makes one, and takes 138 million in a form that checks itself by a second. A transparent signature takes 343 million. Under the hash signer, RAM peaks at 15.2 kB over all ten kinds of request, without drivers or display. On 51,000 generated requests, honest, hostile and damaged, the firmware [answers or refuses](../../code/shared/device-shell/agree.out) as the compiled Lean device does, apart from 197 that exceed its caps on size. A request can have up to 64 kB, which is room for 94 inputs or 14 payees.

A long request does not fit in that memory, so the device reads it from the host more than once. All the passes must see one request, or the host could have one payment shown and another signed. It is enough to fix the request's length once, to copy each chunk into the device's own memory at every reading, to keep a digest of the first copy, and to use a later copy only if it matches that digest. Two passes then differ only by a collision. Our firmware does this with chunks of 1 kB, and reads 19.6 kB for a default request of 4.8 kB. With the test removed, it [signs a theft](../../code/shared/device-shell/test.out).

**Faults.** The display code is trusted. Our firmware takes two presses, one that unlocks the seed and one that approves. On a single button a double press would approve an unread screen, which is why Appendix A asks for two different gestures, and counts approval only after every page has been viewed. Our firmware accepts the second press once all pages are drawn, and does not track whether each was viewed.

The design does not defend against fault injection. Each test on the device ends in a branch, and skipping the branch after a failed test puts a refused request on screen as a good one. [In emulation](../../code/shared/device-shell/skips.out), one skipped instruction makes eight of ten refused payments appear as the user intended and get signed. It also gets a refused enrollment accepted, which gives one key two seats of a 2-of-3 account. Performing every check twice stops these. With checks doubled, one skip at any of three places still hides a payee of a valid payment, a skip at another place sends part of a spending secret, and twelve others draw part of one on the screen. Inside the signer, a fault can make a one-time key sign twice. Security against the grafting attack above is then 63 bits at [the median](../../code/shared/one-time-key-reuse/), or 54 for the 17 kB signer. Comparing passes does not help against a fault that repeats. In a build with the signer and no other code, [one skipped instruction](../../code/signing/recursive-hash-signer/device_faults.out) in the send loop makes the firmware send words of its seed or subkeys, and a run halted midway leaves the seed in RAM. Section 9 of [the 17 kB signer's page](../signing/stateless-hash-signer.md) discusses faults further.

### Seal and tower

The cycle assumes extraction at any depth. The bounded-depth variant asks what we gain by giving up merging and stacking a fixed number of proofs. [Its own page](../short-proofs/graded-tower-seal.md) has the full account.

For each group a wallet uploads two *wallet proofs*, one of $V$ and one of $S$, and these serve as the stamp in the mempool. The block prover replaces them with one masked proof. That proof also lifts each $V$: it shows that the anchor is one of those in a public table, without showing which. It can be made in two ways.

- **The seal**, the default, [verifies the wallet proofs directly](../recursion/masked-wallet-aggregation.md). With the history proof inside $V$, that makes three levels. A block may carry two seals of up to 1,024 groups each.
- **The tower** verifies the wallet proofs in *batches* of 1,024 groups, and verifies the batches in a *top*. That makes four levels. It is meant for loads above 12 payments per second, and needs different proofs of $V$.

**One hash at a time.** Each level draws its challenges from tagged hash inputs of its own: BLAKE2b for the seal and the top, SHAKE128 for the wallet proofs, and BLAKE3 for batches and history. No circuit computes BLAKE2b, so we can take it as a random oracle and extract the proofs one level down. Then we idealize their hash, and repeat. Each reduction hands the next a larger attacker, so [the lower levels get smaller errors per round](../recursion/graded-proof-towers.md), which Theorem 5(d) lists.

A reduction must also check every junk proof that the attacker sends. To bound that cost, a block proof that is relayed outside a block should carry two *tickets*, proofs of work that take [7.3 kB in all](../../code/recursion/graded-proof-towers/tickets.out). Tickets serve the analysis, and would not stop a flood.

**What this gains.** Extraction terminates, and can afford to lose something at each level. Each ideal model treats a proof's real bytes, whereas at unbounded depth we can analyze only the cycle's non-succinct twins (Appendix D). And if all block provers are honest, no heuristic is needed above the wallet proofs.

Otherwise we use the random-oracle heuristic once per level, and these uses are the *hand-offs* of Appendix D. Only the first has the usual justification, that an attacker who treats BLAKE2b as a black box can simply be run with its calls sent to the oracle (Section 5 of [the theory of such towers](../recursion/short-proof-tower.md)). Lower down, the attacker that we have built contains provers that work on the code of the very hash that we want to idealize. For classical attacks on supply integrity that succeed half the time, the hand-offs together are equivalent to the conclusion within 2 bits, under the assumptions in Appendix A of [the variant's page](../short-proofs/graded-tower-seal.md). What the theorems add is a check of each level's parameters.

The argument also needs our coding theorems, collision resistance (Appendix I), a single shape of history proof, and circuits that force the hash tags. We grant the heuristic case by case, and for these fixed circuits on two grounds. They interpret no program. And whatever the witness, neither a circuit nor the tests of its interactive verifier hash the tagged inputs from which its own level draws its challenges. For the history proof, whose circuit computes BLAKE3, this is not proved.

Only claims about public words pass from level to level (Theorem 5(b)). So the argument does not show that each transaction balances or that every note is spent only once, and it says nothing of liveness or agreement among nodes.

Lean checks a form of each level's bound (`relY_end`, `relSpread_end`) and the passage to the ledger (`span_mixS`). It also sums the levels' errors for one classical attacker, collisions apart (`relY_one`, `relSpread_one`). The sum takes a knowledge hypothesis at each level, which ignores running time. We read it as asking for an efficient extractor that has no seed and gets no new reply from a device.

There are quantum bounds too, under the assumptions in Section 6 of [the theory of such towers](../recursion/short-proof-tower.md) and on the variant's page. They assume more than they conclude, and count the attacker's classical work against its quantum budget. They also need further rules for nodes (Appendix A, *Wallet and policy*, part 5): tickets, a minimum of work in headers, and limits on provers.

**Costs.** The upload is [158 kB](../../code/short-proofs/graded-tower-seal/proofs/wallet.out). [The seal](../../code/recursion/masked-wallet-aggregation/prototype/summary.out) is the shorter for small blocks, with 85 kB for 16 groups against 95 for [the tower](../../code/short-proofs/graded-tower-seal/proofs/costs1.out), and the tower for full ones, with 101 kB for 910 groups against the seal's 152. Appendix F has the seal's times, and the variant's page compares the two. After a new block the seal must be made afresh, and only rarely can the tower keep its batches.

**What is lost.** Strangers cannot merge, and there is no sync service. Relays see each anchor, and can mark a wallet proof. Readers of the chain can tell a default payment's anchor from its expiry, but an honest seal shows them nothing more of the anchors. Suppose that BLAKE2b is ideal, and that each of at most $2^{10}$ provers hedges its randomness with a uniform secret that it uses nowhere else. Then the advantage is at most $2^{-56}$ after $2^{64}$ quantum queries and honest calls. If a prover is cloned or its random generator sticks, repeats show. We then also need collision resistance of SHAKE128, and the bound is $2^{-54}$, becoming vacuous at $2^{82}$ queries and calls.

A verifier takes its parameters from the circuit files, which could ask for less grinding (proof of work on challenges) than the analysis counts. So the files must also pass the mechanical check, which refuses these. That check covers soundness only, and for completeness the seal's programs must be rebuilt from source. Nodes must themselves test the salt, the cap on groups and that no word repeats (§20).

### Relay, templates and fetching

With an 81 kB proof on every payment, a node has to bound what others can make it store and check. Our policy measures all payments in one unit of size, and ranks them in a few classes by fee. Appendix A, *Wallet and policy*, has the exact rules. Of these, consensus covers only the transparent pool's rules, the caps, and the size and time of headers.

**Units and classes.** A payment counts as

```math
u = \max\left(1,\ \text{groups},\ \left\lceil \frac{\text{body bytes}}{3800} \right\rceil,\ \left\lceil \frac{\text{transparent bytes}}{3900} \right\rceil,\ \text{transparent outputs}\right)
```

units, so an ordinary payment is one. Honest blocks take 500 units, or 6.7 per second. Consensus would admit 923 ordinary payments.

The least fee is $m$ per unit. A payment's *class* is $1 + \lfloor \log_2(\mathsf{fee}/(mu)) \rfloor$, up to a maximum of 8. So one unit that pays $m$, $2m$ or $4m$ is in class 1, 2 or 3.

**The mempool** holds shielded and transparent payments together, ordered by class and then by age. It has 2,000 units of room, each of 170 kB. A payment takes $\min(u, 64)$ of them, and a class holds at most two payments with $u > 64$. Payments that share a tachygram or a transparent input id are *rivals*, and only one of them is held.

- **Admission.** A payment must remain valid for three more blocks. Its own and higher classes must leave room for it, both in the mempool and in the blocks before it expires.
- **Eviction.** The newest payments of the lowest class leave first, and that class is closed until the next block. Then evicted payments are offered again, up to 500 units of room per class.
- **Replacement.** A newcomer must be in a higher class than its rivals, and pay all their fees plus $mu$. A larger transparent witness never replaces a smaller one.
- **Strangers' stamps.** A merged stamp must list two or more payments of the node's own *template*, the block that it would mine next, in order of txid. The stamps held are disjoint, and list at most 1,000 payments in all. After each block, a stamp can be replaced once by a longer or lifted one. A further replacement must reach the next power of two in length.
- **Junk.** Sizes are tested first and proofs last. After four failed checks a connection is ignored until the next block. After 7.6 MB of refused payments, it is ignored for payments of that size.

**A miner** fills its template in mempool order, with whatever fits and is valid. At every fourth height a large payment goes first, if the block then pays most. The miner tests the block before mining it. If the test fails, bisection finds a culprit, which is barred for a time. A block may create at most 512 transparent coins and 512 mints, each worth $2^{13}$ base units or more, except for the miner's last coin.

**A node that is behind** names the blocks that it holds above its last final one. The peer sends the first that it lacks: 8 MB of them, or a single block of up to 8.7 MB. If none extends its chain, the node asks an archive.

**A wallet** starts in class 1. It doubles its fee only after a block of more than 436 units, and stops at the signed cap of at most $4mu$. It resends every four blocks, through another node. Each release is delayed by 30 s plus a random time of up to 60 s, and the bytes leave 15 s after that.

**What is proved.** Lean proves the following of one node's rules, for every mempool that they reach from empty (`Reach.inv`), though not of the code that connects them to the network.

1. The node holds at most 340 MB of payments and 64 MB of stamps, and the evicted payments that it sets aside take at most 3,500 units of room (`memory_reached`).
2. Between two blocks, the payments that a class admits take no more room than it and the higher classes had left (`Relay.work`). Every replacement pays as above (`Relay.paid`).
3. Take a well-formed payment of at most 64 units that pays its fee, has three more blocks to live and meets no rival. It is admitted, unless its own and higher classes fill the mempool or the blocks before its expiry to within 64 units (`Relay.admitted`, `Relay.full`). A later arrival evicts it only as a rival that pays as above, or if those classes fill the mempool to within 64 units (`stays`). It enters a template filled in mempool order, unless payments of those classes fill the template or the ledger's rules refuse it after them (`templated`).
4. The block that the miner keeps passes its test, if the empty block does (`tested_ok`).
5. On a fixed valid chain that extends a block held, each honest reply supplies a missing block (`Relay.progress`).

**Where it stops.** The payments that crowd out an honest one need only offer their fees, and may never pay them. Let an attacker send miners 32 small spends in class 1, each of one input, and send relays a rival spend of each input, padded by a long memo to 64 units (the last to 16) and also in class 1. Neither rival outbids the other, so each node keeps the one that it saw first. The large ones fill the relays' 2,000 units of room and are never mined. The blocks are not full, so wallets stay in class 1, and every wallet that cannot reach a miner directly is shut out. The attacker pays $32m$ per block. Filling the blocks themselves would drive wallets up to class 3 and cost $500 \cdot 4m = 2000m$ per block, although a miner can do it for free. A miner that holds blocks back can also fill mempools for free, and payments that arrive meanwhile, or return in the reorganization, must be resent.

Merging by strangers delivers less than the proofs allow. A node takes a stamp only over payments of its own template. So a stamp is refused by every node whose template lacks one of its payments, which is common when demand exceeds a block, and replacing one listed payment, for $2m$, spoils it whole. Miners still fetch and check every payment's own proof, and nobody pays for merging. [The page on relaying merged proofs](../wallets/merged-proof-relay.md) studies other rules, and has no proved cure.

The policy also leaks a little, since a class above 1 marks a retry and a host's resends share one window of time. Junk is metered for each connection, so a peer that reconnects starts afresh. A header dated near the two-hour limit waits at nodes whose clocks run slow, and can orphan what they mine meanwhile. Blocks past the reorganization depth are served only by archives. And a node that was offline takes as final whatever lies 100 deep in the chain that it is shown, which may be a private fork.

## Appendix H. Options, leaks and attacks that win by design

The design makes one choice for each part, and most of them could have gone another way. This appendix lists the alternatives, each with what it buys, what it costs and the page that develops it. It then says what the design reveals, which attacks it allows, and what a chain must settle at genesis.

### Options

The seven options marked "below" have sections of their own. The letters A, B and C mark an option that is only for the bounded-depth variant, the scanning wallet or the channel wallet.

**Proofs and merging.** By default a block proof takes 59.8 kB. We can spend time and assumptions to shorten it. Or we can go the other way, and give up bytes or features to assume less.

| Option | What it buys | What it costs |
|-|-|-|
| A slower block prover (Section 2 of [the commit-first block proof](../short-proofs/commit-first-block-proof.md)) | Block proofs down to [about 47 kB](../../code/short-proofs/commit-first-block-proof/block/times.out) in the same proof system | Up to eight times as long to close a block. |
| Shorter block proofs (below) | 15 to 31 kB | More proving, a second proof system and further assumptions. |
| The 104, 128 and 270 kB variants (below) | The cycle no longer needs our polynomial-multiplier test | Longer proofs, and more proving. |
| A chain of scanning wallets only | Supply integrity no longer rests on the cache and service circuits | No channel wallet, and no cache to get past the cap on notes' ages. |
| [A capped cycle](../recursion/bounded-depth-merging.md) | The depth of nesting is bounded | Extraction is still assumed. Strangers cannot pass on a cut or a lift, and many pairs of stamps cannot merge. There is no cache or sync service. |
| The tower (A; Appendix G) | Less work and fewer bytes in full blocks | A fourth level, and more work and memory in small blocks. |
| [Ranked merges](../short-proofs/short-tower-block.md) (A) | Strangers merge two deep | Eight uses of the random-oracle heuristic, and mempools still keep the wallet proofs. |
| Compaction (A; Appendix A, *Wallet and policy*) | Archives replace the proofs of many old blocks by fewer | Nobody is paid for it, and the original proofs are not checked again. A lost proof or an anchor off the grid keeps a block whole. |
| [No oracle in any circuit](../recursion/merging-cutting-proofs.md) | Merging without the random-oracle heuristic | Each payment leaves [its stubs on chain](../recursion/merging-cutting-proofs.md#what-it-costs), and the tree of merges shows, so we expect the game `agg` of Appendix B to be lost. [The logged design](logged-design.md) takes this route. |
| [A low-degree oracle](../recursion/low-degree-oracle-pcd.md) | Extraction at any depth, in the model of [Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383) | Reading a real hash as that oracle is a heuristic, and merging is slower. |

**Signers and order.** The hash signer's reply is 29.4 kB, and a proof has to follow it. The first two options shorten the reply, and the rest try to win back [signing and proving in either order](../../goals.md#r6). Accounts commit to their keys, so the signers that a chain may use are fixed at genesis.

| Option | What it buys | What it costs |
|-|-|-|
| [The 17 kB signer](../signing/stateless-hash-signer.md) (Appendix G) | A reply of 16.7 kB, in fewer cycles | Fewer bits in the ideal model. |
| ML-DSA inside the proof (B; below) | A standard algorithm, and a reply of 7.3 kB | More proving after approval, and circuits for ring arithmetic. |
| A proving device (B; below) | A single device may approve last, once the txid is fixed | 11.6 kB more on every upload, and more work for mergers. |
| A lattice key shifted twice (B; below) | No wallet proof reads the txid or the signature | 14.5 kB more on every upload, and at most two signers. |

The last two options take other forms in our notes on [hash-based key blinding](../keys/hash-key-blinding.md), [shifted keys at bounded depth](../keys/either-order-signing.md) and [proofs that carry debts](../keys/deferred-authorization-debts.md). Most of these forms still make the prover wait for the txid, some need a live session, and a fault on the device can leak its key.

**Addresses, reads and wallets.** The scanning wallet's addresses can be linked, and it reads the whole chain. Most of these options address one or the other. Those that use private reads rest on key-dependent Ring-LWE.

| Option | What it buys | What it costs |
|-|-|-|
| [Our diversified KEM](../delivery/diversified-kem.md) | Unlinkable addresses under one key | Unlinkability needs Module-LWE with many samples. [A wallet on it](../delivery/one-key-kem-wallets.md) scans more slowly, and its privacy is a sketch. |
| [256 KEM keys](../delivery/trial-decapsulation.md) in place of 8 | Two addresses share a key with probability 1/256 | A slower scan (Appendix G, *The eight-key memo*), and a key once listed must be tried forever. |
| [The fee note as a channel](../wallets/fee-note-channel.md) | Short repeat payments with no counters, and [small reads](payment-layer-costs.md) at low loads | Change can be lost, and privacy is a sketch that leaves out mints. |
| [Virtual actions](../wallets/forgetful-wallet-payments.md) | The same | The spend proof changes, and others can invalidate pending payments. |
| Lookup tags (below) | Megabytes per day in place of hundreds | Whoever holds an address sees the payments to it, and credit takes hours. |
| Hosts that validate (below) | Invalid blocks no longer mislead a wallet | Every old proof, and a node's state. |
| [A stronger sync service](../sets/absence-proof-merging.md) (C) | A service without keys extends, merges and lifts proofs of absence | It mainly saves reads, and is fixed at genesis. Its privacy is a sketch, and misses the target of Appendix C: waits show a bit of a note's age, and decoys link sessions after a loss, an upgrade or a clone. |
| Joint bundles | Several payers fund one bundle | No theorem bounds what a co-payer can take (Appendix I), so the option is off in every branch row. |
| [Several accounts in a bundle](../wallets/co-funded-bundles.md) | The same, through rules on devices | Twice the bytes. Only safety is proved, and a restored co-payer can pay twice. |
| Shop keys (an idea) | A short key [issues addresses and sees receipts](../../goals.md#r40) | Together with one proving job, it shows all spends. |
| Disclosure proofs (an idea) | Proof of control, of receipt, or that a payment was signed, though not that it was paid | One more proof, off chain, and new firmware. |

### Hosts that validate (option)

The wallet program's host checks headers and their work, and no proof or signature. Verifying every block proof would stop altered bundles, for [69 MB more per day](../../code/systems/recursive-design-specification/options/options.out) and 25 GB for each past year. It would not stop replays, second spends within the window or false mints, which the rules of §12 and §15.1 catch outside the proof. A host that applies those rules as well refuses every invalid block. It then holds a node's stored words, [39 to 79 MB](../../code/systems/recursive-design-specification/limits/limits.out) for each payment per second, and it must start from genesis or trust a checkpoint.

Neither helps against a valid private fork, which can still make the wallet pay twice (Appendix I), so the wallet's waits must stay. A second source of headers exposes such a fork if it is honest, and can serve one if it is not. What a validating host's timing leaks is open.

### Lookup in place of the scan (option)

With [private lookup](../delivery/private-batch-lookup.md), a wallet that still needs nothing but its seed reads about 8.5 MB per day at three payments per second, where the scanning wallet downloads 591 (Section 8 there). A new memo version frees 8 bytes inside each entry for a *tag*, which the payer computes from a nonce and the payee's public KEM key. It adds no bytes and no rule for nodes. The wallet downloads 11 bytes for every payment, tries its 4,096 keys on each, and fetches the matches by private reads from a single server. That server must supply the *tie*, a hash-based proof that its data follow from the block headers, so that a false row should fail whatever the wallet asked for.

**What is proved.** Given the tie, Theorem 5 of that page shows that reads reveal only ranges of blocks, sizes, replays and aborts. It assumes key-dependent Ring-LWE, secure hashes (some as random oracles), valid blocks, correct circuits for the tie, good randomness and fixed timing, and that the blocks and the keys that the wallet may ask for are fixed before the tables are salted, while the sets of rows that it may ask together do not depend on the tables' random code. The wallet's session rules meet its part of that last condition, under the hypotheses of Theorem 6 there and with a cache that only honest hosts wrote (Proposition 2 there). Chance matches add an error of about $2^{-23}$ for each send and each header that the attacker can try. The tie's soundness is [proved on paper](../delivery/keyless-window-tie.md), under nested uses of an extraction assumption and the soundness of its recursive step. The bound on what the pattern of reads leaks is a conjecture, with AES as an ideal cipher and error terms that reach about $2^{-10}$. Theorem 6(a) there, with F1 of [the payment protocol](../wallets/flat-lookup-payments.md), shows that a full scan finds every approved and mined payment to an honestly issued address whose fingerprint was compared, given witnesses and apart from hash breaks and decryption errors. Theorem 6(b), with F2, shows that the scheduled reads find the same payments if all answers are true, only honest hosts wrote the cache, at most 16 entries share a nonce, and honest servers keep archives. Both parts take the wallet's birthday as true, and need devices, readers and tables to agree on the chain's identifier, its memo versions and the kinds of seed.

**What is lost.** An address holder sees every payment to that key, including those made by scanning wallets. Together with the server, and for a few fees, a holder or payer can learn the wallet's network address, its receipts or some of its spends. A server that has seen a dropped send can find the network address without either, by grinding words into an epoch tree (Appendix B of [the lookup page](../delivery/private-batch-lookup.md)). Among 75 addresses, some two share a key with probability [about 1/2](../../code/systems/recursive-design-specification/options/options.out). Ties come in fixed sizes, so [7 blocks](../../code/delivery/keyless-window-tie/hash/capacity.out) of the worst junk that we tried at three payments per second, or 4 at ten, leave a window of 512 with no tie, and wallets must then wait or scan. Payments are credited after hours, a copy of the wallet can repeat a payment without warning for about 12 hours, a retry after a dropped send waits about two days, servers are unpaid, and funds now rest on the tie as well. Public addresses, deposits and shared accounts still need a scanning seed. The memo version, a field in the seed for the kind of wallet, AES on the device and a cap of 32 groups must all be fixed at genesis.

### Standard ML-DSA inside the proof (option)

A key that stays hidden inside the proof needs no rerandomizing, so the device [can use a standard signature](../signing/stock-mldsa-proof.md). It signs with ML-DSA-87, as in FIPS 204, and replies with 7.3 kB. The host verifies the signature in a private inner proof, and a step of the cycle verifies that proof where it used to verify a hash-based signature. The circuit caps rejection sampling below the standard's limits, so a rare valid signature has no proof (Theorem (e) there). The proofs that are sent grow by 24 bytes. *Form X* proves the expansion of the public key into its matrix. In *form Y* the account commits to the matrix itself, unchecked, which is cheaper, but recovering the account then needs the same expansion code, bit for bit. Section 5 of that page has the costs.

**What is proved.** Call it a theft if a note credited to an account with threshold $t$ is spent, although fewer than $t$ of its seats are malicious or have approved that transaction. Theorem (a) there reduces a theft to a break of a hash or a PRF, or a forgery of ML-DSA with the real SHAKE, at a loss linear in the number of keys. It assumes extraction, from the inner proof too, correct circuits, validators that evaluate the new constraint matrices along with the old, that our ledger theorems hold for any signature test, and devices that are neither faulted nor timed. It counts seats, of which one key can fill two, and leaves out keys held on hosts. That nothing of the key shows rests on hypotheses about the circuits and on a heuristic step (Theorem (d)). By Theorem (c), supply integrity comes to depend on the code that folds and evaluates the new constraint matrices, and [a split fold](recursive-lattice-authority.md) removes that dependence. Either way, supply needs our ledger theorems to hold for any signature test, and circuits that use the inner proof's output only as a signature test. The Lean theorem on the verifier, extraction for the cycle's twins (Appendix D), [the hiding theorem](../zero-knowledge/proof-cycle-node-hiding.md) and the theorems on device and wallet do not cover the option.

**What is lost.** Proving still follows approval, and the device needs randomness. A bug in its key code can leave a member unable to sign, or let others sign for them, and still pass its self-test. The inner proof shows the key and the signature, so it must stay with the prover of $S$. Transparent spends keep their 17 kB signatures, and neither the bounded-depth variant nor the shorter block proofs support the option.

### Either order by a proving device (option)

A hash can blind a key, as [Bellebaum](https://eprint.iacr.org/2025/1193) shows, and [we can bring that idea to the cycle](../signing/signer-proof-payments.md). Appendix A, *The cycle, and either order*, has the rules, which bind the whole chain. The device signs under a blinded key $u$ with a *key proof*, and the host proves the *link* between $u$ and the account. Once the txid is fixed, a single device can approve before or after its host proves. This lasts while the anchor and fee stand and the host keeps the link in memory, which by default is [33 to 40 blocks](../../code/signing/signer-proof-payments/theft_steps.out). Shared accounts, and keys held on hosts, still prove after approval, and send a dummy key proof. Appendix G, *The device's firmware*, has the device's costs.

**What is proved.** Circuits compute the very hash that key proofs use. So the option's page assumes that key proofs are unforgeable and hiding under the real BLAKE3, and that extraction works beside a signer that makes them, and no figure for security follows. Given also correct circuits, validators that compute every word from one parsed body, fresh seeds, and devices that follow the rules without faults, a theft needs a collision, a break of a PRF, a forged key proof or a failure of extraction (Theorem 1 there). A seat counts as malicious unless an uncorrupted key enrolled there, even if it holds a copy of one. Apart from repeats, $u$ and its key proof look like those of a fresh key (Theorem 2 there). That needs witness-indistinguishable steps, good randomness, no faults and true digests of the signing code, and the plan's file, its link, the request and the reply must stay unseen and unaltered. Anything encrypted under the seed counts as seen. The step to privacy of the ledger is a sketch, for one signer per account and no rollbacks, and leaves out opened plans and timing.

Lean proves a weaker form of Theorem 5(c) for this option (`recU_chainO`), for every large enough bound on a note's reads. One hypothesis is a mechanical check of the consensus parameters and the 15 circuits. Because the check fixes the key proof's program, which holds the hash constants of one test network, the theorem covers that network only. There, Lean proves the parameter part (`uTab_test`), and the circuit part passes as compiled code. The theorem takes the extracted tables and logs as given, assumes that devices sign only on approval, and has no instance that meets all its hypotheses at once. By a sketch, the games of Appendix B for order, aggregation and full delegation are lost (Section 8 there).

**What is lost.** Every payment carries 11,568 bytes more in the mempool (14%) and 32 more on chain, and merging is slower. In return, single devices move one step, which the delay before release would have hidden anyway. Relaying needs three more rules. By one of them, relays and block provers refuse strangers' merges of key proofs, since strangers could list one key proof in each and so multiply the block prover's steps. Faults on the device remain open. In Zcash, a signature under a *binding key* ties a bundle's value commitments to its txid. Nothing plays that part here, so $t$ leaked keys, with the job handed to the link's prover or a shared account's request, can move a payment's groups to any txid. The link's prover sees the account, the quorum and the txid, and can reissue the link under another $u$. Replies, memory and files tell a single account from a shared one, and a malicious device can leak its seed in its key proof, unless the host verifies that proof inside the link.

### Either order by a lattice signer (option)

With a lattice key we can follow the curves more closely. The host shifts a signer's public key at random, and proves in a link that the shifted key belongs to the account. The device signs under the shifted key, in the clear. Whoever first merges the payment proves that the signature verifies, and drops it. We [shift the key twice](../keys/either-order-under-recursion.md), so that one shifted key can serve for many messages. Then no wallet proof needs to read the txid or a signature, and the device draws no randomness, keeps no count and proves nothing. Every bundle carries two such keys with their signatures, 14,496 bytes in the mempool, and 32 bytes per group on chain. That page has the times, under *Costs*.

**What is proved.** With ideal hashes and one uniform matrix for all keys, and given witnesses, a forgery solves Module-LWE or SelfTargetMSIS at the parameters of ML-DSA-87 (Appendix B there). It is not a reduction to ML-DSA itself. In the same model, a link to an honest account, together with valid signatures on the payment under the linked keys, needs a threshold of seats that are malicious or have approved it, and under Module-LWE the signatures of plans whose randomness and link witness stay secret hide their key. All this assumes devices without faults. The result on links treats a host that holds a member's key as a device, so such a host must make the device's checks and take the user's approval. The result on hiding covers the shifted keys and signatures, and hiding the link is the proof system's job. On a ledger these results also need extraction, correct ring circuits, the same games with the real SHAKE and fresh seeds, validators that compute every public input from the body, signing trials that take a fixed time, and builds whose names fix their code (Appendix A there). Whether Theorems 5(c) and 6 carry over to these circuits is open. Supply integrity comes to rest on the ring code too, unless the circuits have [a split fold and typed outputs](recursive-lattice-authority.md).

**What is lost.** The option needs a lattice key in the leaf from genesis and one account per bundle, and it limits thresholds to two. The wallet of Appendix A makes a new plan whenever the memo changes, so it gains little without new rules. Proofs wait until the quorum is chosen and one host has each signer's 6 kB of key material. Approval waits for the host that plans and for the names of the signers' builds, and if a signer drops out the plan must be made again. The link's prover can recognize the jobs of one account. A firmware update or an absent member between two versions of a payment reveals how the account is held, and a malicious device can send out its seed in a signature. The signer is deterministic, so a replayed request with one fault can reveal its signing key, by the technique of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355).

### The cycle's coding step at three radii (option)

A [hash-based proof](../../06-short-proofs.md) opens a few positions of a committed word to test that it is close to a Reed–Solomon codeword. The larger the distance, or *radius*, at which the analysis can still extract, the fewer positions it must open. The 81 kB variant owes its size to our [polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) (Appendix A, *Parameters*). [Three larger variants](../short-proofs/self-verifying-proof-coding.md) send the last folded message in the clear instead, and need only mutual correlated agreement ([Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586)), at one of three radii. Section 5 of their page has the times.

| | 81 kB | 104 kB | 128 kB | 270 kB |
|-|-|-|-|-|
| Radius | Multiplier test | Johnson | Cube root | Half the distance |
| [Mergeable proof](../../code/short-proofs/self-verifying-proof-coding/search.out), kB | 80.9 | 104.2 | 127.9 | 269.7 |
| Block proof, kB | 59.8 | 65.6 | 107.5 | 212.1 |
| [Most stamps in a block](../../code/systems/recursive-design-specification/options/options.out) | 32 | 31 | 19 | 9 |
| Proofs that one step can merge | 64 | 64 | 32 | 16 |

The cube-root radius gives the smallest variant whose coding fact has a proof of a few lines (`Cube.cube` in Lean). The two largest variants need new history and service proofs. The 270 kB variant also exceeds the relay's size limits for small payments and short lists.

Theorem 5(c), with all its limits, covers the 104 and 128 kB variants and not the 270 kB one (section 6 of the variants' page). Trusting Lean's compiler, the mechanical check's tests of the circuit files [pass](../../code/shared/recursive-proof/checks.out) on both, where they skip two tests that the theorem does not need. The 128 kB variant also has [a Lean statement of its own](recursive-design-theorem.md). Proposition B of the variants' page carries the results on hiding over to all three, on paper and under their own hypotheses. The Lean passage from extraction for the twins to the ledger (`endLedger`) covers only the 81 kB variant.

The cycle's 16 circuits verify only one another and [the history and service proofs](../short-proofs/recursive-inner-proofs.md), which do not use the multiplier test. But the bounded-depth variant and the proving device still need it, and the shorter block proofs need a test of the same kind. Appendix A, *Parameters*, and the options' pages give the weaker guarantees that published coding bounds leave them. For terminals we have no such figure. At every radius, only the coding step changes. Recursion and the inner proofs' uncommitted wires remain heuristic.

### Shorter block proofs (options)

A block proof is never merged again, so no circuit has to verify it. We are therefore free to make it in a second proof system, tuned for length, and to leave the cycle and its mergeable proofs as they are. [A *commit-first proof*](../short-proofs/commit-first-block-proof.md) proves the block's circuit directly, in 28 to 31 kB, and so does the *four-layer proof* of the same page, which commits to fewer wires. [A *terminal*](../short-proofs/recursive-backend-block-proof.md) proves, in one or two further layers, that it knows the Merkle openings instead of sending them, and takes 15 to 18 kB. [Tachyon's block proof](../../code/shared/tachyon-sizes/) takes 17.7 kB. Section 3 of [the survey of short proofs](../short-proofs/short-hash-proofs.md) tabulates sizes, times and added assumptions. The work must be redone after a rival block.

**What they rest on.** Supply integrity, spend authority and privacy against those who build the chain now rest on the second proof system too. It relies on our [projected-quotient test](../short-proofs/projected-quotient-testing.md) and on up to four more uses of the random-oracle heuristic. Each use assumes that no circuit or other ledger code makes the hash calls that it treats as an oracle. The commit-first proof stays with the cycle's hash, the four-layer proof adds SHAKE128, and the terminals add BLAKE2b as well.

The analysis of a short proof ends with a satisfying assignment of the block's circuit. Theorem AS on [the default proof's completeness](../short-proofs/seal-completeness.md) leads from there to accepted default proofs, and extracts from them under Assumption (E) of [the end-to-end argument](recursive-design-end-to-end.md), which asks for tables where Theorem 5(c) asks for a list of calls. It covers events that public data decide, devices that send no proof and chains that span no upgrade. It needs circuit files that conform to the protocols, a heuristic about the default proof's challenges and five facts about the programs and their files, and the assumption must cover the reduction itself. Section 6 of the commit-first proof's page has other routes for that proof, one of which adds no heuristic and restates a conjecture on the cycle's twins (Appendix D). We know no implication between the two forms of that conjecture. For the two direct proofs the results bear only on supply integrity. For terminals, Section 5.3 of their page also reaches spend authority, on chains that span no upgrade and with no figure. Lean extends Theorem 5(c) to chains with the commit-first proof on top (`fc_chainN`), given a log of hash calls that amounts to extraction.

The commit-first proof commits to every carry, so that each wire of a hash call is an XOR of committed bits. Like the default, it has one level of products above them. The four-layer proof has four, and the three layers of a terminal have 2, 2 and 8. We have no proof that any of these escapes the attack of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) on uncommitted wires.

A short proof shows no more than the mergeable proof that it wraps, but we count on no hiding from it. The two direct proofs are public functions of the mergeable one, so whoever holds that can recompute and recognize them. The block prover must therefore rerandomize the mergeable proof first, and keep the result private.

**Rules for nodes.** A branch row must fix the number of layers and two circuit digests: the short proof's, and the cycle's, which is taken on trust. Nodes take the list and the anchors from chain data, test for repeats, cap the proof's length, and check the header before the proof. No txid or mempool key may depend on the proof's bytes. Hash tags need a registry, and new circuit files are admitted only after their tests run again.

### What observers see

A proof can hide its witness, but a payment also has a shape, a time of sending, and helpers who see parts of it. Most leaks come from these. For example, a payment with two inputs, a payee and change has four actions, and so has one with one input, two payees and change. The target leakage of Appendix C lets that count show, but not its split into inputs and outputs. Yet the scanning wallet needs a group for each payee, so the second payment is padded to two groups, and anyone can tell them apart.

Theorem 8 proves that symbolic models of all three configurations exceed that target. It also bounds some leaks, but none for the channel wallet, an active sync service, signing in either order, stolen disks or attacks on padded payments.

Here is what each observer learns beyond the target, by the rules of Appendix A. No theorem says that the list is complete. In this section and the next, an item holds in all three configurations unless it names one, and "the scanning wallet" includes the bounded-depth variant.

**Anyone who reads the chain** knows that each bundle comes from one account, and sees the order of the two words in each pair. A lift into the next epoch shows the bundle's own epoch.

- A mint shows its value and its payer. One key links an account's transparent spends and shieldings. Transparent change comes last, and a remainder too small for change goes into the fee.
- The inputs of a refused request lead the next payment, which can add a group.
- The scanning wallet's expiry dates an approval to within 8 blocks, and long approvals form a visible class. In the bounded-depth variant, thresholds above two also show.
- The channel wallet repeats its first tag when a channel is stuck, and links two bundles when it reuses a number. Action counts give away its cancellations and splits. Its posts stand out, and requests for addresses can time them. Their size counts past payments and *dust*, the tiny notes that anyone can send, so a payer can link addresses.
- On the cycle, whoever holds the mergeable proof inside a block proof can recognize it there, unless the block prover first takes a fresh step. That step is a duty, which consensus cannot force.
- Two rarer cases leak one bit each: two block provers who wrap the same lone payment, and, in the bounded-depth variant, a stranger's proof whose anchor is off the grid.

**The mempool** also sees refusals and retries. A raised fee marks a retry, and a repeated pair marks a spend. To avoid paying twice, a new plan reuses an input of a lapsed or dropped approval, unless the user waives this. That rule holds until the old approval has been impossible to mine for 100 blocks, or in the channel wallet until it is voided. A payment whose version is about to lapse with its epoch shows the next epoch's words up to 6 blocks early, and we have not shown that a late retry is unlinkable. The bounded-depth variant exposes each wallet's proofs and their first anchors, and on the cycle a lifted stamp names a block.

The random delay before sending hides only the work that fits inside it. A late payment says something about the age and number of its inputs, or shows that its proof was delegated. A delegate can also time its reply to learn one bit per version about the host's speed. And the pattern of sending shows: queued payments follow one another, resends leave together, and each try avoids the node of the one before.

**Provers and hosts** see secrets outright. The prover of $V$ sees a whole group, even if it was hired only for the outputs or the proofs of absence. It sees the change, the fee cap, the deadlines and a word that links new plans of the same shielding, but no payee's key (§2). A job that spends a mint reveals the nullifiers of all mints to that address. So such jobs must not be delegated, and each mint needs its own address. The prover of $S$ sees the signing policy, the txid and the account key, which ties all the account's addresses together. Callers who share a prover on the cycle can time what it has merged.

A host gets all the viewing keys at each start, and the device's replies show their timing and any refusal. A shared account's member list and the channel wallet's cache both amount to viewing keys. Whoever overhears an input's name (§7) can find that note in the tree. Our prover does not run in constant time, so other code on the host's machine can try to watch it. Filling the witness [branches on secrets](../../code/shared/recursive-proof/README.md), and the x86 build without GFNI also reads tables at addresses taken from witness bits.

**A block server** sees when a scanning wallet connects, which heights it asks for, and when it restarts or rescans. A wallet that loses its view of the chain starts again from its birthday, and so shows it. A slow or dusted host shows its load, so a payer who works with the server can link an address to a client. This is a leak of the kind that [Tramèr, Boneh and Paterson](https://eprint.iacr.org/2020/220) describe, and equal requests are proved only in a model where work takes no time (Appendix G, *History and sync*). An active server can hold back the newest blocks, which marks the next payment's anchor and expiry. With one mined or orphaned block it can test whether a nullifier is the wallet's.

**A server for private reads** sees the size class of a channel wallet's session, its transparent coins and, at a restore, the ages of its notes. Copies of a tag force reads in the clear, which identify the session. One liar can void any session in which it takes part, and a liar who works with the sync service can identify mined spends. Two liars can hide entries, show spent notes as unspent, test what the wallet needs, and bring about a second payment.

**The holders of addresses** can compare their KEM keys. Two addresses of a scanning wallet's account share a key with probability 1/8, and about 22 requests for an address reveal all eight keys. We assume that a payee cannot craft a key that links its payers.

### Attacks that win by design

Some attacks follow from what the rules set out to allow, and would work against a flawless implementation. Appendix I has those that come from gaps in the rules.

**An approval outlives its proof.** We want [a payment to be proved again without a new signature](../../goals.md#r7). So a past prover or a restored host can revive an approval, raise its fee to the cap, or run it on two forks. It can also prove it in a new epoch, which shows which actions are spends, since only their words change. With the scanning wallet this power lasts 39 to 46 blocks, or 11 to 14 days for a long approval. With the channel wallet it lasts until an input is spent or the chain upgrades.

A short life has its own price. Whoever delays a scanning wallet's payment past its expiry voids the approval. The wallet can count it as dead only 100 blocks later, about three hours after the plan was made, and then only barring deeper forks.

**A second approval is a second payment.** The device remembers nothing, so it cannot tell a retry from a new debt. The user can pay twice by approving again after a restore, on an older or mixed disk, on a second or malicious host, or by telling the wallet to go on despite an earlier attempt. The same goes for paying from another account to a fresh address of the payee, and for a new round of approvals in a shared account. No game or theorem here prevents it, and [after lost state a retry must link itself to the first attempt or wait](../wallets/paying-once.md). A channel wallet that is restored, rolled back or cloned shows no past payments at all. It also repeats tags and addresses, and can be forced into a full scan.

**A predictable choice of inputs can be watched.** The wallets spend their oldest note first, so that a retry from a restored wallet tends to collide with the first attempt. It is no guarantee: it fails if, for example, that note is busy in another plan, set aside or too old. The same rule lets a payer mark a payee. The payer plants notes worth more than the fee cap, and when one of them leads, a payment that needed two inputs takes a third. It then shows two groups and pays a double fee. In the channel wallet, each planted note adds an input to one payment. This is a form of the dust attack of [Biryukov, Feher and Vitto](https://doi.org/10.1145/3319535.3345663) (CCS 2019).

**A viewing key can also write.** The keys that decrypt a wallet's records also authenticate them. Their holder can plant false receipts for other viewers, and false records of payments sent among the account's own spends. The holder can read a channel wallet's sends, and forge its posts, which hides notes until a full scan. A holder who can also write to the host's disk makes the host malicious until a clean restore, although nothing is stolen without an approval.

**A wallet can be stalled.** Editing a scanning wallet's history files makes it set notes aside until a rescan, which servers see. A malicious host can name a channel that was never opened, and the payment stays hidden from its payee, with no rule that repairs this. Time alone freezes a note at 160 years, since the ages in a group (in our wallets, in a whole payment) cannot sum to more. The note then waits for an upgrade in the bounded-depth variant, and on the cycle for a wallet that chains history proofs.

**Full blocks shut a wallet out.** Miners can fill blocks for free. Others can cheaply fill the relays' mempools, with large payments whose inputs they also spend directly through miners (Appendix G). Blocks filled to their caps cost a scanning wallet [7.3 GB per day, or 10 GB with the proofs](../../code/systems/recursive-design-specification/limits/limits.out). Appendix G, *The channel wallet's costs and faults*, prices junk for the other wallet.

**Signers and upgrades are trusted.** A second, different build of our hash signer reuses its one-time keys (Appendix G, *Hash signer*). A weak signer admitted by an upgrade opens every account.

### Parameters fixed at genesis

A chain on the cycle has to settle the following choices before its first block. Some fix a format for the life of the chain, because old notes and accounts depend on it. Many change the *circuit key*, the hash of the circuit files that the cycle's proofs carry, and with it the circuit digest, which also covers the code. A few are only policy. The prices follow the table, row by row.

| Row | Choice | As specified | What a change touches |
|-|-|-|-|
| 1 | Proof size | 81 kB | Circuit key |
| 2 | History of old notes | An inner proof | Circuit key; for one option, the epoch trees |
| 3 | Cache and service circuits | All five | Circuit key, if any is dropped |
| 4 | Signer | Our hash signer | Circuit key; every account's keys |
| 5 | Signer's digest | Omits the public key | Circuit key; every account's keys |
| 6 | Nullifier hash | Split in two | Circuit key; fixed for the chain's life |
| 7 | Trapdoor constant | A hash value | Circuit key |
| 8 | What the circuit key hashes | The circuit files | Circuit key |
| 9 | Edits to the statements | None | Circuit key; consensus rules |
| 10 | Prover's randomness | Seeded | Circuit digest; for a longer salt, the key |
| 11 | Padding | Follows the payees | Wallets only |
| 12 | Opaque memos | Refused | Firmware; branch table |
| 13 | Memo mask and caps | The mask omits the descriptor, and each part of a block has its own cap | Formats |
| 14 | Relay | Miners fetch every wallet's proof | Policy; the key, if mergers are paid |

Three of the options above are also fixed at genesis: lookup tags, shop keys, and the two rules for wallets and devices that prepare for [several accounts in a bundle](../wallets/co-funded-bundles.md). So is the derivation of keys from the seed. Each network needs circuit digests of its own.

Several rows bear on [our privacy game](../zero-knowledge/privacy-game.md). Even an idealized wallet passes that game only under added *clauses*, each of which forbids the attacker one way of telling two payments apart. Four concern us here. *Age* excludes inputs too old for one history proof, and *Ground* excludes bundles with no input. *One owner* excludes inputs from two accounts, and with memos it becomes *Own inputs*, under which they must be the payer's. *Shared keys* excludes linking addresses by their KEM keys.

**1. Proof size.** The 128 kB variant uploads 47 kB more, and [proves for more than twice as long](build-timings.md). In return its coding step needs only the cube-root bound. That is better evidence for extraction, which remains an assumption. A block then holds 19 stamps in place of 32, and the proof of hiding is on paper only. The relay allows a stranger's stamp 64,000 bytes for each payment that it covers, so the proof of a merged pair fits its 128,000 bytes with 120 to spare. The same sizes can be had on [plain BLAKE3 calls](../short-proofs/plain-hash-calls.md) in place of keyed ones. But Lean does not cover that form, and it adds [three assumptions of its own](hash-modes.md). [Further steps](../short-proofs/shorter-proofs-priced.md) shorten the proofs again.

**2. History of old notes.** The history proof comes from a second proof system, which is fast because it leaves Keccak's rounds uncommitted. So we must assume that its proofs extract too. Proving the same reads from committed tables on the main prover would avoid that, at a cost in time. A third way is to hash the epoch trees with BLAKE3, and make each history read an ordinary part of the cycle, as [the prime design](prime-design.md) does. This drops the history proof, its rare aborts and twelve-round Keccak, and needs no new prover. But a step has room for far fewer reads, so older notes need chained cache steps, whose number shows the note's age in the proving time. Theorem 5(c) is not stated for such circuits.

**3. Cache and service circuits.** The scanning wallet runs none of these five, and the sync service as specified loses the privacy game. A chain could keep just the three cache circuits and let wallets chain them. That lifts the cap on age at no cost in bytes (Appendix G, *History and sync*). A sketch for ideal proofs, in Section II.3 of [the privacy game's proofs](../zero-knowledge/privacy-game-proofs.md), says that it also removes the clause Age. Lean's theorem on supply integrity covers chained caches (`rec_all`), under what Theorem 5(c) assumes of cache and service proofs. The price is [outsourced sync](../../goals.md#r23), and whether a service can be added later is open. [The stronger service](../sets/absence-proof-merging.md) could be included from genesis, with either of the first two forms of history.

**4. Signer.** Accounts commit to their signing keys, so an existing account can move only to a scheme whose keys its leaves already hold, as they hold the proving device's token keys. Besides the two signers above that free the signing order, there are four that are checked inside the proof: [our hash signer](../signing/recursive-hash-signer.md), [SLH-DSA-128f](recursive-design-exchanged-parts.md), [ML-DSA-87](../signing/stock-mldsa-proof.md) and [our AES proof signature](../signing/aes-proof-signature.md). They are not all at one security level, and [Chapter 4](../../04-signing.md) compares their costs.

With each we assume extraction in the presence of a signer. The two standards replace our parameters with public ones. Our hash signer has a reduction, but it is sized for $2^{64}$ signatures per key, which nothing enforces, and all its builds must agree bit for bit. The AES signature has no cap per key, its bound outside the circuit being vacuous only near $2^{120}$ signatures in all, and it tolerates different builds if each is named. But its unforgeability inside a circuit is assumed, and [faults on the device can reveal its key](../signing/aes-proof-signature-faults.md).

**5. Signer's digest.** Our hash signer's message digest omits the public key. This allows the mirror keys of Appendix G, *Hash signer*, with which one member's signature can fill two seats of a shared account. Refusing equal public seeds at enrollment would stop them. So would hashing the key into the digest, at one more hash call per signature. For another call, the signer could read BLAKE3's output 32 bytes at a time, and drop our assumption on its 64-byte read. The signer's proofs do not cover these changes. Nor do they stop a reused label from leaking a viewing key, since a stateless device cannot test that a label is fresh. [Founding by a setup payment](../wallets/paying-once.md) is another approach.

**6. Nullifier hash.** The history proof starts from the middle of a BLAKE3 computation (§13), and that this is safe is an assumption of ours. [Computing the whole hash](../short-proofs/plain-hash-calls.md) removes the assumption, and lets Lean's theorems speak of collisions between whole messages. It widens the history proof, and on plain calls the shapes of the 81 kB variant would then have to be retuned.

**7. Trapdoor constant.** The simulation trapdoor is a 32-byte preimage of a 64-byte constant, which is hashed from $\mathsf{chainid}$. A constant drawn at random has such a preimage with probability at most $2^{-256}$. The same draw serves privacy, by Theorems 12 and 13 of [our analysis of hiding](../zero-knowledge/proof-cycle-node-hiding.md), under their unproved hypotheses on the circuits. But whoever picks the constant could plant a preimage, so the draw needs public randomness.

One could also keep the trapdoor in one circuit rather than twelve, or drop it altogether. Without it, supply integrity needs one assumption fewer. But a simulator must then search for a hash collision, so privacy needs PRFs that withstand well over $2^{128}$ calls, which is not a standard assumption. Section 5 of [the lifting of ledger privacy to real proofs](../zero-knowledge/ideal-real-privacy-lifting.md) treats both ways. For this design both are open (Section 7 there), and would need the change note to hash its epoch and nonces to hash a spend key.

**8. What the circuit key hashes.** The circuits' settings come from the branch row, and lie outside the key. If the key hashed them too, with the branch and the fixed parameters (§16), it would name the settings that the mechanical check of Theorem 5(c) reads. The settings would have to be fixed first, and each upgrade would void cached history proofs, as it does now. Wallets that keep caches would rather have branches share one key, whose safety is an open question in Appendix G of [the graded tower and the seal](../short-proofs/graded-tower-seal.md).

Two smaller changes belong here. Starting [the inner proofs](../short-proofs/recursive-inner-proofs.md) from the key would end the duty, which no circuit checks, to pick a new constant whenever their constraints change. Restricting the closing step would stop a block proof from showing which kind of step it wraps.

**9. Edits to the statements.** Accepting bundles with no input and no value should remove the clause Ground, but wallets would then have to test nonces themselves. Giving each action its own owner should remove One owner, at the risk of theft by a co-payer (Appendix I). Neither removal is proved. [Our study of paying once](../wallets/paying-once.md) prices two more edits. Binding an approval to a prefix of the chain adds 65 hash calls to a group, and hanging notes in the tree of txids adds 68. All four edits alter circuits that carry funds, and the theorems of Appendix D cover none of them.

**10. Prover's randomness.** With true randomness, [hiding](../zero-knowledge/proof-cycle-node-hiding.md) needs three unproved hypotheses in place of four, since (D), on seeded randomness, goes. True randomness would be needed in the last masked step of whatever leaves a host or enters a block proof, so mergers and miners pay too. An attempt draws [25.7 MB, or 67 MB](../../code/systems/recursive-design-specification/options/options.out) in the 128 kB variant, most of it a salt of 64 bytes for each column of the first code. Drawing it from the operating system takes [about 0.07 s or 0.2 s](../../code/systems/recursive-design-specification/options/randomness.out) on one core.

Cloned machines could draw the same bytes, and their proofs would then leak. To guard against that, each attempt can hash its bytes under a secret key, together with all else that it reads, including the circuit, the statement, the witness and the attempt's number. Theorem 8 of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) proves such a hedge for another prover, which hashes twice so that the bytes stay uniform, and carrying it to this one is open. Separately, a longer salt would improve on the statistical distance of $2^{-116.7}$ per step, but five of the 81 kB variant's circuits have no room for it.

**11. Padding.** We saw that the number of groups can give away the number of payees. A wallet can hide it up to a bound. It fixes a number $k$ of memo entries, and pads a plan of $n$ actions, change apart, to $\max(k, \lceil (n+1)/4 \rceil)$ groups. Where $k$ is that maximum, Theorem W in Section II.5 of [the privacy game's proofs](../zero-knowledge/privacy-game-proofs.md) covers a simplified wallet that pads so, under the added clauses and with ideal hashes, proofs and KEM. Even $k = 2$ doubles nearly everything. A payment takes [4,384 bytes in place of 2,272](../../code/systems/recursive-design-specification/options/options.out), and four steps in place of two. Scans double, and honest blocks, which stop at 500 groups, carry 3.3 payments per second in place of 6.7.

**12. Opaque memos.** Our device signs only memos that it can recompute. It could sign any bytes, which would keep [the core blind to payment protocols](../../goals.md#r22) and save up to 1,920 bytes. Such payments would need no clause Shared keys (Theorem R of the same proofs, in the same kind of model). But they would be a visible class, and would need device rules of their own. The device would no longer ensure that the payee gets the note, that change comes back or that the seed restores it.

**13. Memo mask and caps.** If a malicious payee's key could make ciphertexts repeat, one of the memo's masks would repeat too. Hashing the bundle's last descriptor into that mask prevents this at no cost in bytes (Appendix A, *Memo*). Theorem D of [the privacy proofs for this design](../zero-knowledge/recursive-privacy-liveness.md) covers the change in its own game, with ties between entries broken in the payees' order. In the privacy game above it is unproved. One byte budget for all the parts of a block would lower the cost of junk blocks, whose caps now add up.

**14. Relay.** Under our rules, miners fetch and check every wallet's proof even when strangers have merged it, so merging saves them little. [Rules under which they need not](../wallets/merged-proof-relay.md), studied in a toy game on a related design, admit new floods. We know neither a rule that wins that game nor a barrier, and fetching has not been shown safe either.

**Rows that act together.** Suppose that we chain three cache circuits with no service (row 3), pad payments (row 11), change the memo mask (row 13), and refuse bundles without inputs and opaque memos (rows 9 and 12). In the privacy game's symbolic model, we can then sketch how to drop the clause Age. We also expect to drop the assumption that ciphertexts do not repeat under malicious payee keys (Section II.5 of [the game's proofs](../zero-knowledge/privacy-game-proofs.md)). Ground, Own inputs and Shared keys remain. Padding does not hide the change of our wallet. The simplified wallet leaves it in the fee note, while a fee note of capped worth, or change that comes back as two notes, loses the game by itself when added to that wallet (Section II.6 there). Carrying this to real proofs is open, and would need further edits such as those named in row 7.

## Appendix I. Assumptions, faults of the rules, alternatives and prior work

This appendix is for someone who would build on the design. It says what must be believed, where the rules fail, and which other designs lie close by.

### What each property rests on

There is no trusted setup. Communication links must be post-quantum too. A row applies to all three configurations unless it names one, and "the scanning wallet" again includes the bounded-depth variant.

| Property | Assumptions |
|-|-|
| Ledger safety, given witnesses | Nobody finds a collision or a preimage of zero in BLAKE3, SHA-256 or TurboSHAKE128, as we tag them. |
| Witnesses from the cycle's proofs | An efficient extractor, with no seed and no new reply from a device, works at any depth, and on history and service proofs too. Each fold is sound and the descent ends. Nobody finds the simulation trapdoor, or a collision of keyed BLAKE3. |
| Witnesses from the bounded-depth variant's proofs | There is such an extractor for each of the three layers, which we analyze with BLAKE2b, Keccak-f and BLAKE3 ideal in turn. |
| Soundness of a proof's rounds | Challenges are ideal. The cycle then has 132 bits per round, by [our polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) and the other results named in *Parameters*, with bounds of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) and of [Jo](https://eprint.iacr.org/2026/891). The bounded-depth variant rests on the same test and on our other lemmas. Published bounds alone guarantee 38 to 43 bits for the cycle's proofs, and about 39 for that variant's wallet proofs. |
| Ideal challenges | [Keyed BLAKE3 calls](hash-modes.md) act as a random oracle. In the bounded-depth variant, so do SHAKE128 and BLAKE2b. |
| Escaping a known attack on Fiat–Shamir | None of our circuits is of the kind that [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) construct. |
| Spend authority | Our SPHINCS+C variant is unforgeable, at our parameters and with BLAKE3 taken as random inside $S$ too. Builds agree bit for bit, devices have no faults, and seeds key nothing else. Upgrades are trusted. |
| Hiding who spent what | BLAKE3 is a PRF. Proofs hide, which takes three hypotheses on the circuits, fresh randomness, block provers that prove afresh and provers that are not shared. The trapdoor constant is drawn at random, where Appendix A hashes it from $\mathsf{chainid}$. Extraction survives simulated proofs. |
| Hiding who is paid | ML-KEM-1024 is secure. For the scanning wallet it also hides the public key, is correct on chosen keys and randomness, and repeats no ciphertext under a malicious key (argued in Appendix G if the PRF for its noise is ideal). |
| Hiding the channel wallet's reads | Key-dependent Ring-LWE is hard at [our parameters](../sets/pruned-epoch-nonspend.md). One of the two servers is honest. |
| The transparent pool | Tagged SHA-256 is secure, and so is SLH-DSA with signing randomness that the host chooses. No txid equals its own transparent digest, and the pool's own checks and issuance rules hold (§15.1). |
| The wallet | Its one source of headers serves valid blocks. Its clock and birthday are right, and no holder of a viewing key writes its disk. The user performs the duties of Appendix A. The code outside Lean is correct: shell, sync engine, encodings, key generation, compiler and verifiers. |

Most of the weight is on the second and third rows, which are close to the conclusion drawn from them (Theorem 5). [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) offer a conjecture that gives hash-based recursion a concrete security figure. The cycle folds claims instead of verifying each proof in full, so it [lies outside their setting](../recursion/proof-cycle-twins.md), and we give it no figure.

For the row on Fiat–Shamir we have structure but no theorem. The circuit digest fixes the circuits, and the mechanical check reads their constraints. The cycle's steps also commit to their wires before any challenge, but the inner proofs and the bounded-depth variant do not.

The three rows on hiding say what a proof would need, and the leaks of Appendix H remain even when every assumption holds. The proofs that we have are for simpler models (Theorem 8), and give the design no figure. The one on who is paid does not cover provers, members, clones or the channel wallet.

Nor has the cycle a figure against quantum attackers. The quantum bounds for [towers of proofs](../recursion/short-proof-tower.md) and for [the seal](../short-proofs/graded-tower-seal.md) bear on the bounded-depth variant. But they assume more than they conclude, and most need rules that our validators do not run.

### Faults of the rules

The ledger's theorems protect notes and approvals. They do not make a wallet ask for the right approvals, and the rules for wallets, shared accounts and devices have gaps. We give each as an attack on the rules of Appendix A, with the argument for it. None creates value or spends a note without the signatures that its account asks for. Funds are lost all the same, by paying twice or when a thief gains a seat or misleads a screen. Section 6 of [the page on the pruned ledger](recursive-pruned-ledger.md) lists six further weak points, with the clauses that are easy to overlook. Two of them can reach funds if the branch table is not the specified one or users skip a comparison.

**Paying twice.** The wallets guard against it by making a retry spend an input of the first attempt, so that only one of the two can be mined. But a wallet must first decide that the attempt is unpaid. It decides from its files, which can be lost, and from a chain that a server shows it, whose proofs and signatures it does not check. Here are six ways to pay twice on an honest host. We argue the first four for the scanning wallet, the fifth for both wallets, and the last for the channel wallet. That wallet checks no blocks either, and we have not shown that it escapes 2 to 4. Ways 2 and 3, where a server's fork displaces a pending payment, belong to a class that may have other members.

1. *A payer's fork.* The wallet program lists a payment as sent only if it knows one of the payment's inputs. Suppose that Alice pays with notes that all came from Mallory. On a valid fork from below those notes, which is about ten blocks deep or more and may be private to a server, Mallory makes the same notes again, with memos that Alice cannot read. Anchors commit to notes and not to memos (§9), so her payment is valid on that fork, and is mined there. Once her wallet has lost the plan, it knows neither the notes nor the payment, and Alice pays again with no warning. The wallet games of Appendix B do not catch this, as [a play of the program](../../code/systems/recursive-design-specification/wallet-games/) shows. The rule marked † under *Memo*, which the program lacks, closes it, at the price that holders of the full viewing key can plant false records.
2. *Ten invalid blocks.* A server shows the host a chain in which a forged bundle spends the inputs of a pending payment, while the true chain mines that payment. The host drops the plan, and waits until the spend is 10 deep. No new plan can now meet the old one, so the user is asked, and has every reason to go on. Let the forged spend be in the fork's first block, and let the user plan as soon as the wait ends. The new plan's anchor is at least 10 deep, so it lies at or below the fork. The second payment is then valid on the true chain until its expiry, 49 to 56 blocks above the fork. So the server must mine its ten blocks while the true chain grows by about 45, which [a fifth of all the work](../../code/systems/recursive-design-specification/options/options.out) does on average. If the second payment has a long approval, it lives for thousands of blocks, and a far smaller share should do.
3. *Ten valid blocks.* The displacing spend need not be forged. Suppose that an earlier plan, released and then dropped, spends the same inputs as the pending payment. The server mines that plan on a private fork, and goes on as in 2. Validating blocks does not help. A wallet that counted a displaced plan as unpaid only once it was dead would raise the cost to a fork of over 100 blocks, and would wait about three hours.
4. *A dropped payment that is mined.* Dropping a plan does not recall a version that has left, and one invalid block can make the host drop a plan. If the version is mined later, the wallet shows the screen again. A user who does not read it and pays again, to a fresh address of the payee, states what the wallet must treat as a new act, so the debt is paid twice.
5. *A waiver.* A yes, when the wallet asks whether to go on despite an earlier attempt, frees the new plan from meeting the old one. No attacker is needed to raise the question. In the wallet program the inputs of owed plans lead only until the act is covered, so two dropped plans on different notes can force it. The alternative is to wait until the plans are dead, or in the channel wallet to void them first.
6. *Two lying servers.* No header commits to the channel wallet's tables. Two servers that agree on false digests can hide a payment's change record and show its inputs as unspent, and after a full scan the wallet has no other record of it.

Lost state makes several of these cheaper. On a restored or rolled-back host, one block with a false date passes the tests of freshness. It can show an old balance as current. If it is invalid and spends the oldest note, the retry leads with another note and meets nothing. A restore alone can be enough in the channel wallet, or when an owed plan's input led the first attempt. So can an old disk used beside another host. A fork deeper than the reorg depth can revive a plan that was counted as dead, which is why a host must stop on one. [Our study of paying once](../wallets/paying-once.md) proves a barrier for lost state, and binds approvals to a prefix of the chain against forks.

**Stalls.** The same guards hold payments back. If an input is lost in a reorganization, or a plan with many inputs is dropped or refused, later plans of the account wait on a question until it is dead. In the channel wallet, one lying server stops sync until the user changes servers. If a channel's first payment is lost in a reorganization, the next one has no anchor that covers it, and overriding the wait can pay twice. The holder of a channel's key can push the payee's window of tags past the next true payment, with two entries of negligible value, or one on a new channel, and so hide it until a full scan. The study of paying once has a repair for that. Appendix G lists the channel wallet's other limits.

**Screens.** With transparent outputs, a malicious host can send change to an address that the account has given out, and so [fake a receipt](../../code/systems/recursive-design-specification/wallet-games/). The rule against this, under *Signers* in part 5 of *Wallet and policy*, is a duty outside the Lean program, and no theorem covers it. The history shows a shielding to oneself as a bare identifier, so a user may repeat it, at the cost of one fee.

**Shared accounts rest on their members' care.** A device remembers nothing, so the only lasting record of who shares an account is the copy, which passes through untrusted hosts. The duties in part 5 of *Wallet and policy* each answer an attack, nothing enforces them, and no theorem or game covers the founding.

- If a host may rewrite the copy, a malicious member replaces it. If an address is shown before every member holds the copy, a malicious member withholds it and holds the funds to ransom. If all honest members lose theirs, the others control the account.
- If a member takes an address or the account key from a host without comparing it on a device, a malicious member passes off an account of their own, or enrolls a thief's key. One device can then also hold two seats.
- A reused label repeats keys and parts. It can leak a viewing key, and it lets a mirror key reuse a member's signatures (row 5 of *Parameters fixed at genesis*).
- A threshold does not make an account pay once. In a 2-of-3 account, one malicious member can have each honest member co-sign a separate payment of the same debt, on different notes, unless all members agree on one input name and remember it.

Founding by a setup payment, in the study of paying once, keeps no copy.

**Joint bundles.** If several accounts funded one bundle, each device would see only its own range of groups. We have no theorem that the device's checks for this case, [45] to [55] in the Lean program, bound what a co-payer can take. So checks [80] and [82] keep such bundles out. Theorem S on [co-funded bundles](../wallets/co-funded-bundles.md) gives such a bound for other device rules.

**Devices are assumed to be free of faults.** Fault attacks on signers are well known, from [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) for SPHINCS and [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) for lattice signatures. Signing in several passes catches a fault that does not repeat, and not one that does. A single skipped test can get a refused payment signed, or admit a thief's account at enrollment. Appendix G, *The device's firmware*, has the details.

**Nodes take 100 blocks as final.** A node that catches up from a lying peer can finalize a private fork of that depth, and it then needs its operator to rejoin the others.

### Open problems

- Extraction at any depth for the real hash, and a figure for the cycle's security against classical or quantum attackers (Theorem 5).
- Completeness. The mechanical check covers soundness only, so a circuit file with an added constraint passes it. The history prover can abort, rarely, on old notes.
- A wallet that provably pays once and does pay, for a user who goes by the screen (Appendix D, *The wallet program*).
- Any theorem on the channel wallet's reading session, recovery, liveness or privacy, and a proof that the sync service learns nothing.
- Some way of founding a shared account, with a proof that holds for this device and these circuits.
- Privacy of the ledger on real proofs and memos, against active attackers (Theorem 8, and Conjecture MJ in Appendix G), and a design that meets the target of Appendix C.
- Relay rules under which miners need not fetch every wallet's proof, and under which mergers are paid.

### Alternatives

Each nearby design keeps something that this one gives up.

**Other proofs and commitments.**

- *Lattice folding* keeps incremental sync along with merging. [The lattice-node design](lattice-node-design.md) has uploads of 286 kB and block proofs of 84 kB. One interactive step of its fold is proved on paper, and extraction through the recursion is assumed.
- *A STARK over a prime field, on Poseidon2,* brings a circuit-friendly hash and a proof system of a widely used kind. It also suits [Feneuil and Rivain's](https://eprint.iacr.org/2025/061) CAPSS signatures, which are cheap to check inside a proof, although the device must then prove. Apart from its limits on proof size, the design keeps its shape, and [we describe the circuits and price such a signer](recursive-design-exchanged-parts.md#the-recursion-over-a-prime-field).
- *Lattice value commitments* keep sums in the open, but closing a sum takes 6 kB or more per party in our constructions with [field challenges](../commitments/field-challenge-stateless-balance.md), [stateless sums](../commitments/stateless-sums-balance.md) and [addable commitments](../commitments/lattice-value-commitment.md). [Lattice set digests](../sets/blind-set-digests.md) do the same for unions, and do not hide.
- *A short upload that mergers can reopen* would combine a final proof's size with merging. We have none, since our short proofs end the recursion.

**Other nullifiers.**

- *One fixed nullifier per note*, as in Zerocash, needs no history proof. But miners must keep every nullifier, even if other validators prune, and retries are linked forever.
- *Hashing a note's position into its nullifier*, as Sapling does, should stop Faerie Gold while allowing bundles with no input. We have not proved this, and our proof of Theorem 2(b) uses the ground (§5).

**Other keys and addresses.**

- [*A rerandomizable lattice signer*](../keys/rerandomisable-lattice-signatures.md) keeps signing and proving in either order. Its keys are statistically unlinkable, given true randomness, no resets and a hiding proof that ties them to the account. Key and signature take 8 kB, at parameters of our own and with one matrix shared by all users.
- *Static addresses that need no scan* would keep reads small. None of those in [the chapter on delivery](../../09-delivery.md) is shown to meet all our privacy goals at once. Appendix H prices lookup tags.

**Other policies.**

- *Long approvals by default* allow a payment to be proved again for days. A restored scanning wallet could then pay twice for 11 to 14 days, in place of an hour.
- *Forbidding lifts before mining* might bring the mempool's view within the target leakage. It would cost merging by strangers.
- *A cached history proof for the scanning wallet* could, on the cycle, cut the cost of old notes and lift the cap on their age. A sync service would save that wallet nothing, since it reads every block anyway.

The same tensions keep returning. Proving again without an approval pulls against a short expiry, and hiding an account's custody pulls against a readable deadline. Unlinkable retries seem to need versions that die and total reads that grow with a note's age, while public exclusion seems to need linear state. Which of these are forced? There are barriers, each in its own model, for [expiring approvals](../keys/expiring-approvals.md), [unlinkable retries](../sets/healing-exposed-nullifiers.md), [storage and reads under pruning](../sets/pruned-one-time-notes.md), [exclusion of fixed nullifiers](../sets/static-nullifier-exclusion.md) and [absence over many epochs](../sets/absence-oracle-floors.md).

### Prior work

The design owes most to Tachyon. Pairs of tachygrams, the fee cap, stamps, signatures checked inside the proof, an address for each sender and private lookup all come from its documentation. [Bowe and Miers](https://eprint.iacr.org/2025/2031) propose evolving nullifiers, and the anonymous subscriptions of [Lee et al.](https://eprint.iacr.org/2013/317) already link a pair of tokens for adjacent epochs.

Note trees and nullifiers go back to Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), and to Sapling and Orchard in the Zcash protocol specification. Orchard and Zexe, by [Bowe et al.](https://eprint.iacr.org/2018/962), derive a new note's nonce from what was spent. So does the payment processor of [Lovejoy et al.](https://eprint.iacr.org/2022/163), and [Jivanyan and Feickert](https://eprint.iacr.org/2021/1173) suggest the same for Lelantus Spark. [Bellebaum](https://eprint.iacr.org/2025/1193) blinds keys with symmetric primitives alone. Related systems are the mutator sets of [Szepieniec and Værge](https://eprint.iacr.org/2023/1208) and the private payments that [Goldberg et al.](https://eprint.iacr.org/2026/474) build on STARKs.

[Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/506) bound the depth of derived proofs by giving statements a rank. [Chakraborty et al.](https://eprint.iacr.org/2025/311) make derived proofs look fresh at any depth, as the cycle aims to.

Our games have relatives in Zerocash and in the model of private contracts by [Kerber, Kiayias and Kohlweiss](https://eprint.iacr.org/2020/543). [Bhatotia, Kohlweiss, Martinico and Tselekounis](https://eprint.iacr.org/2021/269) model state that is rolled back or forked, and [Chen, Zhang and Cheng](https://eprint.iacr.org/2026/2174) analyze an ecash system as a whole, including the recovery of its wallets.
