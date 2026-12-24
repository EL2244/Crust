# A stateful wallet for the recursive design

A wallet that finds its payments by trial decryption has a lot to read. Take [the recursive design](../systems/recursive-design.md), our ledger that checks sums and signatures inside hash-based proofs that anyone can merge. Its *scanning wallet* puts an ML-KEM-1024 ciphertext on every payment, and tries to decrypt everyone else's. A payment takes 2,272 bytes, and at ten payments per second each wallet reads about 2 GB per day.

[Tachyon](../../01-tachyon.md)'s payment flow does much better by remembering. A payer sends one ciphertext to open a *channel*, and marks each later payment with a short *tag* that the payee can look up. We follow that flow, under rules of our own, and leave consensus and circuits unchanged. Other pages call the result the *recursive wallet*. A repeat payment then takes 444 bytes, and we compute about 10 MB of reading per day.

But now the wallet relies on its files, and files get lost, restored from old backups and copied. This page asks what such a wallet can still promise. Our answer is that the ownership of money can be made independent of the files, while paying each debt only once, and privacy, still rest on them. The wallet is a design on paper, with toy simulators and a symbolic model in Lean (§13). Its reads are computed from a model of private lookups whose byte counts [we test](../../code/wallets/file-keeping-wallet/wire_test.py) against a prototype of those lookups (§12).

## 1. Two ideas, and what they give

The wallet has two parts. A *device* holds the seed and nothing else, and signs when the user approves. An untrusted *host* keeps the files, talks to servers and makes the proofs.

Suppose that Alice pays Bob every week. Her first payment, number 0, carries an *opening*: a KEM ciphertext, marked with a label from Bob's address. Bob looks up the label and decrypts, and the two now share a key $K$. Her payment number $m$ carries a six-byte tag hashed from $K$ and $m$. Each time Bob syncs, he privately asks a server for the next two tags.

**Ownership depends on no counter.** Alice restores an old backup, and uses number 1 again. If the pad that hides the amount came from $K$ and the number, she would now reuse a one-time pad. So we derive a payment's secrets from a nonce $\psi$ that every note already has. Consensus makes $\psi$ unique on a chain, and an honest host's randomness keeps it unique among payments that are never mined. Both payments are Bob's, and he can find them from his seed and the chain. Alice's slip repeats a tag in public and delays his credit.

**One path keeps a repeat with its opening.** Now suppose that a fork drops payment 0, and payment 1 is mined alone. Bob never learns $K$, and his money is stranded. Alice could wait until payment 0 is deeply buried, but that is slow, and she would be taking her servers' word for it.

She can do better. Every payment is proved against an *anchor*, a commitment to a prefix of the chain, and only a chain with that prefix accepts the proof. Every payment also makes a *fee note*, which returns the unused fee to the payer. We derive the fee note from the whole payment, ciphertext included. So Alice checks one Merkle path, from the fee note of payment 0 to the anchor that she is about to use. Any chain that has this anchor also has her opening, whatever the servers told her. The same test makes a retry safe, by showing that something else has spent an input of the first try.

There is a catch. The device's signature does not cover the anchor, so that a payment can be proved again without a second approval. We therefore assume that a stranger cannot move Alice's payment to a chain that lacks every anchor that she sent it with. This is assumption (N), which §3 states and §11 examines. [The light wallet](seed-chain-payment-recovery.md), which is stateless, makes a like check on the device and has the signature cover a prefix of the chain, at the price of a change to the ledger.

### Results

Our proofs are on paper, with parts in Lean (§13), and cover classical attackers. They assume ideal hashes, a correct KEM, and three things about the ledger (§3): witnesses can be extracted from its proofs, no signature is forged, and nobody finds its simulation trapdoor. They also take an honest device in each signing quorum, users who compare the fingerprints of honest payees' addresses, shielded inputs and one fixed memo format.

- **With any host, servers and forks,** nothing is spent without approval (fact L4 of §3). A scan of the true chain, from the seed, finds all approved change and every payment that the payer's device showed as number 0. A malicious host chooses the numbers, and can hide the other payments until the payer sends a late opening (Theorem 9.3(a)).
- **With honest host code and (N),** the scan finds every approved note that is mined, through any loss, rollback or copying of files. The files must not be read by an attacker or written by a malicious host. A host that lends a payment's witness to an outside prover also has to rely on its servers and on shallow forks (Theorem 9.3(b)).
- **With honest host code, intact files that no attacker reads, and (N),** a debt is paid at most once. The host must be alone on its seed, never wiped, rolled back or copied, and show its whole list of past sends, and the user must name every earlier try when retrying. A loan can again rest on servers and shallow forks. After a noticed wipe a weaker guarantee holds, with exceptions, and an unnoticed copy can pay twice (Theorem 9.7).
- **With true servers,** what the routine lookups credit is real (Theorem 9.5). With intact wallets, one contact and one paying account per address, shallow forks and (N) as well, they find a payment by the second full, answered session over its block, counted afresh after a rewind to that block or below, if no key is revealed, the address is not set aside and the payer makes no repair. Its credit can also wait on the note's history (Theorem 9.4). Given also a true clock and checkpoint, a chain that does not run fast, no distant deadlines, and a host that can prove its own plans and whose files no attacker reads, the wait behind a withheld payment of the same account has a bound (Theorem 9.6).

If the KEM is secure and its ciphertexts are pseudorandom under chosen-ciphertext attack, channel keys stay secret from whoever lacks the payer's and payee's viewing and change keys, and strangers to an address who hold no honest account's change key can link openings only by equal labels, channels or requests, and by positions and lengths (Theorems 10.4 and 10.5). For the privacy of the whole wallet we give a proof sketch, which also assumes private reads under key-dependent Ring-LWE and, as a heuristic, zero knowledge (Theorem 10.6). Section 2 sets all of these results against the goals.

### Costs

A repeat with two inputs, one payee and change has a *body*, the part that stays on chain, of 444 bytes ([byte model](../../code/wallets/stateful-light-wallet/bytes/memo_tests.py)). Of these, 348 are the ledger's own fields and 96 are the memo, which is padded to a multiple of 32 and has room for 30 bytes of text. A payment may also *fold* its change into the fee note. It then takes 348 bytes, with room for 14 bytes of text, but the ledger's hiding theorem does not cover that shape (Theorem 8 of [the design's specification](../systems/recursive-design-specification.md)). The *channel wallet*, another stateful wallet in Appendix A of that specification, takes 896 bytes and caps the number of addresses.

A Tachyon payment of the same shape, with an equally long memo, takes [about 1.0 kB](../../code/shared/tachyon-sizes/). The difference is due to the ledger's shorter body, and the wallet adds nothing to it (Proposition 12.1). It is bought with a larger *block proof*, the one proof for all of a block's payments: 107 kB against 17.7 kB, in the variant of the recursive design that [rests on our cube-root bound](../short-proofs/self-verifying-proof-coding.md) and not on the multiplier test. The totals meet near 150 payments per block. With change folded on both sides they meet near 190, or 260 with one input. These counts rise if our wallet posts more state on chain than Tachyon's, and for rare senders they can then pass the design's relay cap of 500 ([the prices of stateful wallets](file-keeping-wallet.md)). A wallet still uploads that variant's 128 kB proof, and its device still sends a 29 kB signature.

The user pays too. The wallet needs two or three servers, a clock, a checkpoint in its software and a lookup before each send. Its host sees the whole account. The user picks retries out of a list of all past sends, and approves 9 to 18 posts of state per account per year. Section 12 has the other prices, among them those of a first contact and a restore.

## 2. The games

We state what we want of the wallet as games. They are our own, and aim at the wallet goals of these notes, such as [fresh addresses and tags](../../goals.md#r20) and [finding payments without a scan](../../goals.md#r28).

A *plan* is a payment laid out for the device. The user's consent is an *approval*, and the signature that follows is the *reply*. A *version* is a plan together with an epoch, an anchor, a fee and a proof, so one plan can have many versions. The wallet may also keep an encrypted summary of its state on chain, in a *state post*.

The adversary has these oracles.

| Oracle | What it does |
|-|-|
| Load | Starts a host on its newest disk (*intact*), on none (a *wipe*), or on an older or concurrent copy (*unnoticed*) |
| Drop | *Holds* a version back from the chain |
| Fork | Reorganizes the chain |
| Lie | Answers for servers |
| Post | Plants state posts |
| Job, Host | Run a malicious prover, or malicious host code |
| Reuse | Gives an address a second payer |
| Reveal | Opens keys below the seed |

A second host on a seed arises only from a wipe, an unnoticed Load or Host. Where a result takes *one intact host*, none of these has happened: the seed was new when the host first started, and every request that reaches a device of any of its accounts comes from that host.

Payers and payees may be malicious too, but every play ends with a fair period. The user compares the fingerprint, values and fee cap on the device. Some of the wallet's decisions wait for an *instruction* from the user, for example to name an earlier plan in a retry, to override a wait or to take a new label. The games allow one epoch (3.6 days) for a credit to appear or an audit to come round, two epochs for a wait, and one scan for a resync. Sync is the wallet's routine lookup, Restore restarts it from a state post, and Resync is a rereading that trusts no saved state (§7).

The adversary wins a game by bringing about the following.

- **FIND.** An approved, mined, unspent note is not credited and spendable. In FIND-0, Sync must find it, with intact hosts, Drop and shallow forks. In FIND-1, Restore and Sync must find it after its owner's wipe. In FIND-2, which covers everything else, Resync must find it. Under Host, a payee's note may hide until a repair (§7).
- **KEEP.** A spend or fee is unapproved, a standing credit cannot be swept from the seed, a stranger invalidates a version, or a funded request outlasts the allowed wait.
- **TRUE.** A credited note is unmined, someone else's, spent, or the *twin* of another (it has the same $\psi$). Or the next Sync on a true server, one whose answers match the chain, misses a spend.
- **ONCE.** An approval has two effects, or a debt is paid twice, by two valid payments. In ONCE-1 the host is intact. In ONCE-2 it was wiped, and the user marks the requests for the debt as *doubted*, meaning perhaps approved before, until one of them reaches the device. Paying twice under an unnoticed Load or under Host (ONCE-3) is allowed.
- **QUIET.** Two intact runs look different although they agree on everything in the *tight list* below. After a loss of files, observers may also see scans, lists that are asked again, the spends of earlier versions, sweeps and repeated tags. They must still not see contents, keys, other spends or links between addresses.
- **FLOW** and **ORDER** record lost features. Sync decrypts by trial; a repeat needs a ciphertext; a version of epoch $e$ expires before epoch $e+1$ ends; syncing is not incremental, splittable and local; or a new proof or an output needs an approval.

A mined version may show its memo's length, its number of actions (spends and outputs), its fee, its value balance, the policy that chose its anchor, and whether it is a first contact. A state post may show by its length. A version must not show the kind of custody, whether proving was delegated, the age of its inputs, the kinds of its actions, its account, or that the wallet was restored. The table gives what each observer may learn. Its last column, the *wide list*, names further leaks that we accept as losses.

| Observer | Tight list | The wide list adds |
|-|-|-|
| Chain | The above, each action's published pair of values, and the fee note | The number of memo entries; which bundles are posts |
| Mempool | Also the anchor, the time, which versions share an approval, and retries on the same input | A retry's tag |
| Payer and payee | The payer: the payee's key pk and the note that it paid, but not that note's spend. The payee: the channel and number | The credit |
| Holder of an address, and the registry of addresses | The holder: a first contact's label. The registry: the bits that select a chunk of its rows | Times |
| Read server and witness server | The read server: the time, the epochs, and one batch for each. The witness server: nothing | Counts and hits |
| History service | Ranges, and unlinked past nullifiers among decoys; a listed nullifier, if it is mined | A note's birth epoch; the session |
| Prover and host | The prover: one sender's proving key and notes. The host: plans and exported keys | The account |
| Payer together with a server | Nothing more | The owner's session |
| Service together with the mempool | Nothing more | The pair of nullifiers of a dropped version |

We admit three more things. The leaks of Lemmas 10.1–10.3 are allowed. After a loss, channels may be reopened and a restore may date its notes. A host that lends witnesses has no privacy of reads, may wait on named retries, and may lose FIND-2 to a deep fork. A leak that lies *beyond* the two lists and these allowances violates QUIET.

### How the wallet fares

The games are demanding, and our wallet meets none of them in full.

| Game | What we show | Where it falls short |
|-|-|-|
| FIND | Theorem 9.3, as in §1. FIND-0 under (N), for a wallet that syncs daily (Theorem 9.4, with the lag measured on a toy) | FIND-0, for wallets that sync rarely or sleep. FIND-1, since after a wipe some change, and payments to addresses far above those in use, are found only by a fuller rereading (Theorem 9.4). FIND-2, for lent witnesses |
| KEEP | Its clauses on funds (Theorems 9.3(c) and 9.6) | Behind a held payment a request can wait eleven days, repeatedly, unless the user steps in. A fork past a version's anchor forces a new proof. A stranger can have a stopped plan mined in place of its successor |
| TRUE | On true servers (Theorem 9.5) | Fails under Lie. The spend of a small note, or at an address that the user has set aside, shows only at an audit. That of a newly found note shows once it has been looked up |
| ONCE | ONCE-1 under (N), for one intact host whose user names every earlier try (Theorem 9.7) | Some retries wait without bound. In ONCE-2 a doubted request can pay twice if it is split or goes to a new address, and in the theorem's exceptions even if not |
| QUIET | A bound for one intact host that never lends, on true servers (Theorem 10.6, a sketch, under further assumptions) | For the wallet of §12, with Poisson counts, one term of the bound reaches 0.7 in a year. Going through the rules, which can miss a leak, we find six leaks beyond the lists, and a seventh after a loss, besides those of §8 |
| FLOW, ORDER | | Section 10 lists the lost features |

For accounts with several signers, custody stays hidden from outsiders, apart from timing, the members' traffic and the number of wallets that watch the account, if no outsider sees the list of members, the members and the host are honest, the host never lends and its releases can be simulated from their statements. Paying once is open, and at some thresholds a malicious coordinator can pay a debt twice (Theorem 2.5 and Proposition 2.3 of [the options for stateful wallets](wallet-options.md)). [The flat wallet](../systems/flat-ledger-memos.md) is measured against the same games.

## 3. The ledger and our assumptions

We need only a little of the ledger. Throughout, $H$ is a hash with separated domains, and a *word* is 32 bytes.

**Notes.** A seed has eight accounts. Each has a word avk, which hashes a roster of signing keys and a threshold $t$, and a secret *view root* vr, which gives each address index its public key pk and nullifier key nk. A note of value $v$, with nonce $\psi$ and blinding rcm, has the commitment $\mathrm{cm}=H(H(\mathrm{rcm},\mathrm{pk}),\psi,v)$. Time runs in *epochs* of $E=4096$ blocks, at 75 s per block, and a note has a different *nullifier* $`\mathrm{nf}_e=H(\mathrm{mk},e)`$ in each. Here mk hashes nk, rcm, $\psi$ and the key ak that, with nk, gives pk.

**Bundles.** A payment is a *bundle* of $n$ *actions*, each a spend or an output, in $c$ *groups* of four. Group $j$ publishes a *descriptor* $D_j$, which commits to its actions' keys, kinds and cm, a word $\rho$, and a hidden last epoch $`e_{\mathrm{max}}`$. The last descriptor, $`D=D_{c-1}`$, also commits to a change key $`k_{\mathrm{chg}}`$, a value $w$ and a cap on the fee. The device signs the txid. This covers the descriptors, the memo, the digest of the transparent part, and the *id* of that part's first input, which is 0 if there is none.

A version adds an epoch $e$, the fee, a pair of words for each action, and the fee note $`H(k_{\mathrm{chg}},D,w-\mathrm{fee})`$. A spend's pair is $`(\mathrm{nf}_e,\mathrm{nf}_{e+1})`$ and an output's is $(\mathrm{cm},\psi)$. The fee note is a note with $\psi=D$. Any other output has $\psi=H(\rho,s)$, and some group *shows* in its proof that $\rho=H(\tau,\mathrm{ground})$, where the *ground* is one of the bundle's inputs and $s,\tau$ are random. An input is spent only once, so two mined bundles cannot share a nonce.

**Anchors.** A block's *leaves* are, bundle by bundle, the first words of the pairs and then the fee note. The anchor after $\ell$ blocks has the epoch $x(\ell)=\lfloor\max(\ell-512,0)/E\rfloor$, which lags by 511 blocks. It commits to three things:

- rt, a tree over the roots of the blocks' leaves, where an empty block has root 0;
- hist, a hash chain over the *epoch trees* $T_f$, each a sorted Merkle tree of a closed epoch's published values;
- span, a tree of the earlier anchors of epochs $x(\ell)-1$ and $x(\ell)$, each at its place in its epoch.

A *gap* is a path to two adjacent words of $T_f$, and shows that anything between them is absent. Each group has an action statement and an authorization statement. A *stamp* proves a list of these at an anchor, and can be *lifted* to a later anchor. No anchor covers the memos directly. They are covered by a header's *head word*, which hashes all the bodies of its block.

### Five facts

An adversary $\mathcal{A}$ makes $Q$ queries to $H$, which has no collisions and is random under secret keys. We write $C$ for a valid chain. As is usual for [recursive proofs](../../07-recursion.md), we assume that witnesses can be extracted, here also in the presence of the device of §5. We assume that no signature is forged. The circuits also accept a preimage of a public constant, a [simulation trapdoor](../../08-zero-knowledge.md) in the manner of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Nobody generates that preimage, but whoever found one could forge proofs, and we assume that nobody does. Lemma 3.1 then gives the five facts that we use.

- **L1.** A note or id is spent once, and a $\psi$ belongs to one note. A bundle whose inputs $C$ holds is invalidated only by its date, a new consensus branch or a spend of one of its inputs.
- **L2.** $C$ holds the anchor of each mined version. The anchor fixes the leaves below it, each in its position, and the version's inputs are among them. Hash domains tell how a leaf was made.
- **L3.** Each $\psi$ and $D$ opens to an input of its bundle.
- **L4.** A group whose keys open to avk lies in a txid that was approved as a whole.
- **L5.** A spend mined in epoch $y$ has $`e\le e_{\mathrm{max}}`$ and $e\le y\le e+1$, and enters $`\mathrm{nf}_y`$ in $T_y$.

### Three assumptions

A fact is *agreed* if two servers give it alike, with lengths capped as in rule B3 of §4. It is *final* if it is also $\varphi=100$ blocks deep. We always assume (Dev), and name the other two where we use them.

- **(Dev)** Each signing quorum includes a device that follows §5.
- **(V)** What is agreed is true of some valid chain, and what is final is true of $C$. This asks that forks stay within $\varphi$ blocks, and either that no two servers lie alike or that the wallet checks headers.
- **(N)** Suppose that $C$ mines a plan whose randomness the adversary has not seen: $\tau$, $s$ and the fresh word $\zeta$ from which §5 derives them. Then some copy of the host sent a version of that plan, of the same epoch, whose anchor lies on $C$, at or below the anchor of the mined version.

Whoever reads a plan in the host's files counts as Host. The theorems of §§4–12 do not model mints (notes made in the clear), transparent coins, changes of format, network transport or proving time.

### Deriving the five facts

The ledger's theorem on spend authority (Theorem 3 of [the design's specification](../systems/recursive-design-specification.md)) is stated for another device, so we check that the five facts hold beside ours. A reader who accepts them can go on to §4.

We work in the model of [the hash-signature ledger](../systems/hash-signature-ledger.md) and [its recursive extension](../systems/recursive-pruned-ledger.md). The two share one numbering: Lemmas 1–6 and Theorems 1–3 below are in the first, and Lemmas 8, 9 and 11 and Theorem 8 are in the second. Their numbered rules begin with N for validators, V for the action (or value) statement, S for the authorization (or signature) statement and D for the device. They write $A_j$, tx, $`\mathrm{cm}_{*}`$, $\bar{e}$, thr, $\mathrm{ep}(\ell)$ and $F_f$ for our $D_j$, txid, fee note, $`e_{\mathrm{max}}`$, $t$, $x(\ell)$ and $T_f$.

In this derivation a *row* is a line of their table of upgrades, and its *mode* is its way of counting signatures. Qu counts a quorum within one group, Sp spreads it over several groups, and Cy carries a tally from step to step. A *derivation* of a stamp is the list of proof steps behind it. A *seat* is a position in a roster, and it *backs* a group if the witnesses hold its signature on that group's message. A nonzero id counts as an input. A *run* of our device follows an approval. It passes D1 for the whole range $[0,c)$ of groups, at any $n$, under an account's avk, which it computes from $t$, the roster's root and vr. It then signs $`H_{\mathrm{msg}}(\mathrm{tx},0,c)`$ for the tx that it computes, with its own memo.

**Lemma 3.1 (ledger facts).** Let every row have the mode Qu, Sp or Cy, and assume the following.

1. Extraction hands over a derivation for each stamp of each valid chain in question (N5′), with no preimage of the trapdoor's constant.
2. The model's list $\mathcal{D}$ of hash calls is clean: it has no collision and no value 0. It includes the calls of the versions, derivations, rosters, notes and paths in question. For runs and for the well-formed bundles of §5, it includes the calls of tx, the message, avk and D1, but not those of the memo.
3. (Dev) holds and there is no forgery, in this sense: among any $\max(1,t)$ distinct seats of avk's roster is one whose key backs a group only on a message that it signed in a run.
4. Valid chains pass N1–N4 and N6–N8 under one table, and no nonzero input id or mint id recurs (C5 and P4 of [the safety statements](../systems/recursive-safety-statements.md)).

Then L1–L5 hold on each such chain. The last clause of L1 has the following precise form. Let a version $Y$ of epoch $e$ meet N1 and N3, and let steps of its row derive the root of a stamp that lists $Y$ alone.

- (i) Let that root be at an anchor $`\mathrm{an}_{\ell}`$ of $C$. Put $Y$ after the versions of $C$, in its last block or the next, at height $h\ge\ell$. Then $Y$ fails N1–N4, N5′, N7, the pool test of N8 or the test that its id is unused only if $h\ge(e+2)E$, or $h$ lies above a nonzero expiry or outside $Y$'s row, or $C$ has used an input of $Y$.
- (ii) Let the root be at any anchor word, and let the notes that $Y$ spends be unspent leaves of $C$. Take an anchor of $C$ above their blocks whose epoch is at most the $`e_{\mathrm{max}}`$ of every group, and at which no group exceeds the cap on reads in V8. Then the same openings of commitments, fee and signatures, with new paths and reads, give a version of that txid as in (i) at this anchor, by the model's steps.

These two clauses leave aside sizes, caps, order, the transparent side's other tests and the completeness of proofs.

*Proof.* By hypotheses 1 and 4 and Theorem 8(a), $C$ is witnessed, each group at an anchor $`\mathrm{an}_{\ell_j}`$ of $C$ with $\ell_j\le\ell\le h$. Theorem 8(b) then gives Lemmas 2–6 and Theorems 1 and 2. These speak of chains, versions and witnesses, for every $n$ that N1 admits. They mention no device, and treat the memo as opaque.

*L1.* The first sentence is Theorem 1(c) and (d), with hypothesis 4.

For (i), N1, N3 and the derivation read no later block. Lemmas 8 and 9 give witnesses at anchors of $C$, and $e\le\mathrm{ep}(\ell)$. N2 and N7 are the tests of date and row. If N4 fails, a word of $Y$'s pairs was shown earlier. By N3 it was not shown by $Y$, so it was shown by a version in $C$, which then uses an input of $Y$ (Theorem 2(c)). If all these tests pass, Theorem 1 holds for $C$ with $Y$, since the proof of Theorem 8(b) does not use N8. By Theorem 1(b) and (f), the pool then covers the block's outflow.

For (ii), Lemma 9 gives witnesses of V2–V6 and of the mode, at any anchor word. The authorization statement reads no anchor, epoch or fee. V2–V4 keep their witnesses, and V5 holds by the bound on the epoch. Paths exist by Lemma 1(b). No action of $C$ shows a nullifier of an unspent leaf (Theorem 2(b)), so each $`\mathrm{nf}_f\ne 0`$ lies in a gap. For epoch trees that are chained, as ours are, absence and reads come from Lemma 3 of [the page on non-spend proofs](../sets/pruned-epoch-nonspend.md), as in step 7 of Part 2 of [the first ledger's supplement](../systems/hash-signature-ledger-games.md). There a value of all ones also counts as a break of the hash, and the cap is one less. N3 still holds: outputs keep their pairs; distinct $`\mathrm{nf}_e`$ have distinct mk, and so distinct nullifiers at the new epoch (Lemma 2(b)); and domains separate the rest. The model's pay steps give the new statements, and its mix steps join them.

*L2.* Validators compute a stamp's root on $C$'s own $`\mathrm{an}_{\ell}`$, and an anchor opens to one rt. Descend as in Lemma 1(a): a path of at most full depth that climbs to rt from any word, even 0, starts at the true node that its bits spell. That node is a leaf, a block root, an inner node, or 0 where no leaf lies. Leaves are values of calls, so they are not 0, and they have paths (Lemma 1(b)). Hence chains with the same anchor have the same leaves in the same positions below it, and inputs are such leaves (Lemma 5(a)). By V5 and V6, a leaf of a version is a spend's $`\mathrm{nf}_e`$, or the cm of an output whose $\psi$ is a value $H(\rho,s)$, or the fee note, whose $\psi$ is that version's $D$. Any other leaf is a mint, whose $\psi$ has a domain of its own. A value fixes its domain and arguments.

*L3.* Both $\psi$ and $D$ fix a $\rho$ of the bundle. Apply Lemma 3(b).

*L4.* Let a key under $D_j$ be $`H_{\mathrm{ak}}(\mathrm{avk},\beta)`$, in a version that meets N1, passes its row's mode and has witnesses of V2, V3, V5 and V6. (Any spend that shares pk, cm or a nullifier with a note of avk has such a key, by Lemma 2(a) and (b). An action that shows a nullifier is a spend, by V6 and the domains.) S1 opens $D_j$ in the same way, so the authorization statement of group $j$ names avk. By Lemma 11(a), whose proof uses no device check, $\max(1,t)$ distinct seats back group $j$. By hypothesis 3, a run signed the message of that statement.

The message fixes tx, which fixes $n$, the memo and every descriptor (Lemma 2(d)). So the run's range is the whole bundle, and its memo is the version's. By D1 the run computed $D_j$, so it ran under this avk, which fixes vr. By D1 and V3 it opened every descriptor as the witnesses do. An unused slot has randomizer 0, which is the value of no call. So the run lists exactly the version's actions and fee note, whether or not the groups are full, and V5 keeps the fee within the cap (as in the proof of Theorem 3(b) and (c)). We have not used the model's other device checks: full groups, balance, D3, D4 and the memo check D5.

*L5.* Use V5, N2 with $\mathrm{ep}(\ell)\le y$, V6 and N4. Conversely, a leaf's nullifier is entered in an epoch tree only by the spend of that note (Theorem 2(b)). ∎

The lemma is about the model. It applies to the recursive design if the design's validators run the model's rules and its circuits are cases of the model's steps (P2 of the safety statements). For those circuits, clause (ii) also needs their completeness (P8).

## 4. Believing the tip

Our wallet reads no block headers, which saves 1.7 MB per day. ([A script](../../code/wallets/stateful-light-wallet/believed-tip/tip_bytes.py) computes the figures of this section.) It believes its servers, its clock, and a *checkpoint* in its software, made of a length $\ell_0$, a time and an anchor. It consults a second server before doing anything lasting, and that server learns when it does. This goes a long way, because one true anchor lets the wallet check most of what it is told. Below, *open* blocks are those whose epoch is not yet in hist.

**Lemma 4.1 (what an anchor fixes).** If no preimage of 0 is found, a true anchor fixes:

- (a) the chain's length and its earlier anchors;
- (b) the mined notes, with their heights, and one new path brings all paths under an older anchor up to date;
- (c) the spends in closed epochs;
- (d) the spends in open blocks: a note is spent in a block of epoch $y$ if and only if $`\mathrm{nf}_y`$ or $`\mathrm{nf}_{y-1}`$ is a leaf of a block of epoch $y$.

It does not fix memos or transparent coins, and it does not reveal an omission.

*Proof.* (a) The members of span are nonzero and its empty subtrees are 0, so the anchor's epoch and the path of the last member give $\ell$. That member is the anchor before, which opens in the same way. (b) The upper bits of a path are the height. Each sibling on an old block's path was either complete already, or lies on or beside the new path at the old length. (c) hist chains the epoch trees; apply L5. (d) A version mined in epoch $y$ has $y-1\le e\le y$ and the leaf $`\mathrm{nf}_e`$. Conversely, such a leaf is that note's spend, by L1 and L2, and its path gives the block. No root takes a memo as input. ∎

Case (d) is cheap to show and expensive to rule out. That takes all the leaves of the open blocks, 61–553 MB at ten payments per second with five leaves each, or else a wait of up to four days.

Memos need care too. A payer could mine a note with a blank memo, and have a server show the payee a good one. The payee would credit the note, and then lose it at the next wipe. So the wallet asks for a *tie*, a path of about 0.35 kB from the body to its block's head word. A payer could also mine the good memo, and replace it in a short fork that keeps the block's leaves, and with them every anchor. So the wallet keeps a commitment of its own to what it has read, and compares it with the server's at every session.

A block's *digest* is its root, with a hash of its head word and transparent part. The *digest tree* is a Merkle tree over the digests, shaped like rt, and $c_h$ is its root over the blocks below height $h$. Both are functions of the chain, which any server can compute. The wallet holds the digests that it has read, up to a height $\eta$ called its *edge*, and computes $c_h$ from them. It starts from the tree's frontier at the start of the first table that it reads. The digests of an earlier epoch, which Restore and Audit need, are accepted only with a path of at most 20 words to $c_t$, where $t$ is the end of the table just read.

Four rules limit what a lie can do. One server's claim may be displayed, but it never justifies lending a witness. It can rewind the reader by up to $\varphi$ blocks in each session, and so further over several lying sessions in a row. Those blocks are then read again. With the help of someone who holds address keys, or after a wipe, such a claim can also raise the next address index $a^{+}$, which no rewind lowers (§7).

- **B1.** Take from the server the length $\ell$, an anchor $\delta$ blocks deep with its opening (where $8\le\delta\le 15$), the links of hist, the digests over the range of each table to be read (§7), and the frontiers of rt and of the digest tree at the start of the first range. Digests take 64 bytes per block, or 0.2 MB per day. The roots must rebuild the anchor's rt, or the session is refused.
- **B2.** Begin every session with the rule Compare of §7, which rewinds the reader to the last height at which its digest tree is the server's. Display a spend, or a credit with its tie, only if it opens under the anchor and the digests held. A spend that does open is displayed.
- **B3.** The *lasting acts* are raising the frontier $z$ of §8, signing $`e_{\mathrm{max}}`$, and rewinding past $\varphi$ blocks in one session. They use the length $`\min(\ell,\ell_{\mathrm{max}})`$ of an agreed view. If two servers disagree, try another pair, and failing that wait. The *length cap* is $`\ell_{\mathrm{max}}=\ell_0+1.06\,\mathrm{age}+64`$, where age is the checkpoint's age by the clock, in blocks. No version is sent on an anchor above it.
- **B4.** Apart from the reader's state (§7) and answers under a link of hist that has left the chain (rule H3 of §8), delete only what lies under a checkpoint. Keep the closed record of each plan (§6) for good, with its $`e_{\mathrm{max}}`$, but without fixing whether it was mined. Before lending a witness, judge the fate of an earlier plan by the new plan's inputs, and not by how deep the servers say that it lies. The evidence is an input that the two plans share, or one that descends through fee notes from the earlier plan or from a plan that displaced it. Section 6 makes three exceptions: the rule Loan, the closing of records, and the height $W$.

**Theorem 4.2 (what a lie can do).** Let the clock and the checkpoint be true, and call a session *true* if its server is true and Compare does not refuse it.

- (a) On any fork, and after any earlier lies, the digests held in a true session are the chain's, and what the wallet displays is true of the chain. That a note is unspent in the open blocks is taken on trust.
- (b) With any servers, nothing is stolen. On a host that has its token (§6), nothing above the checkpoint is deleted except plans' randomness, replies and proofs, the state of the rule Wipe, and reader state or answers that are then read again. Unless two servers lie alike, the lasting acts rest on true facts, apart from $W$. If two do, the frontier can run ahead, and rule H4 of §8 then holds sends back for up to $`\ell_{\mathrm{max}}-\ell+\delta`$ blocks after the last lie, where $\ell$ is the true length. A chain that runs over 6% fast, or a slow clock, can stop lasting acts until a new checkpoint or an instruction from the user.
- (c) A true session drops every false fact among the credits, spends, gaps and hits. Compare refuses a true server only if its table ends below the edge, or if the rewind passes $\varphi$ blocks, or the reader's start, and no second server agrees. Omissions stay until an Audit (§7).

*Proof.* (a) and (c). After Compare, the wallet's $c_\eta$ is the server's, which is the chain's. Every digest held has a path to $c_\eta$, so it is the chain's digest at its height, or we have a collision. The digests that the session adds are the true server's. True digests fix the leaves (Lemma 4.1) and, through ties, the bodies. A false fact opens under a false digest or a false link of hist. The first kind lies at or above the height to which Compare rewinds, and is deleted there. The second kind fails under the true anchor, and H3 drops it. An omission changes no digest. A liar can push the edge above the true length, but only until a true table has one block past the last true digest. Then the digests differ, and Compare rewinds.

(b) Validators test the anchor and the signature, and B4 limits deletion. Of two equal views one is true, unless both servers lie. Even then $`z\le x(\ell_{\mathrm{max}})`$, and H4 holds sends back only until a true anchor reaches that epoch. If instead $`\ell>\ell_{\mathrm{max}}`$, the capped epoch lags behind the true one. ∎

With a checkpoint 90 days old, the wait in (b) is 1.5 epochs, or 2.3 on a chain that runs 3% slow, and [a toy with three servers](../../code/wallets/stateful-light-wallet/believed-tip/servers.py) comes close to both. Two liars can also delay sends through the rules of §6. For example, by faking a spend of a pending plan's input they make the host stop resending that plan, which can then hold up later payments to its address. Under (N), for an intact host with no far plans, Proposition 9.8 bounds these waits once the lies stop, with exceptions that last until an Audit, a voiding or an instruction from the user.

So a lie can buy false credits, hidden spends, omissions, delay, a recognizable anchor or a resync. A wallet that checks headers can use them in place of the second server in (V). They catch no omission, and any server can switch them off. In an ideal model of mining, with every header checked, we estimate that finality at depth $\varphi$ withstands a malicious hash rate of up to about a tenth of the honest one (§6 of [the options for stateful wallets](wallet-options.md)).

## 5. Memos, the device, and what a seed owns

What a seed owns on a chain $C$ is defined by a *recovery function* $\mathrm{Rec}(C)$. It takes the keys and the chain, and no counter or file. From state posts it takes only additional channel keys. This section lays out the bytes that make such a function possible.

Write $`F_{\iota}(\kappa;\cdot)=H(\kappa,\mathrm{par},\iota,\cdot)`$, truncated or expanded as needed. Here par hashes a format byte, the lengths, the parameters and the KEM's description. The function lo takes the low 8 bytes. We use ML-KEM-1024. A reader looks $g=2$ numbers ahead on a channel and $G=256$ addresses ahead in an account, and a note is *large* from 40,000 base units. The view root gives four keys, $\mathrm{ik},\mathrm{ovk},\mathrm{chg},\mathrm{hk}=F_0,\ldots,F_3(\mathrm{vr})$, for incoming payments, outgoing payments, change and the host's randomness.

**Addresses.** Each payer gets an address of their own. Address $`a<2^{54}`$ has its pk, a KEM key ek from the seeds $F_4,F_5(\mathrm{ik};a)$, and four *labels*. Label $`i<4`$ consists of $\lambda=F_6(\mathrm{ik};a,i)$, in 9 bytes, and $\lambda'=(a,i)\oplus F_7(\mathrm{ik};\lambda)$, in 7. The owner can therefore *invert* a label, by unmasking $(a,i)$ and recomputing $\lambda$, with no record of which addresses were handed out.

The *address string* is the format byte, pk, the labels and ek, 1,665 bytes in all. Its *fingerprint* is $\mathrm{fp}=H(\mathrm{par},\mathrm{string})$. A registry, read privately, maps $F_8(\mathrm{fp})$ to the string masked by $F_9(\mathrm{fp})$, so the fingerprint serves as a short form of the address.

**Channels.** A channel is a triple $(\mathrm{fp},i,\sigma)$, where $\sigma$ is a random byte. Let $(\mathrm{ct},K')$ be the encapsulation to ek with randomness $`F_{10}(\mathrm{ovk};\mathrm{fp},i,\sigma)`$. The channel's key is

```math
K=H(\mathrm{par},K',\mathrm{fp},i,H(\mathrm{ct})),
```

which binds the KEM's key to the address, the label and the ciphertext. The *channel tag* of number $`m<2^{16}`$ is $`F_{11}(K;m)`$. A payer who has only the seed and the address string can rebuild the channel by trying the 1,024 values of $(i,\sigma)$.

**Memos.** A memo has the format byte, a one-byte count of openings, and a 16-byte *entry* for each action, in order, with one more if $\mathrm{id}\ne 0$. Then come the openings, by rising $\lambda$, and a *tail* for text, in equal parts for each group.

An entry is made under a key $\kappa$ at a point $\pi$. It has a 6-byte tag, a 3-byte check $`F_{12}(\kappa;\mathrm{lo}(\pi),\mathrm{tag})`$, and a 7-byte field masked by $`F_{13}(\kappa;\pi,\mathrm{tag})`$. The point is always a note's nonce, so the mask is fresh even when a tag repeats.

| Action | $\kappa$ | $\pi$ | Tag | Field |
|-|-|-|-|-|
| Output to a payee | $K$ | $\psi$ | The channel tag of $m$ | $v,\xi$ |
| Output to oneself | chg | $\psi$ | Random, or a post tag (§7) | $v,\xi$ |
| Spend, or id | chg | $D$ | Random | $w$ |

The value $\xi=0,1,2$ says that the output's *text* is empty, is its group's whole part of the tail, or is its own quarter of that part. A text is filled with zeros and masked by $`F_{16}(\kappa;\psi)`$, and unused tail comes from $`F_{17}(\mathrm{chg};D)`$. An output has the blinding

```math
\mathrm{rcm}=F_{14}(\kappa;\psi,\mathrm{tag},\mathrm{field},[m=0],H(\mathrm{text})),
```

where the bit $[m=0]$ says whether it opens its channel. So the note's commitment authenticates its entry and text, and no separate MAC is needed. An output to oneself goes to the address index $`F_{15}(\mathrm{chg};\psi)`$, which is never handed out. A plan with no payee must have such an output.

An *opening* takes 1,620 bytes: $\lambda$, $\lambda'$, a check $`F_{12}(\mathrm{fp};\mathrm{lo}(D),\lambda)`$, the payer's own reminder $`(\mathrm{fp},\sigma)\oplus F_{20}(\mathrm{ovk};D,\lambda)`$, and ct. A payment with an opening is a *first contact*, and one without is a *repeat*. A channel fixes its label, its ciphertext and the tag of number 0, so sending its opening again repeats all three.

**The fee note** carries the change. Its address index and rcm are $`F_{18}`$ and $`F_{19}`$, under chg, of $w$, id, the transparent digest, all the tags and $`D_0,\ldots,D_{c-2}`$. This is how it comes to hash the whole bundle. The fee note fixes the descriptors, these fix each output's commitment, the commitment fixes $K$ and $[m=0]$, and $K$ fixes the ciphertext (Lemma 9.1).

**Randomness.** For each plan the host draws a fresh word $\zeta$. All random values, and a uniform order of the actions, come from $`F_{21}(\mathrm{hk};\zeta,\cdot)`$ applied to the whole request. That is the branch, avk, the inputs, the transparent part, the values, the fee cap, $e$ and $`e_{\mathrm{max}}`$, each $\mathrm{fp},i,\sigma,m,\xi$, the post index, and the text and its length. So two different requests get unrelated values even if $\zeta$ repeats. The host then drops $\zeta$, and leaves $\tau$ and $s$ out of what it sends to the device.

If $\mathrm{id}\ne 0$, the ground is id, and the last group is the first to show it. Otherwise the ground is the spend that falls last. The public expiry field is 0. We call a bundle *well-formed* if its descriptors, outputs, change key and memo are as this section describes, for any randomness, order, ground, numbers and inputs.

**The device** runs the recursive design's device checks, at any $n$ and under avk only. For each payee it is given the address string, $i$, $\sigma$, $m$ and the text. It tests the KEM key as in FIPS 203, and tests that $v$, $\xi$, $i$ and $m$ are in range, that tags and labels are distinct, that there are at most 255 openings, and that texts do not overlap. It builds ct, $K$, the outputs, $`k_{\mathrm{chg}}`$ and the memo itself, and includes the opening exactly when $m=0$.

It displays each fp, $v$, text and $[m=0]$, and the value kept, the fee cap, the deadline and the size of any post. It can also display the fingerprint of any of its addresses. It does not test the randomness, a post's contents or the chain, nor that $m$ is new.

**The recovery function.** An entry *fits* a key if its check passes and it recomputes its leaf. For an entry under $(\mathrm{chg},D)$, that leaf is the fee note.

- An opening *opens* $K$ on address $a$ if $\lambda'$ unmasks to an $(a,i)$ whose label is $\lambda$, the check passes, ct re-encrypts, and number 0 fits in the same bundle. A state post that lists $(a,K)$ also opens $K$ on $a$, if its entry and its bundle's fee note fit.
- A leaf with $v>0$ is *credited* if its entry bears a channel tag of an opened $K$ and fits $K$, on the pk of that key's address. It is also credited if its entry fits chg and the bundle's fee note fits.
- A credited note is *spent* if some pair on the chain is its $`(\mathrm{nf}_e,\mathrm{nf}_{e+1})`$.

A credit's depth counts from the later of the note and the first opener of its key.

## 6. The sender

A sender has two things to avoid: a repeat that the payee cannot find, and a second payment of one debt. Both turn on the fate of earlier plans on whichever chain mines the new one. So we first say how a host can know that fate, and then give the rules that use it.

### Records

A *release* is the sending of a version. A *loan* gives a plan's witness to an outside prover, who can then choose any anchor. Both are *dispatches*. A host tests the rules Parent, Meet and Wipe below, writes a *record* of the plan, and asks the device. It tests them again at the last step of every dispatch.

Only whole versions are released. Their anchor must be agreed, must not lie beyond the end of the last table read (§7), and must hold every input by a path. The host first records that anchor, with its block roots and the epoch, or else records the loan. After the host starts up, no version leaves before a session with a server.

Records stay off backups, as does a small file called the *token*. A host that finds no token concludes that it was wiped, unless the user says that the seed is new. The token holds the state of Wipe's conditions and its height $W$, which is 0 for a new seed and otherwise starts out infinite. The token and $a^{+}$ are saved before they are used.

A record's *verdict* is that its plan is mined or dead, and a verdict lapses if the root under which it was read leaves the view. Once the verdict is final the record is *closed*. It drops its randomness and reply, and keeps $D$, $`k_{\mathrm{chg}}`$, $w$, the notes, their order and the anchors. "Record" covers both kinds. A plan that is not mined is *finally invalid* once the final part of the view is past its date, or once the whole view lacks one of its inputs and the final part is off every anchor sent for it (see below). The host's *own* bundles are its records and, after a wipe, any agreed *row* (a mined bundle as a server gives it, §7) that shows one of its nullifiers and whose fee note fits. For Parent, a row supplies only the numbers $m>0$ that fit under $K$.

### Safe and dead

Roughly, an earlier bundle is safe if every chain that mines the present dispatch has it, and dead if no such chain does. Lemma 9.2 gives the conditions under which the following tests deliver that.

An own bundle is **safe** if a path puts its fee note under the anchor of the dispatch. A loan cannot rely on its anchor, so for a loan one of the inputs must also descend from that bundle through fee notes.

A plan $p$ is **dead** in either of two cases.

- (a) A safe record with another $D$ has spent an input of $p$. Or the present dispatch is not a loan, and the position test passes.
- (b) $p$ was never lent, its randomness, reply and proofs are erased, and each anchor sent for it is off the present one. If the present dispatch is a loan, no anchor at all must have been sent for $p$.

The *position test* detects a spend by a bundle that the host has no record of. It passes if, under the present anchor, a nullifier of one of $p$'s inputs is a leaf, and a path shows another leaf, or none, where $p$'s first output would lie beside it. Two anchors are *off* each other if their block roots, opened to rt, differ at some height, and each has a nonzero root at or above that height. No chain holds both.

### Parent: keeping numbers within the reader's reach

The payee asks for only $g$ numbers beyond the highest that it has seen, and stops asking for numbers eight or more below that. The sender must stay inside this window. For example, with numbers 0 and 1 safe and number 2 still unmined, Alice may send number 3, but number 4 has to wait until 2 or 3 is safe.

Number 0 on $K$ is *reached* if it is safe or in the present bundle. Any other number that is safe or in the present bundle is reached if it lies at most $g$ above a reached one. To send number $m$, the host requires that:

- if $m>0$, some number $\ge m-g$ is reached;
- every other plan on a number $\le m-8$ is safe, is dead or shares an input with this one;
- every earlier plan on $m$ is dead or shares an input;
- every plan on a number $\ge m+8$ is dead or shares an input.

If the user names earlier plans to this address as tries of the same debt, the host keeps their lowest $(i,\sigma,m)$ that the rule allows. Otherwise $m$ is the least number above those reached for which no plan has been sent, has been read from the chain or is live. If the rule bars that number, the host takes one whose plan is dead or shares an input.

If no number passes, the host waits or, if the user says so, opens a new channel on a random label that this account has never shown. It does that at once if no record has number 0. If no label is left, it needs a new address. The user may also declare a known address string to be a new contact. That contact takes any label, a new $\sigma$ and records of its own, and the user is warned that it may need a Tell (§7).

### Meet: paying a debt once

The host cannot tell a retry from a new debt of the same amount, so it asks. Each request shows the user all records of all accounts. Each line has the fp, $v$ and text, which closed and erased records keep, and the plan's present state: mined, *live* or *stopped*. A stopped plan was canceled, refused or found invalid. It may yet be mined, but the host does not resend it unasked. The user answers by *naming* the plans that were tries of this debt.

The rule is that each named plan must be dead or share an input with the request. A request that names a mined plan is refused, and the debt is reported as paid. A named plan of another account that is not dead, and has a free input on the chain, is first *voided*, by a payment to oneself from that input. A plan that is named, canceled or finally invalid is stopped, and erased as in (b). A record keeps whether its request was doubted, and a request that names such a record is doubted too.

Every new plan with a payee is such a request, even one that replaces an earlier plan. It is recorded only if the user has answered a list and no plan has been recorded since, and otherwise the list is shown again. The test and the recording are one atomic step. The parts of a split payment are recorded in one step on one list, and each must meet the rule.

The list grows by a line per send, so a screen may sort and search it. Shortening it to recent sends can lead to paying twice. An option hides a closed record once the user has answered a payment request whose list showed it as finally mined. That is safe if the user remembers it (`once_listed` in Lean, §13).

### Wipe: sending after the records are lost

A wiped host cannot list its lost plans, and one of them may still be mined. But it can bound where their inputs lie. Let $W$ be $\varphi$ plus the median of three servers' lengths. It is infinite while that median exceeds $`\ell_{\mathrm{max}}`$, and is read again if the user says so. The idea is that lost plans spend notes from below $W$, so the host can account for the plans by accounting for those notes.

After a wipe, the next address index $a^{+}$ skips a random amount in $[G/4,3G/4)$. Before any plan, its account's Sync must have run once with $G=2^{18}$. After a Restore (§7), the full sessions use that $G$ until one of them is answered. On two servers, Sync must have nothing left to ask, nullifiers included, below the lesser of $W$ and the anchor's length. Own rows join the list of Meet. They are decoded under every address string that the host holds, that of the request included, with all $i$ and $\sigma$ tried.

A request is doubted if the user marks it, or if it names a doubted record. A doubted request needs the same of all accounts, and an anchor past $W$. (An account that the restored state post does not list is read from that post's cursor.) In addition, each large note that Sync read below $W$ must be one of the following:

- spent by a safe record, or by a safe row that this request listed;
- absent, by gaps under the anchor, from every epoch tree from its birth to $x(W)+2$;
- if the user says so, spent by the request itself, in a *sweep*.

If the request is lent, the anchor and all of this evidence must be final.

A host may also learn of plans that it never made. Suppose that an agreed row above the last $W$ shows one of its nullifiers, with a $D$ that is new to its records and rows (which it remembers through rewinds), or that belongs to a record closed as dead. The host reports this and treats it as a wipe, resetting the token in the same save as the row. It stops its older records, and for them it replaces (b) by:

- (b′) $p$ was never lent, its randomness, reply and proofs are erased, the present dispatch is not a loan, and gaps under the anchor show an input of $p$ absent from every epoch tree from the $e$ of $p$'s first request to $`e_{\mathrm{max}}+1`$.

### The remaining rules

**Epoch.** At the request, $e$ is the epoch of the agreed anchor, under the length cap. A first version takes the larger of $e$ and the frontier $z$ of §8, and later versions keep their epoch for as long as it is valid. We set $`e_{\mathrm{max}}=e+1`$. If the user says so, it may be *far* in the future, and such a plan is never lent.

**Loan.** A loan also needs a large, final input. It may rely on final verdicts for Parent and Wipe, but never for Meet; an option withdraws this for Parent. If the rules bar a loan, the host proves the plan itself at once. A *pure lender* cannot do that. It waits, or voids the named plan, or adds as an input the fee note that descends from that plan's *rival* (another plan on the same input), even if the note is worth 0.

**Picks.** Anchors lie 8 to 15 blocks deep. A live plan locks its inputs. A note that was sent in a stopped plan stays locked until $e$ passes the highest mark that requests made on it (rule H4 of §8), unless that plan is named or the other notes fall short. Unlocked notes of this kind are picked first. If stopped plans bar Parent, the host takes one such note that lets a number pass, or failing that one from each barring plan. Otherwise it takes one that does not raise $n$.

The host takes all free inputs of named plans. Then, until the amount is covered, it takes final notes before others: the newest final fee note, unless that raises $n$, and then the largest. A note that a record lists as an input may be picked on the strength of a path that puts it under the anchor. A plan whose inputs' ages total more than 160 years is split or chained; a doubted request, only if the user says so. To issue an address the host takes $a^{+}$ and raises it, with no sync, post or limit.

## 7. The reader

The reader tries to find what Rec credits without reading the chain. It keeps a list of the labels, tags and nullifiers that could appear next, each with the height up to which it has been asked. Every find adds to the list: a label gives a channel, a number gives the next numbers, and a note gives its nullifier. The rules below run for all accounts together.

Heights count blocks: a table that ends at height $t$ covers blocks below $t$, and a question asked up to $h$ has been asked of the blocks below $h$.

**Tables.** A server's *table* covers a range of blocks. Its index is a hash table, addressed by a hash of the root and the key. It maps each tag (once per bundle), each word entered in an epoch tree and each id to a *position*, that is, a block and a place within it. Anyone can copy a tag, so equal tags map instead to a counted series of *pages*, which list the check, $\mathrm{lo}(\pi)$ and position of each. A second index holds the labels, and pages equal labels in the same way, with the opening's check and $\mathrm{lo}(D)$.

A *row* is a bundle's body (split by group, if it is wide), with its leaves' paths and its tie. A *lookup* is a batch of private reads. Depending on the load, a lookup of labels may instead download the top bits of the whole index. Digests are always downloaded whole.

### Sync

A *need* is something that Sync asks for, and a *hit* is a match in the index. The needs are:

- the unseen labels of the addresses $`a<G+a^{+}`$. Once $a^{+}>2^{18}$, Sync inverts all labels instead, and new addresses take a random $a$;
- on each $K$, the tags of the unseen numbers $m\le\mu+g$, where the *top* $\mu$ is the highest number reached. For this purpose only, unread hits count toward $\mu$;
- the nullifiers $`\mathrm{nf}_y`$ of large notes (below $W$, of all notes) and of recorded inputs, for each epoch $y$ that the session's tables reach.

On a hit the reader fetches the row. It checks the paths and the tie, and then whether the entry fits or the opening opens, in fixed time and whatever the value $v$. The lowest fit on the chain makes a tag or label *seen*. A tag counts as seen only under the key that it fits, since another payer can find a key of its own with the same tag by trying about $2^{48}$ tags. The fit raises $a^{+}$, and raises $\mu$ by steps of at most $g$. A number beyond that is credited once it is reached, or by Scan. Later fits of a seen tag or label wait for Audit. So does a fit of $m$ in a block above a seen number $\ge m+8$, and this is tested again before credits are displayed. Own rows are read whole.

**Heights.** Each need keeps the height up to which it has been asked. A need with an unread hit has the height of that hit's block, and a page keeps that of its first unread member. The least of all these heights is the *cursor*, which the server is not told.

A new need waits for the next lookup. A number starts at the least height among its address's needs and the row just read. A label waits for a full session, and starts at the start of the table being read or at the lower stored tip (see Sessions), whichever is higher. The nullifier $`\mathrm{nf}_y`$ starts at its note's block or the start of epoch $y$, whichever is higher, and is done at the end of that epoch. A note is *unchecked* until it has been asked from its block. If that block is below the table, the need moves up and leaves an unasked *stretch* (rule H4 of §8). A number $`m<\mu-7`$ with no hit, where $\mu$ is the seen top, is dropped once two servers have been asked for it past the block of $\mu$.

**Rounds.** Reads are padded to standard sizes, which blur how much the wallet has found. A *round* reads in turn $2^{12}$ labels, 2 openings, 128 tags or nullifiers, and 4 rows, with pages counted as rows. When more are needed, that *quota* is multiplied by the least power of two that suffices. If that would cost more than the table, the round downloads the table in the clear.

**Sessions.** The wallet runs three *timed* full sessions per day, even while versions wait, and makes up a missed one when it next starts. It may run more, and it takes its servers in turn. The end of a full session's last table is its *tip*. The wallet stores the tips of the last two full sessions that ran to their end.

- A *full* session reads the last 1,024, 2,048 or 4,096 blocks, the fewest that reach the tip of two full sessions ago, as lowered by any rewind. At 4,096 blocks the quota is 8 rows. If none of these reaches, it reads the table of each epoch since, twice, at 8 rows.
- A *short* session, on the same tables, precedes each request and each version, unless the last session since startup already reaches the anchor that is due. It asks only for nullifiers, with quotas of 64 nullifiers and 2 rows. It raises the limit on anchors (§6) and the value $\nu$ of §8, but it moves no range and uses up no server's turn. Below $W$, a full session takes its place.

After each round, a session repeats it only for addresses that are still behind. These have a label, tag or hit below the last session's tip, or any need in an ended epoch whose own table is being read, or any need below both $W$ and the table's end. Each repeat doubles $g$, and the extra numbers lapse if they are not hit. Below $W$ there are at least two rounds. Credits are displayed a fixed time after the session starts. The user may *park* an address, which leaves it to Audit.

**Bad answers.** A row that fails its path or tie is dropped. Its need is asked again from that height on the next server, unless another server has already answered it past that height with no hit. If the height is out of range, it is asked in its epoch's table. A position taken from a post is dropped once it has failed on two servers. A session is *answered* if it is not refused and runs to its end.

**Compare.** Let the session's tables run from $s$ to $t$. The ranges above give $s\le\eta$, and Restore sets the edge and both stored tips to its starting height. Before any lookup, the reader finds the greatest height $j\le\min(\eta,t)$ at which its $c_j$ is the server's. The frontier and digests of B1 give the server's values from $s$ on. If none of them is equal, the reader downloads the frontier and digests for the $\varphi$ blocks below $s$, and then for whole epochs, going back, until it finds $j$.

- If $`j<\min(\eta,t)`$, the chains differ, and the reader rewinds to $j$. If $\eta-j>\varphi$, this needs an agreed view, or the session is refused. The range of the tables is then chosen again. If there is no such $j$ at or above the height from which the reader started, it runs Restore again, on an agreed view.
- If now $`t<\eta`$, the server is behind, and the session is refused.
- Otherwise the session goes on, and raises $\eta$ as it reads each table's digests.

A *rewind* to $j$ puts the reader where it would be had it read only blocks below $j$, except that $a^{+}$ stays.

1. Delete the digests, hits, pages and rows of blocks at or above $j$, and the credits, spends and seen marks read from them. Delete each channel whose lowest opener is among them, with its needs and credits. Set $\eta:=j$.
2. Compute each top $\mu$ again from the numbers still seen. A number that was dropped on account of a deleted block is a need again, at height $j$. Needs that no longer qualify are forgotten, among them the nullifiers of deleted notes and of epochs that begin above $j$.
3. Lower to $j$ every height above it: those of needs, both stored tips, and the heights past which a server is recorded as having answered.

The files of §6 and §8 are not rewound. Their verdicts and gaps lapse by their own rules.

### State posts and recovery

A state post lets a restored wallet skip most of the chain. It is the text of an output to oneself, in a bundle with no payee. Its *post tag* is $`F_{22}(\mathrm{chg};e,b)`$, with $`b<4`$ drawn from the values not yet shown; if none is left, there is no post. Its length is 512 bytes times a power of two, less 2. Take a final height $h$ at or below the cursor, which we call the post's cursor. The post holds the reader's state as a rewind to $h$ would leave it:

- $h$ with $c_h$, and $a^{+}$;
- the positions of the notes, each with a bit for an open stretch, which Restore marks again;
- the incoming channels, as $a$, $i$, $K$, $\mu$ and a bit for each seen number;
- the payees, as $\mathrm{lo}(\mathrm{fp})$ and the labels shown;
- the parked addresses, and each account's *birth*, the height at which it began.

The design's device takes fewer than $2^{16}$ words of memo, entries included, so a post has at most $2^{20}-2$ bytes, about 1 MB. A post lists every note, however small, so a payer can swell it, and the reads of a Restore with it. At six bytes a position, the $2^{18}$ numbers of one address's four channels can overflow it. Restore then starts from an older post or from the account's birth.

Posts go out at random times 20 to 40 days apart, or when the user says so. A post spends the smallest large, final note, after a random delay, gives way to requests and is never far. After a wipe it waits until all accounts are synced.

**Restore** searches backward for a post, asking in epoch $y$ for the tags of $e=y-2,\ldots,y$. It takes the first final post that fits as in Rec and whose $c_h$ is the server's, and searches again if a rewind removes it. It reads the rows of the post's notes, with the digests of their epochs, and, in the same session, syncs onward from the cursor, its starting height. If that session ends before the edge passes the post's block, or gives that block another digest, Restore starts again. If the user asks for a *tight* restore, it reads 4 rows from every epoch, to hide the notes' dates. The notes' nullifiers start at the cursor, and the notes count as unproved, and are not picked, until their gaps pass.

With no post, Restore starts from the account's birth. That comes from the user or from another account's post, or else it is genesis; for a new seed it is the present. A birth that is too late hides notes until a Resync.

**Resync** trusts no post or birth, and reads from genesis. It follows an agreed deep fork, the owner's instruction, a payer's prompting (for that address), or optionally a clock, at the turn of an epoch. There are two depths of rereading.

- **Audit** of a range asks, in rounds and with $G=2^{18}$, for all labels (or inverts them, once $a^{+}>2^{18}$), all numbers $m\le\mu+g$, seen or not, and all nullifiers. It reads every hit and every member of a page that passes its check, credits each fit, and repeats the range until a pass over it finds nothing new.
- **Scan** downloads the labels, tags, checks and $\mathrm{lo}(D)$ in the clear. It inverts the labels, tests the checks under $(\mathrm{chg},D)$, reads the rows that are hit, and then tries all $m$.

An Audit can also be *queued*, when §8 finds a spend that Sync has missed. The disk keeps a height $\theta$, which is infinite while nothing is queued. Every Audit starts at or below $\theta$ and runs to the edge. Once an Audit of all addresses has been answered, $\theta$ becomes infinite again, unless it has meanwhile fallen below the Audit's start.

Last, a payer has three **repairs** for a payment that the payee has not found. In a *Tell*, the payer gives its position, and the payee runs separate rounds for that address, nullifiers included. A *late opening* sends number 0 again with $v=0$; it is exempt from Parent, and does not count as number 0 for that rule. *Fillers* are payments with $v=0$ on the missing numbers.

## 8. History of old notes

An input that was born before the epoch $e$ of its version is *old*. Its proof needs a gap for $`\mathrm{nf}_f`$ in every epoch tree $T_f$ from its birth to $e-1$. At ten payments per second the trees come to 40 GB per year, so the wallet has to ask a server for the gaps that it needs.

Most of this asking can be done in the clear. A nullifier that no version ever shows is just a random string to a server. So the wallet sends its first 24 bits, among decoys, and gets back the part of the tree around each prefix. We [compute](../../code/wallets/stateful-light-wallet/history/ask_bytes.py) 8.3 kB per tree for eight prefixes, and [a program](../../code/wallets/stateful-light-wallet/history/ask_check.c) that serves and checks such answers on a tree of full size sends as much.

The danger is a payment that is sent and not mined. Say that Alice's note was born in epoch 3, and she asks for $`\mathrm{nf}_3`$ and $`\mathrm{nf}_4`$ as those epochs close. In epoch 5 she tries to spend it, and miners drop the payment. The mempool has seen $`\mathrm{nf}_5`$ and $`\mathrm{nf}_6`$, and a new proof in epoch 6 would show $`\mathrm{nf}_7`$ too. Asking for one of these could tie her session to that payment. So she *marks* all three before she sends, and later fetches their gaps by private read. From $`\mathrm{nf}_8`$ on, she asks in the clear again. The rules below aim at one invariant: no nullifier is both asked and marked.

The wallet asks epoch by epoch, can spread its asks over servers, and proves the gaps itself. Two hosts on one seed ask for the same nullifiers, so a server that hears both can always link them.

### The rules

Let $u$ be the epoch of the agreed anchor. If answered sessions have read up to that anchor, let $\nu$ be $u$, subject to the length cap. Otherwise $\nu$ is at most the epoch that they have reached, less 1. The host asks only about trees below $\nu$, and its *frontier* $z$ is the next tree to ask about.

The host *tracks* its recorded inputs. It also tracks each large note whose nullifiers have been looked up privately from the note's block or a post's cursor, or marked as a stretch. Tracking ends when the note's spend is final, and resumes if that spend leaves the chain. The *tracked nullifiers* are the $`\mathrm{nf}_f`$ of these notes from their birth on, and one is *free* if it is neither asked nor marked. A marked $`\mathrm{nf}_f`$ with $`f<z`$ is *owed*, if its note is tracked or was removed by a fork.

An *ask* for $T_f$ is a sorted list of $`\omega\in\{8,16,32,\ldots\}`$ prefixes of 24 bits, and is saved before it is sent. Tracked nullifiers fill some slots and *decoys* fill the rest. Decoys are hashed from a random value on disk, fresh bits, par, the view and the ask. The answer is the tree's link in hist and, with their paths, all its leaves whose ranges meet a prefix. An ask is *open* while it has no accepted answer, and here a *hit* means finding the nullifier itself.

Asks follow sessions, and neither provers nor watch-only hosts make any. The disk keeps $z$, every $u$ seen, and the asks, marks and gaps, all under one lock. These are deleted only with a note that was spent under a checkpoint.

- **H1 (main asks).** If $\nu>z$, ask each tree in $[z,\nu)$ for all its free nullifiers, even if there are none, and set $z:=\nu$ in the same save. Trees come in runs of 16. The size $\omega$ covers all notes born before the run ends, and may fall only between runs. After a wipe, first wait until Wipe has synced all accounts, a delay that shows. With no token, discard the disk and let $z$ be the oldest note's birth (or $\nu$, if there is no note), rounded down to a multiple of 16. Then mark $`\mathrm{nf}_{u-1},\ldots,\mathrm{nf}_{u+3}`$ of every tracked note, before any ask. A host whose token the rule Wipe resets still has it, and keeps the disk.
- **H2 (asking again).** A note that is found late can have free nullifiers below $\min(z,\nu)$. The *echo* asks each tree once more for these, at the third timed session after its epoch closes, except when starting from the seed. Notes that have free nullifiers in trees whose echo is past go in *late* asks. These take a separate session at the first timed sync of each day, by a public calendar. They start from the rounded birth and share one $\omega$. A note that no request has used is neither credited nor picked while it has an open late ask, or a nullifier below $z$ that is free, or is owed and lacks its gap.
- **H3 (one verdict).** Accept an answer only as a whole, so that spoiling one slot does not show whether it held a decoy. The links must chain to the agreed anchor, the depth must be legal, the words must rise from 0, and every prefix must be covered. Otherwise replay the same ask, to the next server in turn. Do so too if its link leaves the chain, dropping its gaps and hits. A hit in $T_f$ shows the note as spent, so that it is not picked. If Sync has not read that spend, lower $\theta$ to the start of epoch $f$, and run the Audit after this session.
- **H4 (guard, then mark).** Before a request leaves, mark $`\mathrm{nf}_e`$, $`\mathrm{nf}_{e+1}`$ and $`\mathrm{nf}_{e+2}`$ of each input. The guard is that $e$ is a saved $u$, that any of these nullifiers below $z$ was marked by one of the host's own requests, and that $z\ge e$ if an input is old. A version past epoch $e+1$ counts as a new request, and a loan restricts its prover to epochs $\ge e$. Also mark the unasked nullifiers of any version seen. For a stretch, mark the unasked ones from the note's birth to one past the stretch's epoch; for a small note, do this only if the user says so.
- **H5 (owed nullifiers).** Fetch their gaps by private read, in the smallest batch of $4,8,16,\ldots$ that fits, with eight to a read. Each read has fresh randomness that is bound to its query and to the table's digest, and the batch gets one verdict. Each entry holds its path to the root of $T_f$, so these answers too stand under a link of hist and are dropped with it. A hit is treated as in H3, except that it starts nothing, since that would show the result of the read. It lowers $\theta$, is reported to the user, and waits for the next Audit that H3, the clock or the user starts. The default schedule, *tight*, makes a read beside the main ask of $T_f$ exactly when $f$, $f-1$ or $f-2$ is a saved $u$, whether or not anything is owed. The *lean* schedule, which also serves for tight's leftovers, reads separately, once $z$ passes the note's highest mark or the gap is needed. The *clear* option uses an ask.
- **H6 (waits).** Of all this, the choice of inputs depends only on H2 and on hits. A plan that has old inputs, or that relies on absence from a tree, waits for its gaps and for all open main and echo asks. On the tight schedule it waits for the private reads too. After a day the user, who is told what it leaks, may override any wait or guard. No instruction replaces a gap.

The private reads are those of Theorem 9 of [the page on non-spend proofs](../sets/pruned-epoch-nonspend.md). Given the table's true digest, fixed beforehand, whatever a client accepts from the table is true, barring a break of the hash, and its upload and verdict look like those for no item at all. The error is at most twice the advantage against key-dependent Ring-LWE (after Definition A.5 of [Sabhnani and Wu](https://eprint.iacr.org/2026/1816)) with $2^{70}$ more time, plus $2^{-118}$ and the probabilities of breaking a hash's binding and of guessing the read's seed or its input. We write $`\varepsilon_{\mathrm{read}}`$ for this sum. Ignoring key dependence, our instance [has block size 746](../../code/sets/pruned-epoch-nonspend/lattice_sizes.out) by the core-SVP estimate, against 624 for ML-DSA-65.

Three points need care. The first is the digest, which hist does not supply, so two servers have to compute it. The second is a norm bound, Lemma 10 of that page, which fails with probability $2^{-126}$, plus $2^{-63}$ once. Its proof reads the table only as a padded matrix. It needs pads that are hashed from the header of the last block covered, which binds the blocks' leaves and bodies and so each of our tables; we hash in the table's name and the number of the piece as well. And it needs a shape in range: from $2^{15}$ to $2^{18.3}$ entries, in a multiple of 2,048, at most 64 blocks of 2,048 rows under one key, and at most $2^{40}$ padded tables in all, over all valid headers. That page keeps each table in one piece, and its tables of bundles are too large for the range. We cut every table, those of §7 included, into pieces that are in range, each read under its own secret with the full quota, and fill up a small one with entries that hold only pads. [A test](../../code/wallets/file-keeping-wallet/wire_test.py) confirms the range for all the shapes that §12 prices.

The third point is the number $m$ of items in one read. The theorem is stated for up to eight, and the index of §7 is read 64 at a time. An entry then has $m$ slots, which those shapes count among their rows. Otherwise $m$, which is fixed by the shape, enters the proof only through the margin $\Delta/2-m$ of the client's test, where $\Delta$ is about $2^{24}$. That margin absorbs the wrap of a sum of $m$ digits, which is at most $m/2$. So the same proof serves for 64.

### What the asks show

Here the adversary controls servers, miners, the mempool, payers and payees. It can drop versions and crash the host. We hand it a *leak*, and show that a simulator with no keys can produce the asks from that. A value given *as a symbol* reveals only which other values it equals.

The leak consists of the versions and lookups of §§6–7, with nullifiers as symbols, the requests and their times, and the following list $\Lambda$:

- the times of sessions, $u$, $\nu$ and the first $z$;
- each $\omega$, the tree at which each late ask starts, and the tree and size of each private read;
- whether a version has an old input, and what it waits for;
- the credits that H2 releases, and the user's instructions.

**Theorem 8.1 (an intact host).** Take one intact host whose keys vr and nk the adversary lacks, honest provers, complete circuits and private lookups of nullifiers. Assume, as a heuristic, that versions can be simulated with error $`\varepsilon_{\mathrm{zk}}`$. Then no nullifier is both asked and marked, except under the clear option or on the user's instruction. Moreover, as long as neither exception arises:

- (a) Under any lies and forks, a simulator with no keys produces the asks and the times of releases from the leak, the servers' answers and the owed nullifiers as symbols. For $N_c$ tracked nullifiers, its error is at most $`\varepsilon_{\mathrm{zk}}+QN_c2^{-232}`$.
- (b) If the tables' digests are true, the simulator does not need the owed nullifiers. Each private read adds $`\varepsilon_{\mathrm{read}}`$, and the failure of the norm bound is added once.
- (c) Suppose also that no two servers lie, that the schedule is tight, that forks stay within $\varphi$, and that no stretch marks a tree outside the schedule. Then private reads show only their size.

*Proof.* H1 and H2 ask only for free nullifiers below the saved $z$, which never falls. H4 marks only nullifiers that lie at or above $z$, are already marked, or are unasked. This gives the invariant.

(a) Simulate the versions; cached proofs never leave the host. Replace the nullifiers by uniform values, one for each symbol, where twins on different forks share mk and so share symbols. The adversary lacks nk, so it meets a value $`\mathrm{nf}_f`$ only where the host or an honest prover shows it, or by a guess. They show it only in versions of epoch $f-1$ or $f$, and it is marked first: a far plan is never lent, and its later versions count as new requests. So an asked nullifier never shows, and it lies in one saved ask, which is sent whole. Each ask is therefore a replay, or $\omega$ fresh uniform prefixes. A verdict depends only on the prefixes and the answer, acceptance gives every slot a gap, and planting a hit means guessing 232 unseen bits. Everything else depends on $z$, the verdicts and the leak.

(b) Swap the uploads for empty ones, read by read. The theorem on private reads covers the upload and the verdict, for any reply. What an accepted read returns is true, and acts only through the choice of inputs, which is in the leak, and through $\theta$. A hit would be the spend of a marked nullifier in a version of the leak, so the simulator knows it.

(c) New marks other than stretches lie at or above $z$, and at most two epochs above a saved $u$, so they are on the schedule. No final spend leaves the chain. ∎

The leak goes beyond the tight list of §2. A server sees $\omega$ and its changes, and can date notes by these, by late asks or by instructions. A lent key lets its holder recognize nullifiers and plant hits. Sessions can also be linked by *planted* notes, which the adversary pays to the wallet in order to watch what follows. A payer and a server together see changes of size, late notes and stretches. A server and the mempool together can date the first send after a sleep or the turn of an epoch. They learn more on the lean schedule, with two lying servers, or when over four inputs stay unmined within three epochs. Without cached proofs, proving time shows a note's age.

Losing the files loses the marks, and then an ask can meet a version after all.

**Theorem 8.2 (wipes, rollbacks and copies).** After a wipe, rollback or copy, the simulation of Theorem 8.1 holds if the asked nullifiers are also given as symbols, with those of any private read whose randomness is replayed. Their equalities show the following.

- A nullifier that is asked twice links two sessions, stands out from the decoys and dates its note. Copies also show the number of notes, and replayed randomness can open a private read, which shows marked nullifiers.
- An ask can match a version that the asking host had not marked, and a session links all that it matches. That version may have been dropped long ago, or be sent later in an epoch below the asker's $z$.
- On an unnoticed copy, without (V), on stale servers, or for a note that was not tracked at the time, the version may also be in flight, or mined above the tables that answered sessions have read. It can be mined within those tables only after a lie or a false post, or if the note's address has been parked, or if the note is small and H4 left its stretch unmarked.

Once a single host is left, its asks are fresh for the trees from the lost $z$ onward that lie past the last lost mark.

*Proof.* Decoys are fresh, so only nullifiers repeat. Take a version that shows $`\mathrm{nf}_f`$ and is mined within the tables that answered sessions have read by the time $T_f$ is asked. It enters a nullifier in a tree by epoch $f+1$. Since the note is tracked, that nullifier was a need, and a need passes a block only once its hit there has been read, or by leaving a stretch (§7). So the version was seen or the nullifier was skipped in a stretch. In both cases H4 marked $`\mathrm{nf}_f`$ before the ask, since asks follow sessions. This step fails under a lie or a false post, and at a parked address, whose notes stay tracked but are no longer looked up. It also fails for a small note that is tracked as a recorded input, unless the user had its stretch marked.

Lost versions that can still be mined, or are mined above those tables, show only nullifiers of the epochs $u-1,\ldots,u+3$, given (V) and current servers. For the tables then reach the anchor, so such a version is mined in epoch $u$ or later, and has epoch at least $u-1$. The lost host's views were at most $\varphi$ blocks longer than the present one, so its requests and releases have epochs of at most $u+1$. No host is left that can prove a lost plan again, and a lent plan is not far, so its prover reaches epoch $u+2$ at most. H1 marks these nullifiers for the notes then tracked. Higher nullifiers were never asked or shown. ∎

**Theorem 8.3 (history loses no funds).** H1–H6 allow no note to be stolen or burned. Once the agreed anchor is true, an unspent note can be given all its gaps, if need be on the user's instruction, as long as each tree has one holder who answers.

*Proof.* Under a true hist, gaps and hits are true, and absent values have gaps (Lemma 3 of [the page on non-spend proofs](../sets/pruned-epoch-nonspend.md)). Validators refuse a false anchor, and a prefix enters nothing in a tree. H3 drops what was accepted under a false link, and H6 lets the user end any wait and ask for an owed gap in the clear. ∎

The delay has no bound, since servers that refuse sessions can stall $\nu$.

## 9. Funds

Two lemmas do most of the work. The first says that a fee note fixes its bundle. The second carries the host's tests, safe and dead, over to whichever chain mines its plan.

A plan is *mined* if a bundle with its $D$ is. Everything below holds barring accidents in the short fields of §5. Two tags collide with probability $2^{-48}$, which comes to $2^{-17}$ on a channel that uses all $2^{16}$ numbers. A forged entry fits with probability $2^{-80}$, or $2^{-56}$ after $2^{64}$ work to match lo.

**Lemma 9.1 (the fee note fixes its bundle).** Well-formed bundles with the same $D$ have the same actions, $w$, transparent part, output entries and openings. If such a bundle's fee note $`H(k_{\mathrm{chg}},D,\cdot)`$, at any value, is a leaf of $C$, then an approved, well-formed bundle with that $D$ is mined there.

*Proof.* We open the hashes from the outside in. $D$ opens to $`k_{\mathrm{chg}}`$, whose rcm opens to chg (and so vr), $w$, id, the transparent digest, the tags and $`D_0,\ldots,D_{c-2}`$. Each $D_j$ opens to its actions' kinds and cm, in order. An output's cm opens to $\kappa$, $\psi$, the tag, the field, $[m=0]$ and the text, which give its entry. If the bit is 1, then $K$ opens to fp, $i$, ct and $K'$. These fix the address string, and with it $\lambda$, $\lambda'$ and the check. ML-KEM derives $K'$ by hashing the encapsulation's randomness, and we count that hash among the ideal ones. So the randomness and $\sigma$ are fixed too, and with them the whole opening.

For the second claim, the hash domain of $D$ makes the leaf the fee note of a mined bundle that ends in $D$ (L2). That bundle's keys open to avk, so it was approved (L4), and by (Dev) it is well-formed. ∎

**Lemma 9.2 (safe and dead are true).** Assume (N). Let $C$ mine a plan $q$ that was run by the rules of §6, from files that no attacker has read or written, under any forks, tips and servers. Then $q$ has a dispatch whose safe bundles are all mined on $C$ below $q$, and whose dead plans are never mined on $C$. If the dispatch is a loan, the final verdicts on which it relies hold on $C$ in the same sense.

For plans that are dead by (b), the host must be intact, and no other copy may have held their randomness, replies or proofs. We also need (V) in four cases: for rows in a loan; for rows when someone malicious holds vr; for final verdicts in a loan; and for (b′) if a copy lent the plan.

*Proof.* If no copy ever lent $q$, (N) gives a release whose anchor $\alpha$ lies on $C$, and we take that dispatch. The leaves under $\alpha$ are those of $C$, in the same positions (L2). A safe record is a well-formed bundle whose fee note is such a leaf, so Lemma 9.1 applies. Now take a safe row. If only honest code holds vr, its fitting fee note is that of a well-formed bundle and fixes its tags, so the bundle pays the numbers that were read. Otherwise, by (V), the row lies on a valid chain. It shows one of the host's nullifiers, so it was approved (L4), and Lemma 9.1 applies again.

If $q$ was lent, we take a loan. Its final verdicts were read under an $\alpha$ that $C$ holds, by (V). For descent, the inputs of $q$ are leaves of $C$, and one is the fee note of an own bundle. That bundle is therefore mined, and its inputs, which are recorded or true by (V), are leaves too. Repeat.

Now suppose that a plan $p$ was read as dead, and yet is mined.

- (a) A safe rival would be mined on the same input, against L1. In the position test, the leaf shows a spend of an input of $p$, and by L1 the spender is $p$. But $D$ fixes the order of $p$'s actions and its first output, which would then lie in its position.
- (b) By (N), $C$ holds an anchor $\alpha'$ that was sent for $p$. It was sent before the erasure, so it was recorded. For a loan this is already a contradiction. Otherwise each anchor's nonzero roots lie within its prefix of $C$, so $\alpha$ and $\alpha'$ agree up to the lower of two such roots, and are not off each other.
- (b′) The plan is mined in an epoch $y\ge e$. This follows from (N) and the rule Epoch, since a copy that holds $p$ holds the $e$ of its first request, and no version lowers it. If a copy lent $p$, it follows from (V), since $p$ is mined after its request and $`\varphi<511`$. So $p$ enters $`\mathrm{nf}_y`$ in $T_y$, with $`y\le e_{\mathrm{max}}+1`$ (L5), which contradicts the gaps. ∎

### Finding payments

We first show that the money is there to be found, in the recovery function, and then that the reader's shortcuts find it.

**Theorem 9.3 (Rec finds approved notes).** Let $C$ mine an approved plan. Consider its notes with $v>0$ that go to the payer, or to an address string that an honest device gave out and whose fingerprint the user compared. Allow the KEM's failure rate $`\varepsilon_{\mathrm{dec}}`$ for each encapsulation tried.

- (a) With any host, the fee note, the outputs to oneself and the notes of number 0 are in their owner's $\mathrm{Rec}(C)$. The others are there after a late opening, which the payer can make from its seed and the address string in 1,024 tries.
- (b) If honest code ran the plan and (N) holds, they are all there at once. This holds under any Load, Drop, Fork, Lie, Post, Job, Reuse and Reveal, and after any past hosts whose files that code does not load. For a lent plan we also need (V).
- (c) Unspent credits can be spent from the seed, given holders of the epoch trees, complete proofs, an account with one signer, and the rest of P8 of [the safety statements](../systems/recursive-safety-statements.md): room on the chain, ages within the cap or cached proofs, and a sound table of upgrades.

*Proof.* (a) The txid fixes the device's memo (L4). The bundle has an input (L3), whose entry gives $w$. Public data then give $`k_{\mathrm{chg}}`$, and the fee note fits. $D_j$ fixes an output's cm and $\psi$, and the output's entry unmasks to the values that made rcm, for one of the two values of $[m=0]$. The fingerprint fixes the string of some address $a$, so Rec's tests undo the device's steps and open $K$. Since $K$ depends only on ovk, the string and ten bits, a late opening opens the same $K$, whose tags cover every $`m<2^{16}`$.

(b) For $m>0$, the dispatch of Lemma 9.2 found number 0 on $K$ in the same bundle, in a safe record or, for a loan, in a record with the final verdict that it is mined. Parent never takes number 0 from a row, so outside loans we use only what Lemma 9.2 says of records, which does not need (V). That record is mined, with its opening (Lemma 9.1). Apply (a).

(c) The leaf recomputes on an address that the seed opens, and its $\psi$ is unique (L1). Only an approval spends it (L4), and its gaps exist (Theorem 8.3). ∎

FIPS 203 estimates the failure rate of ML-KEM-1024 at $2^{-174.8}$. The condition on loans matters: without (V), a prover that borrows a repeat on the strength of a final verdict can hide it.

**Theorem 9.4 (the reader finds them).** Assume (N) and true servers.

- **FIND-0.** Let payer and payee be intact, and allow Drop and forks within $\varphi$. Let each address string be held by one contact, with one paying account, and let there be no Reveal, parking or repair. Then a note is seen by the second full, answered session over its block, counting from the last rewind to its block or below. Its credit also waits on H2.
- **FIND-1.** If the post that Restore takes is true, Restore gives the state at its cursor. Let $a_0$ be the value of $a^{+}$ after Restore, and $a_1$ its value after the first full, answered session. The Restore *covers* the addresses below both $a_0+2^{18}$ and $a_1+256$. FIND-0 then follows for payments that meet its terms, to each address that is covered by every Restore since it was issued, where all of these started from true posts or births. Take an address below the first bound that all the earlier of these Restores cover. It is also below the second bound if it has a first contact below the end of that session's tables, and no rewind has removed it by the session's end. The change of a lost version is found if Sync asks for one of its inputs, and leaves no stretch over the version's block. It does not ask for small notes above $W$, for notes that it leaves to Audit, or for a note whose memo a malicious payer spoiled in a short fork after it was picked. Such change waits for Audit, or in the last case for Scan.
- **FIND-2.** Under any Load, Fork, Reuse and Post, an Audit from genesis finds the notes of Theorem 9.3(b), under its hypotheses, if runs of unused addresses are shorter than $2^{18}$ or the labels are inverted. The exception is the wallet's own notes in bundles none of whose inputs Audit reaches. Scan computes Rec, so it finds those too, and keys that only a post opens.

*Proof.* True servers and forks within $\varphi$ give (V). Call the chain of the session's server its *view*. After Compare, the blocks below the edge are the view's (Theorem 4.2(a)), and the reader's state rests on those blocks alone. FIND-0 takes five steps. Steps 1 to 3 are about any valid chain, and steps 4 and 5 are inductions on the reader's moves.

1. *Each label, and each tag under its key, has at most one fit.* A copied tag fails the check or the leaf, which depends on $K$. A copied label opens nothing, since number 0 must fit in the same bundle. Copies only add members to a page. Of two plans on one number, the later found the earlier dead or shares an input with it, so no chain mines both (Lemma 9.2 and L1). Only the one contact can make an opening that opens, and it uses a label for one channel only, so the same holds for labels.
2. *Each payment has a chain of ancestors.* By Parent and Lemma 9.2, a mined $m$ ends a sequence that starts with its label and number 0 and rises by steps of at most $g$, each member mined at or below the next. So whatever the reader has seen, the first unseen member is a label or is at most $\mu+g$. It is a need, unless it has been dropped.
3. *Low numbers lie low.* Let a plan $q$ on a number $m'$ and a plan $p$ on $m\le m'-8$ be mined separately. If $p$ was recorded before $q$'s dispatch, that dispatch can only have found it safe, so $p$ lies below $q$. Otherwise $p$'s dispatch found $q$ dead or shared an input with it, against Lemma 9.2 or L1. Hence $p$ lies above no seen number $\ge m+8$, and is not left to Audit.
4. *A need's height is at most that of its fit, and a dropped number has no fit.* We show that every move of the reader keeps this on the view. A true table never raises a need past a hit. A number is dropped only with no hit and at a height past the block of $\mu$, while its fit would lie at or below that block (step 3). Let a number $m$ with a fit become a need, because a row is read, a hit is found or $g$ is doubled. Before that, $m>\mu+g$ for the seen top $\mu$, or $K$ was not open. So its first ancestor that was unseen at that time was a need of the same address, or lies in the row just read. The starting height is at most the height of either, and so at most the block of $m$. A label becomes a need no later than its address is issued. If it does so after the last full session, the blocks below that session's tip, as lowered, were read before the address was issued, and cannot hold its fit. The label starts at or below that tip, unless the session has already cleared earlier epochs, and then the address is not yet issued. When labels are inverted, one height stands for all of them. Growth of the chain adds fits only at or above the edge, and no height exceeds the edge. After a rewind to $j$, the fits below $j$ are common to both chains, and all others lie at or above $j$. Every height is now at most $j$ and has not risen. A number that is still dropped was dropped on a block below $j$, and had no fit. By step 3 on the new view, a fit would lie at or below that block, where nothing has changed. A number that returns had no fit either, and so has none below $j$.
5. *Two sessions suffice.* Let $T'\le T$ be the two stored tips. We claim that no label, tag or hit ever lies below $T'$ between full sessions. A rewind keeps this, since it maps all heights and both tips by $\min(\cdot,j)$ and restores numbers at $j$. Short sessions read only own rows, which add only nullifiers, and a new label takes its height in the next full session. Such a session has $s\le T'$ and, since it was not refused, $t\ge\eta\ge T$. So its first round asks every label and tag from its height up to the end of the first table. A new need starts no lower than $T'$, since it starts at an existing need, at a hit's row or, for a label, at $T'$ or above. The session repeats its round as long as a label, tag or hit lies below $T$, and clears each ended epoch before it goes on to the next. Quotas grow to fit, so a round raises every need that it asks and reads every hit already found. A further round is therefore caused by a hit, row or member of a page that is new in this one, and a table has finitely many. An answered session thus ends with nothing below $T$, which becomes the new $T'$. A session that breaks off leaves the tips alone, and lowers nothing.

Now let the note lie in block $b$. After the first full, answered session over $b$ we have $T>b$, and rewinds to heights above $b$ keep this. After the second, $T'>b$. If the note were still unseen, its first unseen ancestor would be a need (steps 2 and 4) of height at most $b$ (step 4), against step 5.

The wallet's own notes lie in bundles that it has recorded. Such a bundle enters the nullifier $`\mathrm{nf}_y`$ of a recorded input in the index (L5), where $y$ is the epoch of its block. That need starts at or below the block, and is raised past it only by a lookup that covers it. So the first session over the block hits it, and own rows are read whole.

For FIND-1, a post's cm fixes its text. Its tag has the epoch $e$ of its request, and it is mined by epoch $`e_{\mathrm{max}}+1=e+2`$ (L5), so Restore's search can find it. Its $c_h$ fixes the chain below the cursor, memos included, and no need lay below the cursor. So the restored state meets step 4, with both tips at $h$. The post's tops are those seen below $h$. A number eight or more below one of them has its fit, if any, below $h$ too (step 3), and so was seen.

Labels need one more word, since the lost host may have issued addresses after the post. For addresses issued after Restore, step 4 stands as it is. For the others we use induction on the Restores since the address was issued. Each unseen label of an address below $a_0+2^{18}$ is a need from the start, at height $h$, and we claim that it has no fit below $h$. A Restore with no post starts at a true birth, below which nothing fits. If the address was issued after the post was made, the blocks below $h$ had been read by then. Otherwise the host that made the post either issued the address or started from an earlier Restore that covers it. So the label met step 4 on that host, whose cursor was at least $h$. If the address is below $a_1+256$, the label stays a need until it is seen, and so meets step 4 on the new host too. For the last claim on addresses, a first contact below $h$ was seen, so the post's $a^{+}$ lies above the address. From $h$ on, the first answered session asks each of its tables for these labels, and reads the openings that they hit in the same round. An opening that opens raises $a^{+}$ past its address.

Later own bundles show through the nullifiers of notes already found, by induction on height. The induction stops only at a bundle none of whose inputs is asked for at its block.

For FIND-2, ancestors exist under any Load, by Lemma 9.2 for safe bundles. Audit ignores what was marked as seen, reads every member of a page that passes its check, and stops only when a pass finds nothing new. So it reaches each label, by inversion or by induction on the address index, and then each number, by induction along its ancestors. Own bundles follow as before. For Scan, the device bounds $i$ and $m$, labels invert, and every own credit or post lies in a bundle whose fee note fits. ∎

The lag from mining to credit depends on how often the wallet syncs. [In our toy](../../code/wallets/stateful-light-wallet/simulator/credit_lag.py) (§13), with three syncs per day, one every 384 blocks, the mean lag was 199 blocks and the longest was 384. At lower rates H2 begins to hold credits, and the toy holds somewhat more than H2 does. With one sync per day the longest lag was 0.84 epochs. With one every 2,048 blocks, 14% of credits took more than the epoch that the game allows.

A false post can omit notes, add tags to the reader's needs and make the sender repeat a label. A lying server can omit notes too, sometimes until an Audit.

**Theorem 9.5 (credits are true).** In a true session (Theorem 4.2), under any Post or Load and after any earlier lies:

- (a) A credited note is mined, belongs to the wallet, has no twin, has the value and text displayed, and is in Rec. A note displayed as spent is spent.
- (b) Let a large note be checked and its address not parked. Take a later spend of it, by any signer, and let no lying server's table have covered its block since the last rewind below it. Then the spend shows at the first true, answered session whose index and anchor reach that block.

*Proof.* (a) By Theorem 4.2(a), the digests held are those of $C$. The path makes the leaf one of $C$'s, recomputing it binds pk, $v$ and the text, and L1 bars twins. Ties put the entry on the chain, and also the opener of its key, which is an opening or a post that the reader has read and not deleted. Sync applies Rec's tests to these, so Rec credits the note. A path to $`\mathrm{nf}_e`$ shows a spend (L2), and so does a hit under a true hist (L5).

(b) A spend that is mined in epoch $y$ enters $`\mathrm{nf}_y`$ in the index (L5). That need starts at or below the spend's block (§7), and only a table that covers the block can raise it higher. Such a table is true, and so gives the hit. No table skips the block either: a checked note's nullifiers have been asked up to the end of some table, which is at or above the lower stored tip, and every session starts at or below that tip. An answered session reads the row. ∎

The spend of a small note shows only at an Audit. With false digests a server can display false facts until the next true session (Theorem 4.2), and can also learn an output's $\xi$.

### Waiting

**Theorem 9.6 (KEEP).** No spend or fee occurs without an approval. As long as a version's anchor stays on the chain and the consensus branch is unchanged, only a bundle that the same account approved can invalidate it before its date, by spending one of its inputs. This has the conditions and the exclusions of Lemma 3.1(i). If a fork removes the anchor but not the inputs, and the host still has the plan's randomness and reply, the same approval serves for a new version, on the terms of Lemma 3.1(ii).

For the waits, assume (V), (N), a true clock and checkpoint, and that no agreed view lacks a block that was final in an earlier one. On one intact host, alone on its seed as in §2, whose files no attacker reads, and that can prove its own plans, a request funded by notes that no live plan locks waits only for:

- (i) a session, the rows of its inputs, a lagging anchor or table, a second server, the length cap, or H2, H4 or H6;
- (ii) held or stopped plans to the same address: one on number 0, plans on $g$ numbers in a row, or one eight or more numbers below or above;
- (iii) a rival that locks a named plan's input, the voiding of a named plan, or a view that is behind a named plan's anchor, which takes $\varphi$ blocks and one nonempty block.

With no instruction from the user, no far plans and a chain that stays below the length cap, the waits on (ii) and on a rival in the request's own account end at length $(e+3)E+527$, after one nonempty block and a session, where $e$ is the greatest epoch of a request on an input of such a plan. For $e\ge 1$, that is up to $3E+7$ blocks above the length at which that earlier request was made.

*Proof.* The first paragraph follows from L4, since $D$ holds the fee cap, and from L1 in its precise form, clauses (i) and (ii) of Lemma 3.1.

A request waits only if one of the tests of §§4 and 6–8 fails. Loan never makes it wait, since the host then proves the plan itself, and Wipe is idle. For an agreed row that shows one of the host's nullifiers lies on a valid chain, by (V), and so was approved (L4). The request came from this host, which records a plan before it asks the device, so the row's $D$ is that of a record. The row's view holds the final blocks on which any record was closed as dead, so that plan is not mined there (as in the proof of Lemma 9.2). Item (i) lists the tests other than Parent and Meet. For Parent, let $\mu$ be the highest number reached. A mined plan is reached once the anchor passes it, since the numbers that its dispatch found safe are mined below it (Lemma 9.2). If no number is reached, number 0 is not safe. Otherwise the host may take any number up to $\mu+g$ that is unused or whose plans are dead, so it is barred only if unmined plans that are not dead hold all $g$ numbers above $\mu$, or one holds a number eight or more away from those that are free. These are the cases of (ii).

For the bound, let $p$ be a barring plan or a rival, in the request's account, and $e$ as stated. A request of epoch $e\ge 1$ is made at a length of at least $eE+512+8$. Every plan on an input of $p$ has $`e_{\mathrm{max}}\le e+1`$, so it is past its date from height $(e+3)E$, and finally invalid $`\varphi<511`$ blocks later. Its marks reach no higher than $`\mathrm{nf}_{e+2}`$. From length $(e+3)E+512+15$ on, a new request has epoch $e+3$ or more, so the input is unlocked. If $p$ has an input that is spent, it is safe or is dead by (a). If an input is not a leaf and $p$ was not lent, each anchor sent for it held that input, and so is off the present one after a nonempty block. Then $p$ is dead by (b). In the remaining cases $p$ has an unspent leaf as an input, by (V) if it was lent. Picks takes one from each such plan if need be, and a request that shares an input with $p$ passes every clause of Parent and Meet on $p$.

For (iii), let $p$ be named and not mined. Suppose that an anchor sent for $p$ is a prefix of the view, up to its last nonzero root, or that $p$ was lent on a final input. Then an input of $p$ is a leaf. If that note is free, the request or the voiding takes it. If it is locked, a live rival holds it, or a stopped one whose highest mark has not been passed. If it is spent, $p$ is dead by (a). In the remaining case $p$'s anchors are off once the view passes them, and (b) holds, since naming erased $p$. ∎

A stranger who holds a version of a stopped plan can still have it mined in place of a later plan on the same input. Both were approved, and Lemma 10.3 shows that this cannot be avoided.

Three epochs are about eleven days, against the two epochs that KEEP allows, and each new held version starts the wait again. [Our toy](../../code/wallets/stateful-light-wallet/simulator/retries.py) waited 3.0 epochs in one such scene, and 6.8 when they were chained. A request whose funds are locked by a live plan also waits, up to $3E+7$ blocks from that plan's request after the first epoch, unless that plan is canceled. Far plans, a slow clock or a single server can make a request wait without bound. So can a named plan of another account, whose input the request cannot share: each voiding takes an approval, and can be held in its turn. A pure lender also waits $\varphi$ blocks and, for a named plan, for its rival's change.

The user can cut these waits short. Naming the plan that is in the way ends a wait on (ii) or on a rival at once. But then only one of the two is mined, and whoever withholds them picks which. For (ii), an unused label or a new address does as well. When (V) fails, or a fork orphans a named plan that is far or belongs to another account or a copy, the way out is to stop naming it, which may pay twice.

### Paying once

**Theorem 9.7 (ONCE).** An approval has at most one effect on a chain. Assuming (N), the following also hold.

**ONCE-1.** Take one host that is never wiped, rolled back or copied, whose files no attacker reads, and that does not use Meet's option to hide closed records. Allow any forks, tips and servers, and a Reveal of vr; a loan that relies on rows also needs (V). Then each request lists every earlier plan of that host, and no chain mines the request together with a plan that it named. So a user who names every plan of a debt, and stops on seeing one mined, pays it at most once.

**ONCE-2.** After a noticed wipe, suppose that:

- nobody reads the files, old or new, and no other host acts;
- (V) holds, and the restored post and the births are true;
- once Wipe's conditions have been met, no rewind goes below $W$;
- no view that was agreed earlier is longer than $W$, as when two of the three servers are current at each reading.

Let $q$ be a doubted request that is made as one plan, and that counts as swept only the notes that it spends itself. Let $p$ be a lost plan. Then $p$ and $q$ are not both mined, unless $q$'s request listed $p$, or $p$ lies below the post's cursor, or $p$ has no large input below $W$ that Sync had read by $q$'s first dispatch. Now let the host be intact before and after the wipe, and not use Meet's option to hide closed records. Let the user act as in ONCE-1, mark the requests for a debt as doubted until one of them is recorded, and make each as $q$ is made, to the address string of the lost tries. Then the debt is paid at most once, apart from the last two exceptions.

*Proof.* All versions of a plan spend the same input, so at most one is mined (L3 and L1).

For ONCE-1, a record is written before the device is asked, closed records stay, and the answered list misses no record. At the dispatch of Lemma 9.2, each named plan shared an input with the request (L1) or was dead. The tests for dead plans read records, leaves and gaps, and rows enter only in the descent of a loan. Of two requests on one debt, the later named the plans of the earlier.

For ONCE-2, let both be mined, and take the dispatch of $q$ in Lemma 9.2, at which Wipe was tested again. Take a large input of $p$ that Sync read below $W$; no rewind has dropped it. Wipe accounted for it in one of its three ways. If $q$ or a safe record spends it, L1 fails, since both are mined on $C$ and neither is $p$. If a safe, listed row spends it, that row is $p$. Otherwise it is absent from every tree up to $x(W)+2$, under an anchor that $C$ holds. We show that the mined version of $p$ has $e\le x(W)+1$. It then enters a nullifier of that note in a tree by epoch $e+1$ (L5), a contradiction. By Epoch and H4, a request and a release have an epoch of at most $x$ of a view agreed at the time, since $z\le\nu\le u$, and such views are no longer than $W$. If $p$ was lent, it is not far, so $`e\le e_{\mathrm{max}}\le x(W)+1`$. If not, (N) gives a release of the same epoch.

For the last claim, the first request recorded after the wipe is marked, and each later one names it, so all are doubted. Two lost plans, or two later ones, are not both paid, by ONCE-1 for the host before or after the wipe. A lost plan and a later one are both mined only in the three exceptions, and in the first the list showed the debt as mined, with its payee, value and text, so the user stopped. ∎

Whether a lost plan was lent decides which of its inputs lie below $W$. If it was lent, its large, final input is below $W$. If not, every input is, since $C$ holds an anchor that was sent for the plan and that includes them. It follows that the third exception arises only when the inputs are small or Sync missed them. Sync misses a note if the note is at a parked address or left to Audit, if both servers omit it, or if a short fork by a payer spoiled its memo. The list includes plans below the cursor only when the user asks for them.

The guarantee also has a price: three servers, a second catch-up, and then either a wait of 7 to 11 days, or $\varphi$ blocks and a sweep of each account. The wait grows to 21 days if lost versions are mined late, and can be endless beside a second device. Two servers that overstate the length add up to $`\ell_{\mathrm{max}}-\ell`$ blocks, and a slow clock stalls it.

Outside the theorem's hypotheses a debt can be paid twice, for example in these ways.

- A malicious host, a second host, or an unnoticed Load, which can revive a plan that was dead by (b). These are ONCE-3.
- After a wipe, a request that is not marked as doubted, an old seed that is declared new, a sweep that is split over several plans, or a retry to a new address string, under which the lost payment is listed with no payee.
- After a wipe, a false post or birth, a fork or rewind that goes below $W$, or servers that understate the length from which $W$ is read.

### Waits after a lie

Theorem 9.6 assumes (V). If two servers have told the same lie, the reader recovers at the next true session, though the files of §6 and §8 still contain whatever the lie left in them.

**Proposition 9.8 (waits after a lie).** Assume (N). Take a host as in Theorem 9.6, with a true clock and checkpoint, no far plans and no instruction. Let servers lie in any way until some moment, at which the cap is $`\ell_{\mathrm{max}}`$ and the true length $\ell$, and from then on let (V) hold, all servers be true and the chain stay below the cap. Put $`\Delta=\max(\ell_{\mathrm{max}}-\ell,0)+15`$, and call a plan *old* if it was requested before that moment.

- (a) After $\Delta$ blocks, one day and a session, H2, H4 and H6 hold a request back only as they would without the lie.
- (b) After $\Delta+3E$ blocks, one nonempty block and a session, no old plan bars a request under Parent, Meet or a lock. There are three exceptions: a plan that was lent and has no input on the chain; a plan that is mined, or has an input spent, in a row that the lie omitted, until an Audit covers that row's block; and a named plan of another account, until its voiding is safe. (A named plan that is mined ends the request, as always. If a later plan has taken an old plan's input and is held, the wait is that of Theorem 9.6 for the later plan.)
- (c) If the lie reset the token, every request waits for the sessions that Wipe and H1 require. A doubted request waits up to $\varphi$ blocks longer than in (b), with the same Audit for an omitted row. If $W$ was read as infinite, it waits for the user to have it read again.
- (d) An old plan whose record was closed as dead may be mined, up to the time in (b). If its row lies below the last $W$, it counts as a mined plan in (b) and (c). Otherwise, reading the row resets the token and stops all records, among them the plans requested in the meantime. With the exceptions of (b), the waits on these, and those of doubted requests, then end at the time in (c) or $3E+\varphi+15$ blocks after the last such reset, whichever is later, after one nonempty block and the sessions of (c). If the lie omitted the row, the reset comes with the first Audit that covers its block.

*Proof.* Let $`X=x(\ell_{\mathrm{max}})`$. By B3, $z\le X$, every old request has $e\le X$, and every anchor sent until that moment lies at or below $`\ell_{\mathrm{max}}`$. Later anchors are true. The agreed anchor passes $`\ell_{\mathrm{max}}`$ within $\Delta$ blocks, and reaches epoch $X+3$ within $3E$ more.

(a) At epoch $X$ the guard of H4 passes, and every tree below $z$ is closed. The asks and reads that were accepted under false links are replayed and answered (H3), and false hits go with their links. A note that is born below $z$ after the lie has free nullifiers that no main ask covers. The echo or a late ask takes them within a day.

(b) An old plan $p$ has $`e_{\mathrm{max}}\le X+1`$ and its requests mark up to $X+2$. False verdicts lapse at the first true session. A record that was closed on one has lost its randomness and reply, and is otherwise like a stopped plan. At epoch $X+3$, $p$ is finally invalid or finally mined, and its inputs are unlocked. If $p$ is mined, it is safe once its row has been read. Otherwise argue as for Theorem 9.6. An unspent input in the request's account is picked first and shared. A spent one makes $p$ dead, by (a) of §6, once the row that spends it has been read. If no input is a leaf and $p$ was not lent, each anchor sent for it has a nonzero root that differs from the chain's, since it held an input by a path. So it is off the present anchor once that has a nonzero root above it, and (b) of §6 holds. Where (b′) replaces (b), the trees up to $`e_{\mathrm{max}}+1\le X+2`$ are closed and hold no nullifier of that input.

(c) A finite $W$ is at most $`\ell_{\mathrm{max}}+\varphi`$. The host has lost no plan, so each large note below $W$ is spent by a record, which is safe once its row has been read, or is absent up to $x(W)+2$, and those trees are closed $3E$ blocks after the anchor passes $W$.

(d) Only such a record, or a bundle that the host never made, resets the token on true servers, and an intact host has none of the latter. By L5 it is mined by the end of epoch $X+2$, and unless the lie omitted it, the next session reads it. Below the last $W$ the row resets nothing, and the record is safe once it has been read. Otherwise the new $W$ is the true length $\ell'$ at the reset, plus $\varphi$. Apply (b) and (c) from the reset, with $\ell'$ in place of $\ell$ and the larger of $\ell'$ and $`\ell_{\mathrm{max}}`$ in place of $`\ell_{\mathrm{max}}`$. No record is falsely closed after the lie, so each further reset comes from another such row. ∎

A plan under the first exception in (b) holds its number until the user opens a new channel, and a request that names it waits until the user stops naming it.

## 10. Privacy

Some leaks come with the approach. Under their hypotheses, and in the games of §2, the first two lemmas apply to wallets that number their payments and meet FIND-0, and the third to those that meet ONCE-1. They force a leak of each kind, though not our particular thresholds.

**Lemma 10.1 (waits).** Let readers ask $g$ tags ahead, under the keys of mined openings, and let the requests fix which payments are first contacts. Suppose that an opening is held and no other key is open, or that every tag that readers ask for, on every open key, is held. Then a payment requested as a repeat must wait, be sent with an opening, or reuse a tag.

*Proof.* Hold those payments for longer than the lag that FIND-0 allows. By FIND-0 the repeat cannot use a tag that nobody asks for, and all the others have been shown. Sharing an input with a held payment gives it no further tag. Another wallet's repeat, with the same allowed leak, leaves at once and with no opening, so the difference shows. ∎

A wallet escapes this lemma if the address string already holds the key for its tags, or if it dates its tags.

**Lemma 10.2 (reads).** The servers of linkable sessions see when arrivals exceed what a fixed quota reads within FIND-0's lag, unless sessions always read, in the clear or not, as many rows as arrivals could fill. That may be all that the chain adds, a public class such as a format or bucket, or a cap.

*Proof.* Arrivals can lie in $k$ different rows. If the sessions within the allowed lag read a fixed, smaller number, some note is late. So they read more, and servers can count reads. ∎

**Lemma 10.3 (rivals).** Let a held, live plan spend the inputs of a stopped plan $p$, whose anchor still stands and whose version can still be mined. Then a retry of $p$ shares an input or waits.

*Proof.* Before its date, only a spend of one of its inputs invalidates $p$ (L1), so ONCE-1 leaves no third way. ∎

### Openings

An opening should hide its channel's key from third parties, and hide its address from those who do not already have it. A *holder* of an address is anyone who sees its address string, its fp, its owner's ik or its payer's ovk. State posts list channel keys and labels, and only chg masks them (§7), so in Theorems 10.4–10.6 the adversary never holds an honest account's chg.

Let $J$ count addresses and channels. We assume two properties of the KEM, each for one challenge under a key that the adversary picks from up to $J$, with decapsulation under all of them. Guessing that key bounds each advantage by $J$ times that for a single key.

- It is CCA-secure, with advantage $`\varepsilon_{\mathrm{cca}}`$. [Almeida et al.](https://eprint.iacr.org/2024/843) give a machine-checked reduction for ML-KEM.
- The pair $(\mathrm{ct},K')$ looks like a *keyless sample* (a ciphertext drawn without any key) and a uniform key, with advantage $`\varepsilon_{\mathrm{spr}}`$. This is [Xagawa's](https://eprint.iacr.org/2021/1323) SPR-CCA. Lemma X in Appendix D of [the standard-parts design](../systems/standard-parts-design.md) treats it for ML-KEM-1024.

Let $\gamma$ bound the probability of any one ciphertext, under fresh randomness or as a keyless sample, and let $`\varepsilon_{\mathrm{dec}}`$ be the failure rate, as in Theorem 9.3. Let $N_o$ count the honest openings. Both theorems model $H$ and ML-KEM's rejection hash as random oracles, with $Q$ queries to the two, and count each opening that the adversary submits as one of its queries.

The second oracle is needed because a decapsulation oracle does not say whether ct re-encrypts, so the games in the proofs that call one drop that test of Rec. The test matters only if number 0 fits under a $K$ that hashes the rejection key, which stays hidden until the 256-bit secret behind it is queried. That costs $O(QJ)2^{-256}$, within both bounds.

**Theorem 10.4 (links between openings).** Take an address of which the adversary is never a holder. Equal labels, channels and requests show, as do positions and lengths. Apart from that, its registry rows and the first four fields of its openings are uniform, and each channel's ct is a keyless sample. On valid chains, only honest openings open. The error is at most

```math
4J(\varepsilon_{\mathrm{spr}}+\varepsilon_{\mathrm{dec}})+O((Q+J)J)(2^{-256}+\gamma)+J^22^{-69}+N_o^22^{-65}.
```

*Proof.* Let Bad be the event that the adversary queries $H$ on fp, the address string, or a seed, vr, ik, ovk, chg or hk of an honest party, whose value it was not given, or on the $K'$ of an honest channel to this address. We change the game in three steps, each of which can test for Bad.

1. Replace the values derived from ik, ovk, chg and hk by fresh uniform ones. Until Bad, nothing changes. The KEM's key and each encapsulation now have uniform randomness.
2. Keep a table of the honest ciphertexts, with their keys ek, and let the payee look up such a pair in place of decapsulating. This differs only if an honest ciphertext fails to decapsulate, at $`J\varepsilon_{\mathrm{dec}}`$, or if it had been submitted before it was made, or equals another, at $O((Q+J)J)\gamma$.
3. Swap $(\mathrm{ct},K')$ for a keyless sample and a uniform key, channel by channel. Other ciphertexts go to the decapsulation oracle, so each swap costs $`\varepsilon_{\mathrm{spr}}`$.

In the last game ek enters the view only through the tests on adversarial openings. Such a test needs the check under fp and a fitting number 0 under a key that hashes fp, so until Bad it is answered without ek. The string and fp therefore keep 256 bits of entropy, as do the keys and each $K'$, and Bad has probability $O(QJ)2^{-256}$. The probability of Bad in the first game exceeds this by at most the cost of the steps, so the steps are paid twice, within the factor 4. Until Bad, the labels, checks, masks, registry rows and keys $K$ are oracle values at distinct points, unless two of the $4J$ values $\lambda$ of 72 bits agree, or two openings on one label agree in the 64 bits of $\mathrm{lo}(D)$. These give the last two terms. A plan's randomness hashes its whole request, so each mask meets one plaintext.

An opening needs a fitting number 0, and so an rcm under a $K$ that the adversary has not queried. Its pair $(\mathrm{cm},\psi)$ is therefore that of an honest output. So the bundle spends that payer's input (L3), and was approved, memo included (L4). ∎

The swap holds even given ek, so the ciphertext remains a keyless sample if the address string is revealed later. But the keys ik and ovk that the adversary holds must be fixed from the start.

The term in $`\varepsilon_{\mathrm{spr}}`$ comes to $4J^2$ times the advantage for a single key. Xagawa's Theorem 4.1 bounds that advantage with a term of up to about $80q^2$ times ML-KEM's failure rate at the worst message, for $q$ decapsulations and queries to ML-KEM's hashes. A query to SHA3-512 counts against two of the theorem's oracles (Lemma X in Appendix D of the standard-parts design). [Barbosa et al.](https://eprint.iacr.org/2025/1562) estimate the failure rate heuristically at $2^{-169}$. The product then [reaches 1](../../code/wallets/file-keeping-wallet/false_hits.py) at $q=2^{70.3}$ for $J=2^{10}$, and at $q=2^{53.3}$ for $J=2^{27}$, which is about a year of the whole chain's first contacts and their addresses at the load of §12. For that design's own wrapper and classical queries, Theorem A′ of that appendix opens the KEM and gets a failure term that is linear in $q$.

**Theorem 10.5 (channel keys are secret).** Let the adversary lack the payee's ik and chg and the payer's ovk and chg, though it may hold the address string. Under any Load, its view is that of a game in which each honest key $K$ is replaced, in all its uses, by an independent uniform value, up to an error of $`4J(\varepsilon_{\mathrm{cca}}+\varepsilon_{\mathrm{dec}})+O((Q+J)J)(2^{-256}+\gamma)`$. An opening's label and position show, and so does a second sending of it.

*Proof.* Follow the three steps above, leaving fp and the string out of Bad, and also any hk that the adversary holds, on which $K$ does not depend. Step 1 makes the masks fresh, including those from chg that hide $K$ in the payee's state posts. In step 2 the table also answers honest ciphertexts that are copied under another label of the address. In step 3 swap only $K'$, at $`\varepsilon_{\mathrm{cca}}`$ for each channel. Then $K$ is an oracle value at a point that holds the uniform $K'$, and is fresh until Bad. A copied ct costs the payee a read, but opens nothing without a fitting number 0. ∎

Theorem 1.5 of [the options for stateful wallets](wallet-options.md) gives exact terms for a variant with another KEM, a masked ct and no byte $\sigma$.

### The whole wallet

To describe everything that the wallet shows, we run its rules with no keys. A *script* holds the requests, the times of approvals and of unforced sessions, the user's instructions, the versions held back, the tree of blocks and the notes. It says which lookups each server answers, refuses or leaves incomplete. For each mined tag or label, it also says whose it is or copies, and which tests it passes. A machine $M$ runs §4 and §§6–8 on the script, with symbols for values. Part (a) below says that observers learn only what $M$ does, and the other parts say what that is. The proof is a sketch, and the lists in (b) and (c) come from inspecting the rules, which can miss a leak.

**Theorem 10.6 (QUIET; sketch).** Assume (N). Take one intact host that never lends, with Drop, forks within $\varphi$, and answers that are true or missing. Fix from the start which keys ik and ovk a coalition holds, and let it hold no nk of the host's accounts.

(a) The coalition's view can be simulated from $M$'s acts toward its members, with values under its own keys identified. Let $`\varepsilon_{\mathrm{led}}`$ be the error in simulating the ledger. Let there be $Q_r$ sessions, and let $`\varepsilon_{\mathrm{pir}}`$ bound the total error of one session's private reads. Let $`\varepsilon_{\mathrm{hit}}`$ be the probability that a session's quota is moved by an accidental hit in an index. The error is at most

```math
\varepsilon_{\mathrm{led}}+Q_r(\varepsilon_{\mathrm{pir}}+\varepsilon_{\mathrm{hit}}),
```

plus the errors of Theorems 10.4, 10.5 and 8.1, of §9 and of (N). Random address indices add $J^22^{-55}$. Each pair of contacts on one address string adds $2^{-10}$.

(b) Besides the tight list, these acts show X1–X3 below to the chain and mempool, X4 to payers, payees and holders, X5 to read servers, and $\Lambda$ to history services. Coalitions can also match times, and recognize anchors that come from stale tables.

(c) Take an uneventful run, on the tight schedule. It has no held version, stopped plan, named plan, other instruction, refusal, lagging server, copied tag or label, planted note, sleep or fork past the anchor, and no short session, before a request or a version, sees a new epoch before a timed session does. No address is issued while a full session runs. Final, unlocked notes cover every request, all inputs are large, and no plan is split or chained for age. Earlier plans to the same address are safe when a request is made, needs fit the quotas, and a repeat that is mined between the tips of two full sessions lies on a channel that the earlier one had already opened, at most $g$ above its top there. Then, of those leaks, there remain only X1, X3, $\xi$, ranges, $\omega$, the sizes of private reads, short sessions, and the times of sessions, credits and registry calls.

*Proof sketch.* (a) Simulate the proofs and ledger values. That $`\varepsilon_{\mathrm{led}}`$ is small is an assumption: zero knowledge is heuristic here, and Theorem 6 of [the hash-signature ledger](../systems/hash-signature-ledger.md) covers neither lifts nor a fee note derived as in §5. Swap the private uploads as in Theorem 8.1(b), answering from the chain; downloads are public. Make the keys random. Apply Theorem 10.4 for links between openings and for which of them open, and Theorem 10.5 for the keys $K$ at every address.

Barring the event of $`\varepsilon_{\mathrm{hit}}`$, induction on the host's steps shows that its state is that of $M$, because both run the same rules and the script holds every input that the rules read. The steps run under one lock, in the order read, see, mark, ask, credit for the reader, and pick, guard, mark, record, send for the sender. Sections 6–7 use earlier values of $z$, asks, marks and verdicts, and §8 uses earlier notes, $u$, tables and requests, so nothing is circular. Each act is then public, a repetition or a fresh value. This is because $\psi$ and $D$ each meet one plaintext, and versions show only nullifiers that were marked at the request and are never asked.

(b) The list comes from going through the rules, act by act, and noting on what each depends. No quota binds, H5's included, so the session in which a credit shows depends only on its own address, apart from leaks 3 and 5 below. Payers lack nk, and payees lack chg.

(c) Parent and Meet pass, and the leaks of Lemmas 10.1 and 10.3 need a held version. A session reads one table, and starts with all needs at or above the lower stored tip. Its first round raises them to the table's end. Whatever was mined below the last tip was asked for and found in the session that ended there, by the hypothesis on repeats. So the round's finds lie at or above the last tip, and so do the needs that they add, which wait for the next session. The base quotas and one round thus serve all needs, and leave no stretch. ∎

The term in $`\varepsilon_{\mathrm{hit}}`$ is large. A lookup of labels may download only the top bits of the index (§7), and so can match by accident. In each session, the wallet of §12 expects 0.1 accidental hits and $1/15$ true first contacts, against a quota of two openings. Taking both counts to be Poisson, we [compute](../../code/wallets/file-keeping-wallet/false_hits.py) that accidents push it over the quota with probability $`\varepsilon_{\mathrm{hit}}=2^{-10.6}`$. At three sessions per day that sums to 0.7 in a year, and the bound is vacuous after 17 months. Downloading four more bits of each label, for 0.23 MB more per day, brings this to 0.016 per year. Accidental hits on tags and nullifiers add less than 0.001 per year.

The term $J^22^{-69}$ makes the bound vacuous from $J=2^{34.5}$, that for random indices from $J=2^{27.5}$, and $N_o^22^{-65}$ from $N_o=2^{32.5}$. But only labels or indices of one account, and openings on one label, can meet at one point of the oracle. So in these three terms $J^2$ may be read as $J$ times the most addresses in one account, and $N_o^2$ as $N_o$ times the most openings on one label.

Here are the leaks that the theorem names.

- **X1.** The recursive design's own leaks (Theorem 8 and Appendix H of [its specification](../systems/recursive-design-specification.md)). The number of actions $n$, which reflects values, finality and locks. The wait of old inputs for their asks.
- **X2.** The leaks of Lemmas 10.1 and 10.3. A named retry's inputs and tag. A first contact made on an instruction. The use of a stopped plan's note, or of one that is not final, when the others fall short. A parent lost to a fork and the reuse of a dead plan's number, which the lemmas do not force. Leaks 1 and 2 below.
- **X3.** A post's length, and a scheduled post that is skipped for want of a note, an approval or room.
- **X4.** A new label taken on an instruction. The times of credits and of the ends of waits. These fall on sessions and echoes, so payers can link addresses by them, and a flood that makes a session overrun shows as a late credit. Leaks 3 to 5 below.
- **X5.** The times and ranges of sessions, and registry calls. Short sessions, which reveal requests, slow approvals and new proofs, and which a lagging server can infer from being refused. Quotas and rounds, which a payer can move with one bundle that carries openings on three of its address's four labels, as can anyone who copies a tag, at a much higher price. A Tell, an Audit or an unscheduled private read.

So, on the terms of (a), keys, amounts and texts are hidden. But six leaks, besides those of §8, lie beyond both lists of §2.

1. A sender waits once it is eight numbers past a single held version.
2. A payment is split or chained because of the age of its inputs.
3. A payer plants a note that Sync leaves to Audit, such as a second payment on a seen tag. Its credit then dates the owner's instruction to reread.
4. A payee who sees $\xi=2$ learns that the bundle has another text.
5. A send whose short session sees a new epoch before any timed session does delays credits, which a payer can see unaided.
6. A pure lender's added input shows in $n$.

The last is outside the theorem. So are hosts, which hold vr and see the accounts' births, and provers, which see notes' keys and chains of change. Nor does the sketch consider the list that Meet shows the user.

### After a loss of files

Here we only outline what changes. Contents and keys stay hidden, because masks depend on $\psi$ and $D$. A restore dates its notes, which lets payers and a server together link addresses; a tight restore prevents that, for about 1.4 MB per epoch. Payees see a new label, a sweep counts planted notes, contacts on one address string merge, and the tags of pending payments return. An address can be issued twice if over 64 were issued since the last post, or, with probability up to 1/128 per pair, after two wipes on one post. Copies repeat tags until their next session, and addresses until those are paid.

A seventh leak lies beyond the lists. Below $W$ a full session precedes each send, so the times of credits date the sends. This lasts 100 blocks, or for as long as $W$ is infinite, and starts again at each reset.

### Lost features

FLOW and ORDER record what the wallet gives up. It cannot make a bundle with no input or with two accounts, and folding drops the recursive design's fixed shape of bundle. It cannot pay a shielded note to a scanning wallet or receive one from it, and on a chain with both wallets the memo shows which made a bundle. Each send costs a read, and a version loses 511 blocks of its life. A channel needs a new ciphertext after $2^{16}$ numbers or a wipe, with four to an address. Past $2^{18}$ addresses, Sync tries every label. Posts, voidings, new proofs past epoch $e+2$, and forks under change that is not final all cost an approval.

## 11. Assumption (N)

Why should a stranger be unable to move Alice's payment to another chain? There seem to be two ways to try. The stranger can reuse her proof, but a lift only moves an anchor forward along its own chain. Or they can prove her action statements afresh, but that takes $\tau$ or $s$, which stay on her host unless she lends the plan.

We do not know how to make this a proof under the recursive design's own assumption on extraction, (E) of [its end-to-end argument](../systems/recursive-design-end-to-end.md). The extractor there finds an assignment to each circuit under a stamp. But it reads all replies and the randomness of all provers, Alice included, so it is no contradiction when it outputs $\tau$. We show that (N) follows from a further assumption, and then how a small change to the circuits would earn part of it. The bounds in those two results contain an extractor's error, for which we have no number, so we call them *claims*.

**The game.** The adversary $\mathcal{A}$ mines, merges, and drives hosts and devices. It holds vr, avk, the requests and replies, its counterparties' notes, and every release by any copy of a host. A release is a masked proof on fresh randomness, at an anchor that has just passed the tests of §6. The adversary picks a plan $p$ as it is made, and never sees its $\zeta,\tau,s$. It outputs a valid $C$ that mines $p$ under an anchor $`\alpha^{*}`$, and wins if no release of $p$ has both the mined epoch and an anchor on $C$ at or below $`\alpha^{*}`$. Only ONCE-2 and (b′) use the condition on the epoch.

The further assumption, **(SE)**, is that an extractor which reads only $\mathcal{A}$'s randomness and view finds each stamp's *derivation*, the tree of steps under it, down to the releases. It widens assumption (X) of [the page on what a recursive step hides](../zero-knowledge/proof-cycle-node-hiding.md), and like other knowledge assumptions it is not falsifiable. Let $`\varepsilon_{\mathrm{SE}}`$ be its error. Let br bound breaks of the hash, pre bound preimages, and prf and prg bound attacks on pseudorandomness. Let wi bound attacks on hiding (Corollary 10 and Theorem 11(d) of that page).

**Lemma 11.1 (fresh or lifted).** Take a derivation in the recursive design, stopped at releases. Each action statement in it has a fresh assignment, or lies under a release whose anchor lifts to $`\alpha^{*}`$.

*Proof.* Derived lists are true (Lemma 9 of [the recursive ledger](../systems/recursive-pruned-ledger.md)), and we count released lists as true. A step opens its children at its own anchor or through a lift, and only objects for authorization are free of an anchor. A lifted anchor lies lower on $C$ (Lemma 8 there). ∎

**Claim 11.2 ((SE) gives (N)).** Let the simulation trapdoor's constant be uniform. Then $\mathcal{A}$ wins with probability at most $`\varepsilon_{\mathrm{SE}}+\mathrm{br}+\mathrm{prf}+\mathrm{prg}+\mathrm{wi}+\mathrm{pre}`$, plus that of a forgery.

*Proof.* Extract in the real game. Barring a forgery, all the $D_j$ are the host's (Lemma 9.1), and a fresh assignment opens them as the host did. The last group is the first to show the ground, or has an output, so a fresh assignment for it holds a preimage of $\rho$ or $\psi$. That event can be tested. Outside it, Lemma 11.1 gives a release. This lists $D$, so it is a release of $p$, and it also lists $e$ and the fee. To bound the event, plant the trapdoor, simulate the releases of $p$ (Theorem 12 of [the page on hiding](../zero-knowledge/proof-cycle-node-hiding.md)), and then draw $\rho$ and $\psi$ at random. ∎

The game has one target, while (N) speaks of every plan. For $P$ plans, plant the trapdoor and then guess the plan that wins. This multiplies prf, wi and pre by $P$, about $2^{28}$ for a year of the whole chain at the load of §12, and the other terms are paid once. All terms after the first are for programs that also run the extractor, and wi includes the probability that making the simulator's bases fails (Theorem 12(c) of the page on hiding).

The design derives the trapdoor's constant by hashing, so treating it as uniform is a further heuristic. And some argument about the particular steps is needed, because their soundness alone is not enough.

**Proposition 11.3 (sound steps do not suffice).** That every derived list is true does not imply (N).

*Proof sketch.* Add two steps that preserve truth. One moves an action statement to another anchor, given a new witness that lacks $\tau$ and $s$. The other lets an authorization drop its anchor. Given (E) for this system, supply integrity, spend authority and hiding all stand, and (N) fails. ∎

Whether (E) gives (N) for the design's actual circuits is open.

### A signature that nobody asks for

The obvious way to hold a payment to its anchor is to sign the anchor, at the price of an approval for every new proof. But as long as its replies stay unseen, it is enough that the device *could* have signed it. Proofs hide their witnesses, so the adversary cannot tell that it did not.

So let the circuit accept a hash-based signature on the message, or a *bound* one on its hash, in a new domain, with the output anchor $\alpha\ne 0$ of the step that checks it. Later steps may only keep or lift that anchor. Devices give either kind on approval, and wallets never ask for the bound kind. This adds one hash call and one kind of device request. Write (E′) for extraction on the changed circuits and firmware.

**Claim 11.4 (bound signatures).** Let $t$ signers be honest. Let $\mathcal{A}$ see even $\zeta,\tau,s$, but let the signers that it controls, or whose replies of either kind it sees, number fewer than $t$. Then $C$ holds a released anchor at or below $`\alpha^{*}`$, except with probability $`\mathrm{wi}+\varepsilon_{\mathrm{E}'}+\mathrm{br}`$, plus that of a forgery.

*Proof.* Redo each release with bound signatures. The circuit, list and anchor stay the same, so this costs wi. Ask for plain signatures only as $\mathcal{A}$ sees them. The extracted authorization of $p$ holds a signature by a signer whose replies are unseen. It is either forged or bound to a released $\alpha$, which lifts to $`\alpha^{*}`$. ∎

This is less than (N), since the epoch is not bound, and no host can test that replies stay unseen. A second idea, which we offer as a conjecture, is to plant a signing key in a blinding value. It should give (N) for one chosen plan, unless bare proofs of action statements leave the host.

Both changes serve the proof only. The design's own theorems are stated for the unchanged circuits and firmware, so a ledger that makes either change needs them proved again. We know of no attack that the changes block, and [a symbolic search](../../code/wallets/stateful-light-wallet/anchor-binding/moves.py) on the unchanged steps, with ideal proofs, finds no win in the game above.

### What rests on (N)

Section 9 uses (N) to keep a fork past the anchor, or a false tip, from paying a debt twice, forcing a Scan or stranding a repeat. So the reader's guarantees (Theorem 9.4) and the bounds on waits (Theorem 9.6 and Proposition 9.8) rest on it. The sketch of Theorem 10.6 uses it too. Spend authority, supply integrity, TRUE, and the recovery of change and of notes of number 0 never use it. We bound a mined fee only by its cap. That it equals the fee of a release is part of the stronger assumption (N⁺), made for shared accounts in §2 of [the options for stateful wallets](wallet-options.md).

A wallet can trade (N) for (V), on checked headers, by making every plan pass the rule Loan. [In our toy](../../code/wallets/stateful-light-wallet/simulator/daily_runs.py), which retries a refused request every 32 blocks, about 4 debts in 100 normally wait, for 35 blocks on average. With that trade, about 7 wait, for about 103 blocks. On the evidence of descent alone, 29–38 wait, for 115–124 blocks.

## 12. Prices

That our payments are shorter than Tachyon's (§1) is due to the ledger. The saving carries over to any wallet of the same shape.

**Proposition 12.1 (transfer).** Take a ledger with notes, nullifiers by epoch, an opaque memo and bodies of $b_0+b_1n$ bytes, and a wallet that uses it only through notes, memos and reads. Port the wallet to the recursive design, by hashing our rcm from its $\psi$ and rcm, and including the pairs in rows. (a) With equal shapes and memos, a body becomes $(b_0-60)+(b_1-64)n-32c$ bytes shorter, less padding. (b) The wallet asks for the same tags, addresses and nullifiers.

*Proof.* (a) Our body has $60+64n+32c$ bytes. (b) The memo is opaque, and no rule that picks these values changes. ∎

We price state against the scanning wallet, and [the page on keeping state](file-keeping-wallet.md#reads) adds stateless wallets with channels, which come close. We [compute](../../code/wallets/file-keeping-wallet/chain_bytes.py) these sizes for two inputs, one payee, change and a short text. The mean is for one first contact in five and one send per day. For a weekly sender, posts raise it to 950–1,310 bytes, or 850–1,210 with change folded.

| Bytes per payment | Scanning wallet | This wallet | With change folded |
|-|-|-|-|
| Without a memo | 352 | 348 | 284 |
| Repeat | 2,272 | 444 | 348 |
| First contact | 2,272 | 2,076 | 1,980 |
| Mean, with posts | 2,272 | 847 | 751 |

For reads we take ten payments per second, although the design's relay cap is 6.7, each with four actions. The wallet has one account, 30 channels and twelve notes, runs three sessions and receives one payment per day, and reads no headers. [Our model](../../code/wallets/file-keeping-wallet/light_wallet_reads.py) prices its lookups as the private reads of §8. [A test](../../code/wallets/file-keeping-wallet/wire_test.py) runs our prototype of those reads on tables of the shapes that a day with a send uses, and its messages agree with the model to within 40 bytes per lookup. A send adds one short session. For a sleep and a restore the model counts [the fewest rounds](../../code/wallets/file-keeping-wallet/README.md) that §§6–7 allow. After a sleep each epoch's table is read twice, for 12 MB, and a restore runs two rounds on it at each of two servers, for 18 MB. A find can call for more rounds, at 2.5 MB each, so those totals are rough.

| Reads | Scanning wallet | This wallet |
|-|-|-|
| A day | 1,963 MB | 8.7 MB, or 10.2 with a send |
| A year asleep | 0.7 TB | Roughly 1 GB |
| Restore from a post 16 days old | 0.7 TB per year of chain | Roughly 0.1 GB |
| The same, tight | The same | About 0.1 GB more per year of chain |
| Restore from a post 40 days old | The same | Roughly 0.2 GB |
| Restore with no post | The same | Roughly 2 GB per year of chain |
| Scan | The same | 15 GB per year of chain |

Our daily figures include the history of old notes, and the others leave it out. It takes 104 MB per year on the tight schedule, of which the asks are only 2.5 MB. Audits are not counted. In two rounds of the smallest size, one takes about 1 GB per year of chain, and more as the channels' numbers grow. So even at the smallest size, an Audit from genesis at each turn of an epoch would add about 0.3 GB per day for each year of chain. The Scan believes the server's list, and checking it against the headers takes roughly 100 GB per year of chain. Blocks full of junk raise the daily reads to about 16 MB. Servers must rebuild their tables at each tip, and nothing here pays them for it.

## 13. Lean and simulations

[The Lean model](../../lean/wallets/stateful-light-wallet/README.md) treats the safety arguments symbolically, with hashes as free terms and a correct KEM. Its hypotheses are L1–L5, (Dev), (V), (N), the user's duties, and the sender's rules apart from Meet's list. Chains with one or two payments meet them at the parameters of §3 and §5 (`CL_led`, `deep_led` and `short_led` for the ledger facts, and the theorems named `real_*` for the rest). It proves Lemma 9.1, Lemma 9.2 from the first steps of its cases (b) and (b′) as hypotheses, Theorem 9.3(a) from the ledger facts and (Dev) alone, with the late opening mined on the chain and its channel given (`find_chg`, `find_own`, `find_first`, `find_late`), Theorem 9.3(b) (`find_pay`), and parts of Theorems 9.4, 9.5 and 9.7. It also has the deterministic cores of Lemma 11.1, Proposition 11.3, Claim 11.4 and the planted key, on a model of the design's steps that we wrote by hand.

Those first steps say that a mined plan has a recorded anchor on the chain and is mined no earlier than its first epoch. The hypotheses leave `once_all` (ONCE-1) little to show beyond that the list misses no plan. `once_listed` covers the option that hides closed records. `once_doubted` is the last claim of ONCE-2: it passes doubt on by naming, and assumes what was read and listed, and the bound on the epoch of a lost version. For one address, whose labels are asked from the start, and its one payer, `sync_finds` has steps 2 to 4 of FIND-0, with rewinds of any depth, and `session_ends` and `session_finds` show that a session stops and leaves nothing below its target. The model takes the height that Compare finds as given. It leaves out privacy, probabilities, waits, the stored tips, Restore, split payments, second hosts, §4 and §8.

We also ran [a toy wallet](../../code/wallets/stateful-light-wallet/README.md) that joins §§6–8. Its rules are close to ours, and its README lists where they differ. It has short epochs, one account, lookups in the clear and ideal proofs, so (N) holds in it by construction. It reads what two servers agree on off the true chain, restores without quotas, and has no far plans, split payments or sessions that break off. In [random runs](../../code/wallets/stateful-light-wallet/simulator/joint_runs.py) with drops and forks, Rec found all 57,212 notes. [The table](../../code/wallets/stateful-light-wallet/simulator/joint_table.py) shows how the wallet itself did. After its first row, it counts only the debts that were open at a loss or copy.

| Hosts | Notes missed | Debts paid twice | Nullifiers both asked and shown, with no instruction |
|-|-|-|-|
| Intact | 2, in runs with deep forks | 0 of 10,866 | 0 |
| Wiped | 0 | 0 of 580 | 7, none of them mined |
| Wiped, with false posts | 206 | 10 of 229 | 69 |
| Rolled back or copied | 0 | 3 of 603 | 820 |
| All of these, with lies | 127 | 17 of 722 | 525 |

Random runs are a weak test for paying twice. They left 98 of the intact hosts' debts unpaid, all in runs with forks deeper than $\varphi$, and in 74 of these the user had seen a payment as final and stopped retrying. At [one send per day](../../code/wallets/stateful-light-wallet/simulator/daily_load.out) on an intact host, sessions almost always fit their quotas. At five sends per day, a third of sessions exceeded one.

Deleting a rule often produces the fault that it is there to prevent. In [scripted scenes](../../code/wallets/stateful-light-wallet/simulator/scenes.py), for example, a payer's short fork leaves a false credit without the digest tree, a canceled request pays twice if doubt is not passed on, and a false tip stalls the cursor if a rewind keeps the nullifiers of later epochs. Some rules that our proofs use made no such difference in this toy. These include the test in the definition of $\nu$, the limits on tracking, the marks for stretches, H6's wait for asks, and the reader's rules on heights, steps and dropping numbers.

[A second toy](../../code/wallets/stateful-light-wallet/simulator/payment_runs.py) has only the sender and reader, and adds lies about the tip, malicious hosts and shared addresses. There Rec found all 81,755 notes. The wallet missed 290, all in runs with deep forks or false posts. [A third](../../code/wallets/stateful-light-wallet/history/real_ideal.py) has only the rules of §8, and runs them against a simulator with no keys, as in Theorem 8.1. The two views matched in 100 runs of each of 15 settings. Of 42 deletions of a rule, 40 showed a fault, among them those of the limits on tracking, the marks for stretches and H6's wait.

## 14. Related work

Notes, nullifiers, memos and viewing keys follow Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), and Zcash's Sapling and Orchard. Tachyon's flow of channels, tags, lookups and posts has relatives in BIP 47 and Aztec. [Goldberg et al.](https://eprint.iacr.org/2026/474) also use channels, so that a recipient finds notes in time proportional to their own activity. The fuzzy message detection of [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089) and the oblivious message retrieval of [Liu and Tromer](https://eprint.iacr.org/2021/1256) find payments without channels. Our invertible labels follow the SIV construction of [Rogaway and Shrimpton](https://eprint.iacr.org/2006/221), and many of our rules are shared with [the other wallets in these notes](../../10-wallets.md).

Asking by prefix is familiar from blocklists and certificate audits, where the prefix does reveal something. [Kogan and Corrigan-Gibbs](https://eprint.iacr.org/2021/345) and [Heimberger, Patton and Westerbaan](https://eprint.iacr.org/2025/556) study private reads for those two tasks.

Assumption (N) limits how a proof can be changed, a subject that [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/012) treat as controlled malleability. [Abdolmaleki, Campanelli, Dao and Khoshakhlagh](https://eprint.iacr.org/2025/2037) study simulation extractability for proof-carrying data, and [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) study extraction in the presence of oracles such as a signer. The unused branch of Claim 11.4 is related to the transformations with which [Kosba et al.](https://eprint.iacr.org/2015/1093) make proofs composable.
