# What the flat ledger's theorems assume

[The flat design](flat-design.md) is a shielded ledger with no recursive proofs: each payment leaves the digests of its proof on chain, and validators derive every challenge from them. [The main page](flat-ledger-theorems.md) proves it safe and private against classical attackers, in the random-oracle model. What must an implementer, a validator and a user get right for those theorems to apply?

Sound primitives are not enough. In this ledger, a spender shows that a nullifier is absent from a sorted list by opening the two neighbors on either side of it. The list runs from 0 to a largest value $M$, and is hashed in leaves of four. If its only nullifier is 21, the first leaf should read $(0,21,M,M)$. An implementer who fills the spare place with a zero, and writes $(0,21,0,M)$, has made 0 and $M$ neighbors. Now 21 lies in a gap too, and its note can be spent again.

This page gathers such conditions into 20 numbered items, which the other pages on the flat design cite. They cover encodings, the rules of the chain and the duties of each party. They come on top of the hypotheses that the main page states with each theorem, above all that the circuits are correct and that the ledger's public coins are soundly accounted for, its rule (Tr).

If you read only one item, read item 17, on what a user can lose while every theorem holds. Section 2 then says how much of the safety proof Lean checks, and from which hypotheses.

## The ledger in brief

We use the main page's notation and results, and recall enough of them here to read the list.

A *device* holds the seed and has two calls. *Addr* shows an address. *Approve* shows a payment's *plan* and signs its transaction identifier $m$. A plan has $n$ inputs, padded with *dummies*, and $n$ outputs, padded with *fillers*. One output is the change, worth $w$ before the fee. Each of the others has an *entry*, a ciphertext that payees try to decrypt when they run *Scan*. The amount $vbal$ leaves for the *transparent pool* of public coins, and a negative $vbal$ is a *deposit* from it.

The *host* is the untrusted computer that drives the device, and its software is a *build*. It chooses a fee, at most the plan's $cap$, and an *anchor*, a past state of the chain no later than the plan's $`l_{\mathrm{max}}`$. The result is a *version* of the payment, for which the host makes a *wallet proof*.

A note has a different nullifier in each *epoch* of $E$ blocks. On chain a nullifier appears as a *name*, the 32-byte hash of a wider value that travels in the clear with the proof. Values that travel so are *ports*. The others are a word for the plan, whose name $a$ is on chain too, and the device's signature, encrypted. When an epoch ends, its names are sorted into an *epoch tree*, and validators soon prune all but the root (Lemma 1). A version proves that its inputs were unspent before some epoch $e$, and shows their names for $e$. Near a boundary it also shows second names, for $e+1$, and then the bit $p$ is 1.

A wallet proof has a *stub* of digests, which stays on chain, and a *body*, which does not. Its *type* fixes its circuit, and a *branch* is the rules and types in force between two upgrades. Validators get the challenges from the stub by *Derive*, which queries a random oracle $G$ and returns them in a *record*. A *block proof* shows, for a list of records, that each has a body that passes the rest of verification, *Check*, and whose ports match its names, *Tie*. These two tests call a fixed hash $h$, and no oracle. The block proof's extractor, the *reader*, recovers the bodies except with probability $\kappa$.

The wallet proof comes from compiling an interactive oracle proof (IOP) that has two properties. The first, *column knowledge* (CK), lets a witness be decoded from the part of the committed table that a successful prover opens. The second, *zero knowledge* (Z1), means that the verifier's view can be sampled without the witness.

In the safety game the adversary plays every host and miner, and may have seeds revealed. Approve logs each request that it accepts, and $T$ bounds the work of all parties. Theorem A bounds the probability of six events.

- **Sup:** unspent notes are worth more than the shielded pool holds.
- **Dbl:** a note is spent twice, or an identifier or a commitment repeats.
- **Dev:** a mined version departs from the plan approved under its $m$.
- **Lost:** Scan misses an approved output.
- **Thf:** a note is spent without approval, though its seed was never revealed.
- **Frz:** a note is frozen, so that an honest attempt to spend it fails.

Its *first bound*, $\varepsilon_0$, covers the first three. Its second covers all six, and adds terms for a forged signature (*Forge*), a failed decryption (*Miss*) and an honest prover's bad luck (*Stop*). Theorem B is privacy, and Theorem C is the extraction theorem behind both.

## 1. The assumptions

The main page's theorems are stated under items 1 to 18. These agree with the ideal world for privacy, in Part II of [the privacy proof's last step](../zero-knowledge/privacy-theorem-last-step.md). Where another page restates an item, the wording here governs. The appendix says what could go wrong without each.

### Bytes

The safety proof argues again and again that equal hashes have equal inputs, and so equal fields. The second step is only as good as the encoding.

**1. Calls.** The padded input of a call to $h$ determines its tag, its number $\iota$ and its fields. Each use of $h$ has its own tag or number, and long inputs carry their length. The ledger's identifier $pid$ is one constant.

**2. Widths.** Keys, signatures, ports, entries and the texts in entries each have one length. A version parses in only one way, with $n$ outputs, $n-1$ entries, and no second names if $p=0$. In that case Tie also tests that the second names' ports are 0.

**3. Numbers.** All numbers but $vbal$ are unsigned. Every note's value is below $2^{51}$, as are $w$, $cap$, the fee, $\iota$ and $|vbal|$, and $`l_{\mathrm{max}}<2^{56}`$. A plan's name $a$ and the keys of an epoch tree are below $2^{256}$. An output's index $j$ is below $2^{8}$, and a note's epoch of birth $\beta$ is below $2^{12}$.

**4. Fill.** The keys of an epoch tree are 0, then the sorted names, then $2^{256}-1$ in all further places. Leaf $j$ hashes keys $3j$ to $3j+3$, under a tag reserved for leaves. No name equals either end value. In the tree of notes, only empty leaves are 0, and a version's change is appended first. All paths have full depth.

**5. Plans.** A plan's digest $D$ first hashes the change's owner word $ow_0$ with $w$, $cap$ and $`l_{\mathrm{max}}`$, in 8 bytes each. It then hashes $id$ (item 10), and then each input's commitment $c_i$ with its index.

**6. Oracles and the compiler.** The wallet proof is compiled from an interactive oracle proof (IOP), in which the verifier opens a few columns of a committed table. These clauses let us apply [the general ledger theorem](ledger-theorem-no-oracle.md), and the numbers in parentheses refer to that page.

- Oracle inputs are encoded injectively, under distinct roles. The digests of types and statements have 256 bits and are never programmed.
- In each round the prover *grinds*: it tries nonces until some bits $g_i$ of the oracle's answer are zero. Derive, and so the validator, refuses a stub unless every $g_i=0$. Check tests the digests and the Merkle paths, and runs the IOP's verifier (Definition 2).
- Challenges are jointly uniform, and a type's last challenge names at least one column (Definition 1). Columns, Merkle nodes and the inputs of digests are encoded injectively. A type fixes the shape of its tree and its circuit's public rows.
- A *work factor* $W$ says that a collision finder succeeds with probability at most its expected time divided by $W$. We assume work factors only for the finders that our proofs build, and we take $T\ge 4$.
- In Theorem C and its uses, a replay draws everything past its fork point anew. $T$ also covers testing the bodies that the reader returns, and selecting the proofs to extract. On every input, the search for a collision takes at most $T$, plus $T$ for each witness with its decoding (Definition 4, Theorem 2).
- A run is *clean* if the reader succeeds, no digests of types or statements clash, and queries came in order. Order is asked of the stubs that Derive accepts and that no programmed query touches. On an accepted clean run, each selected proof is a record from Derive with a body that passes Check (Lemma 3, Definitions 4 and 5).
- The IOP's zero-knowledge simulator, (Z1), runs in the prover's time on every input. Ours draws uniformly whatever the verifier's checks leave free.

### Rules of the chain

**7. One timing.** An anchor can be cited for a *life* of $\Lambda$ blocks, and its $e$ is the epoch of the block a *lag* $\gamma$ earlier. A rule called *room* caps what a block may hold. $E$, $\gamma$, $\Lambda$, room and the trees' depths are constant from block 0, with $\gamma+\Lambda\le E$, and each epoch's notes and names fit their trees. An epoch's last block fixes its epoch tree. Nothing can be spent after epoch 1,022, or without a type whose *capacity* $K$, the number of past epochs that it can cover, is at least $e$.

**8. Fixed first.** The types form a finite family, over which the bounds take their maxima and sums. This family, the branches' names and heights, and the lists of them in devices and builds are fixed before the run and before the oracles are drawn.

**9. Mined.** The events read the one chain that the adversary outputs, accepted from block 0 on an empty state. Frz also reads its next block. All parts of Dev read one mined version and one logged approval with its $m$. Only versions add leaves or names, and each version is in a list whose block proof verifies, under the type that the validator computes. Validators build statements from their own state, and refuse headers with other roots.

**10. The transparent pool.** We treat the public coins of the same chain, which starts empty, as an interface. It obeys the main page's rule (Tr): it takes each input once, and pays out $vbal$ more than it takes in, never less than 0. Each input's owner authorizes $m$ after running the tests of Approve, and logs it, with one such party to a version; the main page's bounds hold without this last clause. It also has these properties.

- Each transparent input has a name, which never recurs on the chain. The word $id$ is the first transparent input's name, which is never zero, or 0 if there is no such input. A version with $`vbal<0`$ must have a transparent input. This is what keeps a deposit that spends no note from being mined twice.
- Its tests read no nullifier, stub or proof. It reads earlier blocks only through its own state, which Lemma 1 does not prune.
- Its signatures lie outside $m$ and the statement, and they alone guard deposits. No screen shows the message that they sign, so an outside signer must check it.
- Fees and coinbase issuance are paid there, outside our accounting. *Supply* means shielded value, the quantity $pool$ of the main page.

Its signature scheme is a parameter that none of our bounds evaluates, and deposits are post-quantum only if it is. Transparent pools are specified for [the logged design](logged-ledger-theorems-pruning.md) (S6) and for [the prime design](prime-transparent-spec.md).

**11. Undo and pruning.** Lemma 1 compares a pruned validator with one that keeps everything. Both refuse to undo blocks below their greatest height less $\delta$. The pruned one keeps:

- that height, the recent names with their dates, the recent anchors, and the roots of all epoch trees;
- $\delta+1$ frontiers of the tree of notes, and $\delta+1$ header hashes;
- the transparent pool's state, with its undo data;
- old tables, whether of types, of $K$ or of block proofs;
- whatever the consensus rules on mining work or time read of older headers.

Rules on work or time may read only headers and a clock that both validators share, and Lemma 1's limits on how far back a verdict reads do not apply to them. A rule that read old block bodies could make the two validators disagree. The proof of supply integrity does not use this clause.

**12. Making blocks.** Every block that room admits splits into lists for which the block proof has a shape, and that proof is complete unless its prover runs out of grinding nonces. One $\kappa$ covers all lists: it is the probability that the reader fails on some accepted list, in any branch.

In every branch, honest block proving runs out of nonces with probability at most $Q'\exp(-256)$, for $Q'$ queries to the block proof's oracle. Ours meets this by allowing 256 times as many nonces as a round needs on average (Theorem S2.2 of [the main page's supplement](flat-ledger-theorems-details.md)). A branch with too short a nonce could stop honest block proving, and so freeze notes.

Every block is granted its mining work. In Frz, the next block's header is also granted every consensus rule on time, because the game lets the attacker mine every earlier block and choose its timestamp. The validator of the main page has no such rule.

### Keys, devices and users

**13. Seeds.** Seeds are 32 uniform bytes, independent of each other, the oracles and the adversary. They are read only through the oracle $G$, and honest keys come from them. Accounts on one seed are revealed together.

Each seed's account numbers are fixed before the run and the oracles. The number $U$ in Theorem A counts all these accounts, and no call or logged approval names another. So if a device accepts any account number, $U$ counts them all.

**14. Signatures.** The scheme is unforgeable under chosen messages (EU-CMA) for one honestly made key and $2^{64}$ messages. It is perfectly correct, deterministic and stateless, and it signs an injective encoding of $(pid,m)$. Account keys sign only in Approve. For a payment with no real input, the host signs under a throwaway key. Every build sets that key's *upgrade word* $uw$, a field reserved for a later change of signature scheme, to 0, as it does for an account.

**15. Delivery.** An entry is encrypted with a KEM and a symmetric cipher. Honest keys pass the KEM's public test of keys, and on them it fails with mean probability $\mathsf{cor}$. The cipher is deterministic, correct and *tidy*: under each key it accepts only one ciphertext for each plaintext. It adds $t_D$ bits, which gives privacy the term $T2^{-t_D}$. Key generation and decryption are fixed maps, defined on all strings and the same in all builds. Devices recompute the encryption's randomness from $G$, which is why a mean rate is enough.

Scan tries each entry under all $J$ address keys of an account, and against that entry's own output only. Lost covers change, and outputs to whole addresses from Addr, under a logged $m$.

For the prototype's ML-KEM-768, FIPS 203 gives $\mathsf{cor}=2^{-164.8}$, a heuristic estimate ([Barbosa et al.](https://eprint.iacr.org/2025/1562)). Two further assumptions serve only privacy and the proving device of the supplement's S5. One is that $h$ is a PRF under independent uniform prefixes. The other is that entries cannot be told from fillers even with a decryption oracle, which is the term $\mathsf{spr}$.

**16. The device.** An approval names one account. It binds the signed data, the inputs, the change before the fee, $cap$ and $`l_{\mathrm{max}}`$. Within these limits, the anchor, the fee and the dummies' names stay free.

The device sees no chain. So it tests the validator's formats in a way that makes them pass at every anchor and fee. For example, it tests any limit on a version's bytes as if $p=1$, counting all that the validator counts.

Addr refuses an address index $u\ge J$, and shows the whole address and the whole account number. Approve shows the whole account number, each payee's address, value and text, $vbal$, the transparent part, $cap$, and the last height at which the payment can be mined. That height is the lesser of $`l_{\mathrm{max}}+\Lambda-1`$ and any expiry.

In Theorem B, a user's intent is *valid* exactly when Approve's tests pass. On an honest host's request, their verdict reads only the branch and the intent's numbers, texts, payees' address strings and transparent part. It queries no oracle.

**17. The user.** Theft is judged against the device's log, where every request that the device accepted counts as approved. The theorems know nothing of what the user meant, so the user must compare everything that Approve shows with their intent. The addresses and the chain's height that they compare against must come from outside all hosts.

Our design leaves at least the following ways to lose money or be misled, and the safety theorems count none of them as a bad event. The end of Section 4 of the main page lists the other limits of safety.

- *Paying twice.* The screen does not show inputs, so a second approval can pay the same debt from other notes. The user must approve only once per debt. [The variant with channel memos](flat-ledger-memos.md) proves that a payment and its declared retry are not both mined (Theorem 4.4). That needs the hypotheses of its Lemma 3, a user who overrides no precondition of a payment, and a host that is alone on its seed, is never wiped, rolled back or copied, and does not shorten the list of plans that it shows.
- *Fees.* If the user accepts $cap=w$, the host may pay all the change as a fee. If the transparent pool leaves any remainder to miners, which the prototype's does not, the host can do the same through a $vbal$ that the user does not read. It can then also give away transparent inputs, whose amounts the device cannot test.
- *A false view of the chain.* Heights, credits and balances are the host's word. Lost and Restore (item 18) speak of Scan run as specified, on the chain of item 9.
- *A false text.* The screen shows neither $n$ nor the fillers. A host can make a filler into a note of value 0 that Scan credits, with a text of its own, under the approved $m$. So the text of a zero note need not be the payer's.
- *A hidden payment.* In the variant with channel memos, a payer sends a KEM ciphertext only to open a channel, and no screen shows the channel or a payment's number in it. A host can send any payment without the ciphertext, which hides it until the payer opens that channel. That would be a case of Lost, so the variant's theorem narrows the event to the payer's change and to payments whose channel is open on chain.
- *A false address or account.* A payee must hand on an address only after matching all of it with Addr's screen, or the host's own address may be paid. They must also compare the account number shown with one kept off the host, or the host alone may know the number that Restore needs.
- *Another network's address.* Neither addresses nor screens name $pid$. An address of the same shape from another network passes Approve, and its owner's keys do not open the note here. So devices serve this $pid$ alone, and users must pay no address made under another.
- *A chain split.* No screen names the branch. If a split leaves two live chains under one $pid$, the host picks which one pays.

**18. Freezing and restoring.** In Frz, an unrevealed account has approved the request, and the prover holds all blocks. It searches for dummies' names that avoid the two sets that the validator tests, and is allowed more tries than there are names to avoid.

*Restore* is the main page's claim that a wallet can sweep up to $n$ unspent notes that Scan credits to one account, of total value $`v<2^{51}`$, from the seed and the chain. It also needs the account number, distinct notes, $`0<\mathrm{fee}\le cap\le v`$, and deadlines that have not passed. The device and the build must list the branch and type, and the version must pass the tests of formats (item 16), room and the transparent pool.

### Variants

**19. Shorter proofs.** [The format of parameter sets A, U and C](flat-parameter-set.md), used for [the shorter proofs](../short-proofs/shorter-proofs-priced.md) and [those on plain hash calls](../short-proofs/plain-hash-calls.md), adds these clauses.

- Commitments have 60 or 61 bytes, and names have 255 free bits. The signature scheme, the commitments' width and the format of calls are fixed from genesis.
- A path in an epoch tree stops at a public node below the root, a *top*. Tops are fixed when the epoch ends, with unused ones barred, or padded as in item 4. Validators compute them then, keep them as they would roots, and verify against no others.
- Validators refuse the header of block $t$ unless it names exactly the tops that anchor $t+1$ reads. Anchor 0 has no header and reads none. Hosts refuse tops that do not match their anchor's header.
- Blocks hold each version's header in a packed form. That form is canonical, is expanded before it is hashed, and needs $\Lambda\le 2^{15}$.
- A prover that meets one of the rare challenges that it must refuse draws again.

**20. Other pages.** Those three pages inherit items 1 to 18, apart from the changes that they state. So do [the supplement](flat-ledger-theorems-details.md), [the variant with channel memos](flat-ledger-memos.md), and the pages on quantum attackers: [the overview](../quantum-proofs/flat-ledger-quantum-variants.md), [the safety reductions](../quantum-proofs/quantum-ledger-reductions.md) with their supplements, and [the privacy reductions](../quantum-proofs/quantum-ledger-privacy.md).

### Upgrades

Items 7 and 8 still let a ledger replace its proofs, on a schedule fixed in advance.

**Lemma B(a) (timing kept).** Assume the items above. Let branches start at rising heights, fixed first, each under a new name. Let them keep $pid$ and all of Section 3 of the main page, except for the types, $K$ and the block proofs, which must meet the assumptions of Theorem A. Let old versions become invalid when a branch starts, and let validators keep the old tables. Then Lemma 1 and Theorem A hold, over all types.

The proof is in S3 of [the supplement](flat-ledger-theorems-details.md). Its point is that epochs and state do not depend on the branch, and that Theorem C takes all types at once.

**Lemma B(b) (timing moved).** For branches that move later epochs, the lag, the life, the depths or room, within caps on lag and life fixed at genesis, S3 gives five conditions, and proves that Theorem A and Lemma 1's claim on pruned validators still hold under them. Without them, things do go wrong. Moving an epoch's end at the branch's own height allows a double spend, if the old block's rule closes the epoch. Longer epochs can lose and freeze notes, and pruned validators can stall. Lemma 4 of [the format in item 19](flat-parameter-set.md) extends this to a new kind of epoch tree.

Both parts are for upgrades whose dates and rules are fixed first, before the run and before the oracles are drawn (item 8). Neither counts a spend that is refused because $K$ has fallen below the anchor's index (item 7).

## 2. Theorem A as Lean has it

[The Lean development](../../lean/systems/flat-ledger-theorems/) follows the argument from accepted proofs, through extraction, to the ledger's events. It has no notion of running time. $T$ is just a number, and the hardness of collisions enters as hypotheses about particular finders. As on the main page, the adversary points to a note by naming its *opening*, the contents behind its commitment.

**Theorem A (as Lean has it).** Fix any hash, signature test, encryption, decryption and accounts, any timing and schedule within items 7 and 8, and a finite tree of runs that sample at most $Q\le T$ oracle answers, with $T\ge 4$. Under the hypotheses below, a run is accepted and shows Sup, Dbl or Dev with probability at most $\varepsilon_0$ (`ledger_bound_first_form`). For all six events, add the probabilities of Forge (at any named opening and any mined input), of Miss, and of a repeat among the seeds $s$ tried for a dummy's names (`ledger_bound_second_form`).

Lean's Frz stops short of making proofs. It grants item 18, that the inputs are among the named openings, and a signature that verifies, under the account's key digest $kd$ if an input is real. The attempt succeeds if the host's own witness, made of the request, its keys and paths of the validator's trees, meets the relation, Tie holds, and the rules that validators test directly pass.

**Real sizes.** Take the ledger of Section 3 of the main page, with its timing and its sizes of plan, on the pruned validator, which builds its own statements (item 9). Take at most $2^{10}$ types of the sizes in Section 7 there, whose first digests cover 128 Merkle nodes, and SLH-DSA-128f's verifier on any hashes. Let $\kappa=T/2^{116}+2(T+1)^2/2^{256}$, and take the work factors in the table. Under the same hypotheses, the first bound is at most 0.43 up to $T=2^{112}$, 1/2 up to $T=2^{112.1}$, and $2^{-20}$ up to $T=2^{93.5}$ (`ledger_bound_real`). The hypotheses admit $T$ up to $2^{113}$, but the bound that Lean states, which counts $Q=T$, passes 1 between $T=2^{112.6}$ and $T=2^{112.7}$ (`bound_range`).

| Collisions among | Bits of $h$ compared | Work factor | Time charged to the finder |
| --- | --- | --- | --- |
| Digests, with one finder for each type and round | 416 | $2^{207.5}$ | $T$ times its mean number of runs |
| Wide hashes, including those in witnesses | 456 | $2^{227.5}$ | The same, plus $T$, plus $T$ per proof |
| Names and transaction identifiers | 254 | $2^{126.5}$ | $T$ |

### The hypotheses

- *The ledger.* Accepted chains obey the rules that validators test directly, and item 10's rules that no transparent input recurs and that a deposit has one. Logged requests pass Approve's tests. Formats and named openings are in range.
- *The proofs.* No query is sampled twice, and the links that chain a proof's queries have 256 bits. The general ledger theorem is used in its simplest case, with ordinary collisions in place of multicollisions, and no labels on proofs. Each mined version has a record on the validator's statement, whose queries were all sampled, with $g_i=0$, and none programmed. The reader returns bodies that pass Check and Tie. This may fail with probability $\kappa$, plus $2T^2/2^{256}$ for a clash among the digests of statements. Lean's queries hold whole statements, and the step from queries on digests is on paper.
- *The circuits.* The IOP has (CK), and its constraints imply the relation with the ranges of item 3. The proofs' Merkle trees use $h$, and items 1, 4 and 6 hold, apart from what they say of time.
- *The finders.* Each succeeds with probability at most the time charged to it, as in the table, divided by its work factor. For the last two finders this covers rejected runs too.

At real sizes Lean proves some of this itself. It proves (CK) (`payment_proof_ck`), and builds an encoding that meets item 1 for the ledger's 24 kinds of call, with their numbers in range (`MainResults.enc_inj`). The key stream that encrypts the device's signature is not one of these calls: Lean fixes it apart from $h$. Lean still assumes that the compiler's inputs to $h$ are injectively encoded, and that a type's tables imply the relation's equations on words.

The finders search finite lists, built from the chain, the accounts' keys, the log, the named openings, the dummies' seeds in Frz, the reader's bodies and the decoded witnesses. The finder for wide hashes gives up unless it has decoded a witness for every proof. The lists repeat the padding of trees, and the time charged is for their distinct calls. Lean counts none of these calls, and a named opening puts $2^{10}$ names on the list whether or not anyone computes them. So $T$ is the total work of all parties, with $2^{12}$ calls for each named opening, as on the main page. No definition chooses among the preimages of a digest. But the reader, the decoder, the parsers and the maps that take the chain and Frz's request from a run are arbitrary functions to Lean. The finders' bounds express hardness only if these are computed within the time charged.

### Can the hypotheses be met?

At real sizes they are met by a run that pays (`kit_paying`). Its chain holds a deposit and, one epoch later, the spend of that deposit's change. Each has a compiled wallet proof of the sizes in Section 7 of the main page, which the honest prover makes with the real grinding. The run is accepted with probability at least 0.99, and it meets all the hypotheses for every $T$ from $2^{35}$ to $2^{113}$.

The rest of the example is a toy. Under its hash the ledger's calls do not collide, but all Merkle nodes of a proof do, and a digest reads only its nonce. Each type's constraints are one equation, which can be met for one statement only, and the ledger's witness for it is fixed in advance. The signature test accepts every string and no entry decrypts, so the terms for Forge and Miss are 1. The example shows that the hypotheses of the first bound are consistent with payment.

Two facts behind it hold for any hash and any tables. The pruned validator accepts every chain that the unpruned rules accept (`trail_valid`). And given a table that meets its type's constraints, and bytes that parse as its messages and columns, an honest wallet's compiled proof passes Check, whatever the oracle answers (`honest_check`).

The bound is not vacuous for cheaters either. With a toy hash and a toy proof system, the hypotheses hold for a prover who inflates the supply with probability 1/2 (`toyR`), which is close to the bound there. At real sizes they hold at $T=2^{112}$ for a run that is accepted with Dev with probability 1/16, which is the term $T/2^{116}$ of the reader's error (`reader_cheat`). Dropping the validator's test of names lets a spend be mined twice (`replay_dbl`), and dropping the test $`l\le l_{\mathrm{max}}`$ lets Dev happen (`late_dev`), both with no collision.

### Outside Lean

Lean leaves the probabilities of Forge and Miss as terms. Their reduction to the signature scheme and the KEM is on paper, along with Stop, the block proof and the value of $\kappa$, seeds, Restore as one claim, and Theorem B. So are quantum attackers, against whom safety is bounded for changed ledgers (item 20), and the figures for [other ways of building the oracles](hash-modes.md) and for the sets of item 19.

Lean's Forge is wider than the main page's, which reads only an input that shows a name of the opening. To bound it, the forger verifies one signature for each pair of a named opening and a mined input, on top of the time $T$. Only accepted runs that name Thf or Frz need Forge, and on all others every seed may count as revealed. These two events name at most 16 openings, and an accepted chain has under $2^{39}$ inputs ($2^{14}$ per block, for 1,023 epochs of $2^{15}$ blocks). That makes under $2^{43}$ verifications.

Lean's ledger has no headers, transparent state or screens, so its Lemma 1 (`prune_agree`) is about shielded state only. Its room caps only inputs, and no limit on bytes reads $p$. It tests the zero ports of item 2 in the relation and not in Tie, and lays out long inputs to $h$ in its own way. It allows any schedule of capacities and any test of signed data by height, so its first bound includes the schedules of Lemma B(a), and one example runs such a change of branch (`two_branches`).

### The prototype

Section 7 of the main page describes [our prototype](../../code/systems/flat-ledger-theorems/) and where it departs from these items.

## Appendix. What each item excludes

The second column is informal: it says what we would have to fear without the item. Steps (i) to (iii) are those of the proof of Theorem A. The last column gives the definitions and lemmas that model an item, or part of it.

| Item | Without it | Used by | In Lean |
| --- | --- | --- | --- |
| 1, 2, 5 | Theft, under a contrived signature scheme | (i), (ii), Thf | `enc_inj`, `enc_blocks`, `Mined.Ok`, `Fm`, `Plan.D` |
| 3 | Negative outputs, and so inflation | Sup | `Rel`, `Wit.Rng`, `Opening.Rng` |
| 4, 19 | A double spend; notes frozen at the newest anchor | (i), Frz | For item 4: `key`, `fcall`, `Par`, `Rel` |
| 6, 8 | Undefined sums; programmed digests; decoders, tests and simulators with no bound on time | Theorems C and B | `Play`, `IOP`, `Comp`, `Unif`, `Premises`, `Ordered`, `Game`, `Build` |
| 7 | Notes spent twice, lost or frozen | Lemma 1, (iii), Lost, Frz | `Par`, `St.apply` |
| 9 | A payment proved again, and never mined, counts as a win | The first five events | `Build.Line` |
| 10 | Transparent inputs created again; a deposit mined twice; tests that read old roots | (iii), Lemma 1 | `Tr`, `idOf` |
| 11 | Validators disagree on deep forks or false parents | Lemma 1 | `St`, `fullStep` |
| 12 | Frozen notes; a reader's error paid once per list | Frz, Theorem C | For $\kappa$: `Premises` |
| 13 | Theft through related seeds; account numbers searched after a seed is revealed | Forge, Miss | |
| 14, 15 | Theft by forgery; notes that Scan misses; fillers that decrypt; a deposit's $uw$ shows its build | Forge, Miss, Theorem B | For item 15: `trials`, `Pays` |
| 16, 17 | The losses of item 17, with no event; an address that Scan never tries; format tests that query an oracle; a limit on bytes that refuses an approved version | Lost, Frz, and the making of plans in Theorem B | For item 16: `Req.Ok`, `View.Rng` |
| 18 | Another account's request counts as frozen; sweeps are refused | Frz, Restore | `Job.Premise`, `avoid`, `Ready`, `sweep_ok`, `Beside` |
