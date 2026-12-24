# One signer's proof per payment, under recursive merging

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, a payment can be proved before its owner approves it, because the signature sits beside the proof and neither reads the other. Our [recursive design](../systems/recursive-design-specification.md) checks sums and signatures inside hash-based proofs that anyone can merge, so its last proving step has to wait for the signature. This page works out what it costs to bring back [signing and proving in either order](../../goals.md#r6) with hashes alone.

The signing device signs by making a small zero-knowledge proof of its own, and exactly one such proof travels beside each payment until a merge absorbs it. Once the transaction id is fixed, an account with a single device can approve before or after its wallet proves. Shared accounts still approve first.

The price is high for what it buys. Every payment carries 11.6 kB more in the mempool, beside a proof of 81 kB, and 32 bytes more on chain. Block provers do 1.6 to 2.7 times the work, and the signature's security becomes an assumption on the real hash. In return, one proving step of 0.3 s moves ahead of the approval.

## 1. The idea

With curves, a spend shows a rerandomized key $rk=ak+[\alpha]G$. The *device*, which holds the seed, signs under $rk$. Its *host*, the untrusted computer that drives it, proves that $rk$ blinds the key that owns the note. Both can compute $rk$, so neither waits for the other.

A hash $h$ can blind a key too. Let the device's secret be $a$ and its public key $y=h(a)$. For a random *blinder* $\alpha$, the *blinded key* is

```math
u=h(\alpha,h(a)).
```

To sign under $u$, the device proves that it knows $\alpha$ and $a$, with the message hashed into the proof. We call this a *key proof*. It follows [Bellebaum](https://eprint.iacr.org/2025/1193)'s key blinding from symmetric primitives. Our page on [hash-based key blinding](../keys/hash-key-blinding.md) brings that idea to a shielded ledger, with two key proofs for every four spends or outputs. Here one serves a whole payment.

Suppose that Alice has one device and pays Bob.

1. Her host lays out the payment, which fixes its identifier txid. It picks $\alpha$ and computes $u$ from her public key.
2. The host proves that the values add up and the notes can be spent. In one more step, the *link*, it proves that $u$ blinds a key of the account that owns the notes, without showing which account.
3. Before, during or after this proving, Alice approves the payment on her device. The device replies with a key proof for $u$, on a message that hashes txid.
4. The host sends out the payment with its own proof (the *wallet proof*), $u$ and the key proof. We say that the key proof *rides* with the payment. Validators check the two proofs separately.
5. Whoever merges the payment with others, or into a block, verifies the key proof in a circuit. Only $u$ stays on chain.

Now suppose that Alice shares an account with Carol, and both must approve. Two riding key proofs would announce this. So the link has a second mode, in which it verifies the members' key proofs inside its own circuit and puts no condition on $u$. We call such key proofs *inlined*, and Alice's in the first example *linked*. The host then makes up a key and lets a *dummy* key proof ride. Either way, the public sees one wallet proof, one $u$ and one key proof.

The second mode does another job for free. Alice's first payment could have been proved that way too, so her link has a second witness, in which $u$ has nothing to do with her account. If proofs hide which witness they used, we may swap that one in, and this is how we prove that $u$ hides her key.

**Results.** Theorem 1 shows that, with correct circuits and validators that compute each statement themselves, a theft needs a failure of extraction, a forged key proof, a collision or a break of a PRF. Theorem 2 shows that $u$ and the riding key proof look like those of a fresh key, apart from which of them repeat. That holds even against someone who knows the seed, provided that host and device are honest and free of faults, their randomness is good, and what they store and exchange stays private. Circuits compute the very hash that key proofs use, so we cannot model it as a random oracle. The theorems therefore assume extraction, unforgeability and hiding for the real hash, and they yield no security level. For key proofs that no circuit verifies, Proposition 3 proves unforgeability and hiding against classical attackers in the random-oracle model, under hypotheses on their format, and Lean proves such a bound on forgery for our format on the test network, for uniform keys and mask secrets and with no bound on the time to turn a forgery into a collision.

**Costs.** Our *baseline* is the 81 kB variant of the recursive design with a [hash-based signature](recursive-hash-signer.md), which a proving step verifies after approval. A key proof and $u$ take 11,568 bytes, which is 14% of a wallet proof. A block prover does 1.6 to 2.7 times the baseline's work per payment, and a pairwise merge of short lists takes up to twice as long. The device does less work than the baseline's, 94 million cycles against 317 million (138 million in a form that signs twice, which does not fit this device), but it needs 16 kB of RAM against 6.3 and 96 kB of flash against 74. The step that moves ahead of approval takes 0.3 s, and our wallets hold every payment back for 45 to 105 s to hide their timing, so the user would hardly notice the time saved.

**Limits.** The link waits for txid. An early link serves only while the host keeps it in memory, and while the payment keeps its fee and its *anchor*, the chain state that the proof refers to. By default that leaves 33 to 40 blocks for the approval. Every wallet on the chain must use this one signer, and a payment spends from one account. Three of the recursive design's formal games are lost, including the one for order (Section 8). Publishing what the device sends has costs of its own. A malicious device can leak its seed in a riding key proof, and someone who records a reply can see whether it rode, and so tell a linked device from a member of a shared account (Section 5).

## 2. Setting

**Hashes.** A *word* has 32 bytes, and $h$ is BLAKE3 with one word of output and a separate tag for each use. The proof system has a [simulation trapdoor](../../08-zero-knowledge.md) in the manner of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): whoever found a preimage of a certain public constant could forge proofs. Nobody generates such a preimage. We count as a *collision* any two inputs with one value, within a tag or across tags, and also a preimage of 0 or of the trapdoor's constant.

We write $\mathrm{Col}$ for the probability that the reduction in a proof finds a collision. Likewise $\mathrm{prf}$ is its advantage against $h$ as a PRF, whose key is a secret word at fixed positions among chosen inputs. To *hop* a secret word is to replace the values that it keys by uniform words, at a cost of $\mathrm{prf}$.

**Accounts and payments.** The ledger is that of Section 4 of [hash-based key blinding](../keys/hash-key-blinding.md). An *account* is a word $K=h(t,rt,\eta)$, where $t$ is a threshold and $rt$ is the root of a Merkle tree of 16 *seats*. An empty seat has the leaf 0, and a member's seat has $h(\tilde{y},y)$. Here $\tilde{y}$ is the member's signature key in the baseline, which plays no other part, and $y$ is the key for key proofs (the recursive design's *token key* tk). The keys are fixed with the account, and enrollment checks that the $y$ are distinct.

A payment is made of *groups* $j=0,\ldots,c-1$, each with up to four *actions*, which are spends or outputs. A group publishes the word

```math
A_j=h(h(\gamma,k_1,\ldots,k_4),\rho),\qquad k_i=h(K,b_i),\qquad \gamma=h(\zeta,lo,hi).
```

The $k_i$ are *address words*, $\rho$ commits to the actions, and $[lo,hi)$ is the *range* of groups that the account signs together. The words $b_i$, $\zeta$ and $\eta$ are random, and hide what is hashed with them. One account owns all the groups of a payment, as in the baseline, so honest ranges are $(0,c)$. A payment that spends no note uses a *one-plan account*, whose key the host makes for that payment alone.

The txid hashes all the $A_j$, the memo, the *payouts* (public outputs), the expiry and the consensus rules in force. It leaves out the anchor and the fee. Anyone who holds the last group's witness can set the fee, up to an approved cap.

Each group has a *value statement*, which covers its notes, nullifiers and sums. It contains $A_j$ but not txid, and we write $D_j$ for its digest. We need one fact about it, Lemma 5 of [hash-based key blinding](../keys/hash-key-blinding.md).

**(V)** If a witness for $D_j$ shows the nullifier of a note with address word $k$, then $k$ is one of the address words under $A_j$, or the witness and the note give a collision.

A host fixes a payment in a *plan*, which it keeps in a *plan file*, and hands *jobs* to provers. It then *releases* one or more *versions* of the payment to the network, each consisting of the transaction's body, its proof and whatever rides.

**Proofs.** We use the recursive design's [self-verifying proofs](../recursion/self-verifying-proof-format.md). A proof is an *object* of 80,864 bytes. Its statement is a *root*, the hash of an anchor and of a tree or chain of words. A *step* makes one object from input objects and other data, and its witness is a *table*. Each step runs one circuit from a fixed *registry*, whose key is hashed into every object's header. Our registry has 15 circuits, and the baseline's has 16. Steps can *lift* a proof to a later anchor, merge proofs, cut parts out of a merge, and make a block proof. Block provers run these steps on other people's objects.

Here a step's randomness comes from the seed $E_r(\mathrm{in})\oplus E_w(\mathrm{in})$, where $E$ is keyed BLAKE2b of all the step's inputs, $r$ comes from the operating system and $w$ from the caller. One half of the seed keys the step's pads, and the other gives a key for each attempt at the proof.

**Key proofs.** A device's seed, its *master*, gives a child $\sigma$ by tagged SHA-256, where each tag fixes the length of its input (“Seeds”, under the names and tags in Appendix A of [the specification](../systems/recursive-design-specification.md)). The secrets of transparent keys (§15.1 there) count as children too. For an account identifier id, the secret is the 512-bit value $`a=\mathrm{KMAC}_{\sigma}(0,\mathrm{id})`$, and $y=h(a)$. A key proof on $(u,f)$ is [a proof of 11,536 bytes](../../code/shared/key-proof/) that the signer knows $(\alpha,a)$ with $u=h(\alpha,h(a))$. It is an interactive oracle proof compiled with a Merkle tree and Fiat–Shamir, with the message $f$ in every leaf. The compiler uses keyed BLAKE3 calls that no other use of the hash shares.

The proof's masks are expanded from a *request word* $\omega$, which the host supplies, and from

```math
\mu=\mathrm{KMAC}_{\sigma}(1,\mathrm{id},\varphi,d,o,u,\alpha,\omega,f).
```

Here $\varphi$ names the proof's *format*, $d$ is a digest of the signing code, and $o$ is *noise* that the signer draws. Two different proofs on the same masks can reveal $a$, so $\mu$ hashes everything that a proof depends on, even the code. We assume the following of honest signers.

**(R)** Masters are fresh, and are read only to make children. Nothing but the above reads $\sigma$ or $a$. The identifier id names the chain, the kind of account, the map from $a$ to $y$ and the account's label. Runs of different code differ in an input. There are no faults.

There are two verifiers. Ver checks one key proof outside any circuit. Chk checks several inside a circuit. It runs Ver on each, except that it leaves the three final equations to one joint run over all the proofs, on advice that anyone can compute. Section 1 of [the page on signers that answer with proofs](../recursion/proof-cycle-twins-signers.md) defines both.

## 3. Construction

### The statement

A payment carries one blinded key $u$ beside its proof, outside txid. From it and the body, a validator computes

```math
f=h(A_0,\mathrm{txid},0,A_{c-1}),\qquad v=h(u,f,c,\varphi),\qquad l_j=h(A_j,v),\qquad \pi=h(f,u).
```

The message $f$ is what devices sign, and has the same form as in the baseline. The *link word* $l_j$ will stand for the claim that the account behind group $j$ has approved $f$, provided that $u$ has a key proof on $f$. The word $\pi$ will stand for the claim that it has one. Every link word hashes the same $u$ and the count $c$, which is why one key proof serves all the groups.

The *payment's word* is a hash tree over $D_0,l_0,D_1,l_1,\ldots$. A lone payment may ride: its object comes from a link and has its root on this word, and validators run Ver on $(u,f)$. Otherwise, and always in blocks, the root is on a hash chain over each payment's word and its $\pi$. If Alice's payment has one group, her host first proves $D_0$, then links to get a root on $h(D_0,l_0)$, and a block prover later adds $\pi$.

Nothing in the proof ties $D_j$ to $l_j$. The proof verifier would accept a victim's $D_j$ beside a link word made from a thief's $A_j$, or one of the link's working words (below) in place of $D_j$. So it matters that validators compute the statement themselves.

**(O)** Validators compute $D_j$, $A_j$, $f$ and $c$ from one parsed body, and take exactly one $u$ per payment. For supply integrity (no value is created), they also require all the $D$, $A$ and $f$ in a list of payments to be distinct.

### True words

A quorum may be too large for one step to check, and a payment may have too many groups. So the link can leave a working word for the next step. This is either a tally $\mathsf{ok}$, which says that $n$ more approvals are needed and which seats have been counted, or a word $\mathsf{fin}$, which says that the quorum is met.

Here is what each word should mean. Let $t'=\max(t,1)$, so that even an account with threshold 0 needs an approval. In a set of tables, a word is *true* if it is 0, a $D$ with its witness, a *join* of two true words (a pair in a tree, or one element added to a chain), or one of the following, with all the openings and key proofs in the tables.

- $\mathsf{ok}=h(n,J,K,x)$, where $J$ is a set of $t'-n$ seats of $K$, and each seat $i\in J$ has a key proof on $(h(\alpha_i,y_i),x)$ that passes Chk.
- $\mathsf{fin}=h(K,v)$, where $v=h(u,f,c,\varphi)$ and the condition for $\mathsf{ok}$ holds for $K$, $x=f$ and some $n$ and $J$. Moreover either $n=0$, or $n=1$ and $u=h(\alpha,y)$ for the key $y$ of a seat outside $J$. That seat is the linked one.
- $l=h(A,v)$, where $A$ opens on the account $K$ and the range $(0,c)$, and $h(K,v)$ is true.
- $\pi=h(f,u)$, where a key proof on $(u,f)$ passes Chk.

These four conditions do not mention the anchor, so they survive a lift.

### Two circuits

Two circuits verify key proofs. Each has a fixed number of *slots*, runs Chk on the key proofs in all of them, and *lists* the ones that count. The other slots are *idle*.

The *key-proof merger*, or just the *merger*, has ten slots and outputs the chain of $\pi$ for the key proofs that it lists. It is a different circuit from those that merge objects. Its output is at anchor 0, which can be merged with any anchor. With no key proof listed, it supplies the empty input for other steps.

The *link* takes one input object, which it may lift. It picks two words $s_1$ and $s_2$ under that object's root, each by a path of at most 5 joins. It opens one account $K$, takes a message $x$, a blinded key $u$ and a count $c$, and sets $v=h(u,x,c,\varphi)$. It has four slots, and applies these rules.

- *Start.* Set $(n,J)=(t',\emptyset)$, or resume from $s_1=h(n,J,K,x)$. If $s_1=h(K,v)$, the link is already *done*.
- *Inline.* Once for each slot, and only if $n>0$, the link may take a seat $i\notin J$, check a path from a leaf $h(\tilde{y},y)$ at position $i$ to $rt$, and go to $`(n-1,J\cup\{i\})`$. The chain over the words $h(x,h(\alpha,y))$ of these seats must equal the chain over the $\pi$ of the listed key proofs.
- *Close.* The link is done if $n=0$. It is also done if $n=1$ and $u=h(\alpha,y)$, for a leaf $h(\tilde{y},y)$ with a path at some position $i\notin J$.
- *Set.* Open $s_2$ as a tree of pairs with up to 32 leaves. If the link is done, it may pair any leaf with a word $h(A,v)$ whose $A$ opens on $K$ and $(0,c)$, or replace the first leaf by such a word. Output the new tree. If wanted, pair it with $h(K,v)$ when done, and with $h(n,J,K,x)$ otherwise.

Alice alone starts at $n=1$ and closes at once, using no key proof. Alice and Carol start at $n=2$, inline both of theirs and close at $n=0$. A quorum of 16 takes four steps. A step has room for 3,903 hash calls, [of which](../../code/signing/signer-proof-payments/prototype/circuits.out) the merger uses 3,323 and the link 3,793.

We assume that the circuits are correct, in both directions. Section 8 has the evidence.

**(F)** Unless it uses the trapdoor, a table that satisfies the merger or the link obeys the text above. A table that uses the trapdoor holds a preimage of its constant. Nine other circuits output only 0, a $D$ with its witness, and joins and parts of their input words. The remaining four concern a note's history, and feed only each other and a value circuit, which passes on none of their words, as in [the baseline's relations](../recursion/self-verifying-proof-relations.md).

**(F′)** The link accepts inputs that obey its rules. An honest key proof on a fresh $\omega$ is refused by its signer, or fails Ver or Chk, with probability at most $\beta$. Here *fresh* means drawn uniformly, kept secret and read only by the signer. The bound must hold for keys and other inputs of an attacker's choice, and for each new run on such an $\omega$, even after earlier key proofs on it have been seen. An idle slot of the link holds a public filler or a copy of an inlined key proof, and never the one that rides.

### The device

The host's *request* describes the payment as in the baseline, and adds $\varphi$, a word $\alpha'$ and $\omega$. The device rebuilds every group on its own account and the range $(0,c)$, computes txid and $f$, and displays the payment. After approval it takes $\alpha=h(\alpha',A_0)$, draws $o\ne 0$, and replies with $u$ and a key proof. It keeps no state, and it never signs for a one-plan account. An honest host that holds a lasting key signs by the same rule, and a key on any other host counts as corrupt.

Faults remain an open problem for our device. The noise gives a repeated request new masks, but the device cannot tell when its generator is stuck. Two runs of one request then share their masks, and a fault in one of them can change its challenges. [Two such proofs](../../code/keys/hash-key-blinding/device/equal_masks.py) give the key to the host, and three to any observer, as in the attacks of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) on deterministic lattice signatures.

### The host rule

A version has the same shape for every kind of account, but hosts also raise fees, restart and resend. If a dummy changed between two versions where a device's key proof would have stayed, an observer could tell them apart. So all hosts must follow one rule, which the circuits do not enforce.

A plan keeps a secret *plan word* $\theta$. It is derived, in two calls of $h$, from a fresh word $z$, all the parameters and the payment's data. We write $`h_{\theta}`$ for $h$ keyed by $\theta$. It also reads $\varphi$, which the consensus rules fix, and an *account key*, which hosts derive from the viewing key. Theorem 1 needs only $\theta$ and the first item below, and the others are for hiding.

- *Hosts' keys.* A one-plan account has $`\sigma=h_{\theta}(4)`$. Its key, like any other that a host holds, signs with drawn noise $o\ne 0$. If a call to such a key fails, the plan stops.
- *Requests.* The host sends $`\alpha'=h_{\theta}(1,f,\text{seat})`$ and $`\omega=h_{\theta}(3,f,\text{seat},\text{fresh bytes})`$. So a plan has one $u$ for each txid.
- *Who links.* Only single devices are linked, and all other accounts inline their key proofs. So do *wary* users, who do not trust their device with a public channel. That choice is a bit of the plan, and a restored wallet forgets the setting.
- *Dummies.* A dummy has $`\alpha=h_{\theta}(2,f,0)`$, $`\sigma=h_{\theta}(2,f,1)`$ and $o=0$. Its request word $`\omega=h_{\theta}(5,f,\ldots)`$ reads two more things and nothing else: the host's own code digest, and the inlined key proofs that came from devices, in the order of their seats. If none came from a device, a random value saved with the last approval takes their place.
- *Storage.* The host saves $u$ and the riding key proof before release, and reuses them. For every kind of account, links are cached in memory under their root, and are never stored without their version. A restarted host links again.
- *Uniform choices.* Nothing else depends on the kind of account or on the cache. All plans have one cap on their size and one rule for their anchor. It is 56 blocks below the expiry if that is the default one, and a recent block otherwise. Nonces are the least that work, idle wires hold constants, and transparent signatures take their randomness from the plan and the message. Only riding versions leave the host, each 45 to 105 s after its trigger (the user's order, the last approval, a new tip or the previous release), as in the baseline. This delay is all that hides how many steps the host ran first, such as none or four after the last approval.

### Either order

**Proposition 1 (order).** Fix the plan of a valid payment and its txid. Suppose that the plan links a single device, so it is not wary, and that the device has exported its key $y$. The value steps read no txid, the link reads no reply, and the device reads no object. The link's object, $u$ and the device's key proof make up a version. Given (F′), both proofs of that version verify, except when the host's prover fails or in an event of probability at most $\beta+\mathrm{prf}$.

*Proof.* The host computes $u$ from $\alpha'$, $A_0$ and $y$, and the link closes at $n=1$ with no key proof inlined. The request's $\omega$ hashes a word of fresh bytes at a fixed position, so hopping that word makes $\omega$ fresh, and (F′) applies. ∎

The key proof does enter a circuit later, but that is the block prover's work. All the orders run with real proofs in [our prototype](../../code/signing/signer-proof-payments/prototype/), on a toy chain with devices in software. Its host derives the keys, requests and dummies of the host rule, and keeps the cache. It has no cap of its own on a plan's size, no rule for anchors and no delay before release. It holds the plan's file in memory only. Its caller must put the key proofs that a dummy reads in the order of their seats, and stop a plan after a failed call.

An early link serves for as long as the host keeps it in memory and its anchor and fee stand. The fee is in the last $D_j$. By default the anchor is 10 to 17 blocks deep when the plan is made, the expiry is 56 blocks above it, and a payment must leave at least 6 blocks before it expires. That leaves [33 to 40 blocks](../../code/signing/signer-proof-payments/theft_steps.py), or 41 to 50 minutes, after which a new plan and a new approval are needed. A payment with a later expiry, as for an offline device, stands out just as it does in the baseline, and takes an anchor that moves every 8 blocks. A lift then follows the approval and nothing is gained, unless the host lifts each time the anchor moves.

## 4. Theft

Spend authority means that an account's notes move only if its quorum approved that txid. The results of this section are for classical attackers.

### The game

The attacker runs all miners, all provers, including those who merge proofs, and all hosts except those of honest plans. It chooses every request to a device, and the game logs every approval. It holds all children of the masters except $\sigma$, and it may corrupt keys and masters.

A plan may be declared *honest* at the moment it is fixed. Its $z$ is then uniform and serves nothing else. The attacker never sees $z$, the two words derived from it (its child and $\theta$) or the plan file, and cannot write to that file. What the plan's host signs is logged like an approval.

An account is *enrolled* if an honest party computed $K$ from its leaves. The host of an honest plan enrolls the plan's one-plan account and its key. A seat is *intact* if an uncorrupted key enrolled there. Every other nonempty seat is *corrupt*, even one that holds a copy of an honest key.

A version *touches* $K$ in either of two cases. One of its value statements shows the nullifier of a note that the game lists, with its opening, as belonging to $K$. Or it contains a group that an honest party planned or rebuilt on $K$. A *theft* is an accepted version that touches an enrolled account, although fewer than $t'$ of its seats are corrupt or have logged an approval of this account and txid.

The game does not ask whether the input values that a device displays are true. That also needs the proof of each note's history, as Section 4 of [hash-based key blinding](../keys/hash-key-blinding.md) explains.

### Two assumptions

Like [other recursive designs](../../07-recursion.md), we assume extraction. Here the extractor must also work beside signers, whose replies are themselves proofs on the same hash. In both assumptions each key's $\sigma$ is uniform or a master's child, and there is one format.

**(X)** Take any machine that runs all the parties except for their use of $\sigma$. It asks for keys, key proofs and corruptions, and stops with an accepted version and an index $j$. Then there is an extractor for this machine that gets its code, randomness, queries and answers, makes no query of its own, and halts in time $\tau$. Except with probability $X$, it outputs satisfying tables for all the steps on these paths:

- the path to $D_j$;
- the path to $\pi$, with the whole table of its merger, unless the key proof rides;
- the paths to $l_0$ and $l_j$, continued down through $\mathsf{fin}$ and $\mathsf{ok}$ to their start, however long they are.

**(U)** A machine that runs this extractor forges with probability at most $U$. To *forge* is to output $\alpha$ and a key proof on $(h(\alpha,y_i),f)$, for an uncorrupted key $i$ that never signed $f$, which passes Ver, or passes Chk in some batch with some advice.

The collision finder runs the extractor too. So that $X$, $U$ and $\mathrm{Col}$ are small is one joint assumption, about one extractor.

### The bound

**Lemma 1 (extracted words are true).** Assume (F). Every word $D$, $l$, $\pi$, $\mathsf{ok}$ or $\mathsf{fin}$ that an extracted path follows is true, or the tables give a collision.

*Proof.* Suppose that there is no collision. Then no table uses the trapdoor, each word has one opening, and its tag tells what sort of word it is. We use induction up each path. By (F), a step either copies a named $D$, $l$, $\pi$, $\mathsf{ok}$ or $\mathsf{fin}$ from an input, or makes it. A copied word stands alone or under joins whose openings we carry along, and the path continues into that input. No path enters a step on history. A $D$ is made only with its witness, and the other words only by the merger or the link.

The merger's table has a key proof for each $\pi$ that it makes. In a link, the condition for $\mathsf{ok}$ holds at a fresh start, where $J$ is empty, and at a resumed one by induction. The two chains in Inline are equal, so each inlined $h(\alpha,y)$ has a checked key proof on $x$. Its seat is not yet in $J$, so Inline preserves the condition. A link that is done has either passed Close, which is the condition for $\mathsf{fin}$, or read a $\mathsf{fin}$ that is true by induction. Set then gives the condition for $l$. ∎

**Theorem 1 (theft).** Assume (V), (R), (O), (F), (X) and (U). With $P$ honest plans, a theft has probability at most

```math
X+U+\mathrm{Col}+3P\,\mathrm{prf}.
```

*Proof.* For each honest plan, hop $z$, its child and $\theta$. This costs $`3P\,\mathrm{prf}`$ and makes the $\sigma$ of each one-plan account uniform, so its key becomes one of the keys in (X) and (U). Stop at the first theft, let $j$ be a group by which the version touches the account $K$, and run the extractor. Suppose that it succeeds and that there is no collision.

An address word of $K$ lies under $A_j$, by (V) or by the game's own opening of the group. By Lemma 1 the word $l_j$ is true. So it opens on this $K$, and the matching $\mathsf{fin}$ opens on the $u$, $f$ and $c$ that the validator computed. Hence $t'$ distinct seats of $K$ have a key proof on $f$. The inlined ones are in the links' tables. A linked one either rides and passes Ver, or lies behind $\pi$.

None of these seats is empty, since opening the leaf 0 as $h(\tilde{y},y)$ would give a preimage of 0. As this is a theft, one of them is intact, and its key $i$ has logged no approval of this account and txid.

Suppose that $i$ had signed $f$. The message fixes $A_0$ and txid. So the signer rebuilt $A_0$ at index 0 under this txid, on its own account and, by its rule, on the whole range $(0,c)$. It therefore rebuilt $A_j$, its account is $K$, and it logged the approval. (A one-plan key has only one account.) This is a contradiction, so the key proof of $i$ is a forgery. ∎

The proof would also stand if devices were willing to sign part of a payment, because $l_0$ shows that the range in $A_0$ is $(0,c)$.

The assumptions are close to the conclusion. We know no extractor for (X), which is not falsifiable, and [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that extraction fails beside some signers. Moreover the machine in our proof stops only at a theft, so for that machine (X) follows from the absence of theft. What the theorem adds is that the construction opens no other way to steal. Tallies cannot be moved between accounts or messages, no seat counts twice, and a dummy counts for nothing. Whether key proofs are inlined or linked, (U) is what stops a host, a holder of the viewing key, one member of a quorum, or someone with an early link.

A link also stays with its transaction, even if every key leaks.

**Proposition 2 (a link fixes its txid).** Assume (O). Whatever the attacker holds, a link word $l_j$ from one version is accepted in another only with the same txid, or there is a collision.

*Proof.* Validators compute the link words from each version's own body. The word $l_j$ fixes $v$, which fixes $f$, which fixes txid. ∎

To move a group to another txid, the attacker must make a new $l_j$. We assume that this takes the openings of $A_j$ and $K$, and call this informal assumption **(N)**. A link job contains those openings, so $t'$ leaked keys and one link job are enough. A request serves as well, except that a single account's request leaves out $\eta$, which is derived from the viewing key. Section 5 of [hash-based key blinding](../keys/hash-key-blinding.md) stops such a move, for accounts with threshold 1, by a *binding key* that signs a second key proof. We have no second one to use.

### Evidence for the assumptions

Nothing that we know bounds $X$ or $U$, or the hiding term $I$ of Section 5. The baseline is better placed, since [its signature](recursive-hash-signer.md) has a bound on forgery. Supply integrity needs no assumption on key proofs, as Lean proves for our test network (Section 8). For spend authority, the evidence comes from ideal models.

Key proofs are sized for an error of $2^{-132}$ per round, using our polynomial-multiplier test, Theorem 1 of [the page on Reed–Solomon multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md). Published coding theorems, as we combine them, give the weaker guarantee of about $2^{-73}$ for the same protocol (Section 1 of [the page on signers that answer with proofs](../recursion/proof-cycle-twins-signers.md)). The test of [Feneuil and Rivain's SmallWood](https://eprint.iacr.org/2025/1085), with five mask polynomials, reaches $2^{-132}$ by a union bound. [We compute](../../code/keys/hash-key-blinding/bounds/row_coding.py) 15.6 kB for a key proof sized in that way, in place of 11.5, with a quarter more hash calls to verify it and 45% more for the signer to hash its columns. [Those calls](../../code/signing/signer-proof-payments/values.py) would leave room for at most nine slots in the merger and three in the link, so a quorum of 16 would take six steps or more.

The steps of the 81 kB variant end in the polynomial-multiplier test too, where the published bound for unique decoding guarantees 31 to 43 bits, against 132 (Section 4 of [the proof format](../recursion/self-verifying-proof-format.md)). The 128 kB variant avoids the test, and the longer key proof would suit it.

One way to study recursion with a random oracle is through [twins](../recursion/proof-cycle-twins.md). A twin is a non-succinct model of the proof system, in which a proof comes with a list of its circuit's hash calls for the verifier to repeat. If the list holds every call, it holds the one that hashes $a$. So in that model one key proof reveals the key, and (U) is false. Theorem E of [the page on signers that answer with proofs](../recursion/proof-cycle-twins-signers.md) bounds theft of notes in two other twins, under further hypotheses and without one-plan keys. One computes $y$ with a different hash. The other, the *light* twin, computes it with ordinary code for the same compression function that it elsewhere treats as an oracle.

### Key proofs with an ideal hash

If no circuit verifies them, key proofs can be analyzed as ordinary signatures in the random-oracle model. The argument for unforgeability is short. The secret $a$ has 512 bits and $y$ has only 256, so $y$ leaves about $2^{256}$ candidates for $a$, and zero-knowledge proofs do not narrow them down. From a forgery we extract a preimage of $y$. Either it differs from $a$, and we have a collision, or the forger has made a lucky guess. The work lies in showing that the extractor did not read $a$ from the honest signer's own queries. Here it helps that every leaf holds the message, since the extractor can ignore leaves made for other messages. This argument gives Theorem 1 of [hash-based key blinding](../keys/hash-key-blinding.md), for another compiler and for Ver alone. We now carry it over, together with that page's Corollary 1 and Theorem 2.

**The model.** We take the light form of the compiler in Section 1 of [the page on signers that answer with proofs](../recursion/proof-cycle-twins-signers.md). A random function $O$ answers its keyed BLAKE3 calls, which is [an assumption about that mode](../systems/hash-modes.md). All other hashing is ordinary code. Ver and Chk are programs that query $O$, and no circuit computes it. The queries are of these kinds.

- A *mask* query holds $\omega$ and both halves of the 512-bit $\mu$, and gives the prover's randomness.
- Each *column* of the committed table is hashed by two queries. The first, $`\mathrm{col}_0`$, holds $f$ and four symbols. The second, $`\mathrm{col}_1`$, holds the first's digest and the other symbols.
- *Tree* queries hash the columns together.
- *Transcript* queries chain the instance, $f$ and the prover's messages, and *squeezes* expand a state into challenges. Chk's joint run has a chain of its own.

The algorithm Sign is a function of $\sigma$, id and $(\alpha,\omega,f,d,o)$, and proves $u=h(\alpha,y)$. It reads $\sigma$ only in $a$ and $\mu$, reads $\omega$ only in $\mu$ and mask queries, and reads $\mu$ only in mask queries. A *run* is Sign on a new input, and a repeated input returns the same bytes. A helper makes each transcript query's squeezes right after it. The other queries of all parties, verifiers included, number at most $Q'$, whatever the keys and answers.

**Assumption (format).** Hypotheses (P2), (P3) and (K1) to (K4) of that page hold, with $\epsilon_0$ and $\beta_0$ for its $\epsilon$ and $\beta$, and with both clauses of (K4) holding given the witness. In brief:

- (P2), (P3). All the prover's randomness comes from masks, runs of different code differ in an input, and nothing leaves the signer before all its queries are made. The queries are separated by kind, and from all other hashing.
- (K1), (K2). In each round, and in Chk's joint run, a fraction of at most $\epsilon_0$ of the challenges is *bad*, even when some columns are erased. An efficient decoder Dec turns an accepted transcript with no bad challenge into a witness.
- (K3). With truly random masks, and any challenges that pass a certain test, the verifier's view can be sampled exactly from the instance. Uniform challenges fail it with probability at most $\beta_0$.
- (K4). The symbols in $`\mathrm{col}_0`$ are 512 uniform bits before a run. In an unopened column they stay uniform given the view.

For our format, Lemma E0 of that page reduces (K1) to the soundness of the sumcheck rounds, which Lean proves for the constants of a test chain, with a Dec that makes fewer than $2^{19}$ products in the field. We also assume that all builds $d$ meet (K3) and (K4) with one test and one efficient sampler. They refuse only when that test fails. They try nonces upward, and stop at the first that passes or at one common cap, where a miss counts in $\beta_0$. A reply is a fixed refusal, or a key proof on which Ver makes only queries of the run. The queries that Ver makes determine a key proof's bytes. For part (b) only, the last challenge comes from the last transcript query, and a prefix with no more unerased columns than a key proof opens has no bad challenge, unless its challenge is the last.

**The forging game.** There are $N_0$ masters as in (R), where a uniform $\sigma$ counts as one. They have $N$ keys in all, those of one master under distinct id, and each key makes at most $q$ runs. The attacker holds all children but $\sigma$, gets each $y_i$ and chooses all inputs of Sign. It may corrupt a key, which reveals $a_i$ and every $\mu$ under that id, or a master, which corrupts all its keys. It outputs an uncorrupted $i$, words $\alpha$ and $f$, and a key proof on $(h(\alpha,y_i),f)$ that passes Ver, or passes Chk in a batch with advice.

**The linking game.** The attacker picks every $\sigma$. For each of $g$ *handles* it names a key, and the game draws a secret $\alpha$ and shows $u=h(\alpha,y)$. A request names a handle, $f$, a *ticket*, $o$, and the true digest $d$ of an honest build. The game draws a secret $\omega$ for each new pair of handle and ticket, and shows the reply. At most $m$ requests are new. A simulator sees only the handles' numbers, the messages and which requests repeat, and it may program $O$.

Let $\mathrm{prf}'$ bound the reductions' advantage against the map from a uniform master to its children, and against KMAC under a uniform $\sigma$. Let $\mathrm{Col}'$ be their probability of finding two inputs with the same $\mu$, under a key of their choice. Each reduction runs the attacker, all signers, a table of $O$, the sampler and Dec once. Put $p=2^{-256}$ and $D'=Q'\epsilon_0+2{Q'}^2p$.

**Proposition 3 (key proofs with an ideal hash).** Make the assumption on the format.

(a) The forger succeeds with a message $f$ that $i$ was never asked to sign with probability at most

```math
T=D'+\mathrm{Col}+2N_0\,\mathrm{prf}'+Nq(\beta_0+5Q'p)+Np.
```

(b) If at most $\Lambda$ keys are asked to sign any one $f$, the forger succeeds with a key proof that $i$ did not return on these $u$ and $f$ with probability at most $T+\Lambda Q'\epsilon_0$.

(c) The linking game and its simulation differ by at most $`g\,\mathrm{prf}+m(\beta_0+6Q'p)+\mathrm{Col}'`$. The game of (I) in Section 5, played with $O$, has advantage at most

```math
2g\,\mathrm{prf}+4m(\beta_0+6Q'p)+2\,\mathrm{Col}'.
```

Here that game's labels serve as tickets, each local to one blinded key, $m$ counts its new triples, and $Q'$ counts the runs of both its sides.

*Proof.* We use three lemmas from [the compiler's page](../recursion/proof-cycle-twins-signers.md). There a *reading* recovers a committed table from the log $\mathcal{L}$ of all queries, by following digests backward. It erases any column whose $`\mathrm{col}_0`$ is missing or holds another message. *Hit* is the event that a new query's digest matches an older value of its kind, or that its challenges are bad for its reading. By Lemma E1, Hit has probability at most $D'$, and without it every key proof that passes Ver or Chk on logged queries decodes. Let $`\mathcal{L}_i`$ be the log without the masks and unopened columns of the runs of key $i$. By Lemma E2, a simulator Sim can replace those runs, even for someone who sees $`\mathcal{L}_i`$. By Lemma E3, a guess made from $y$ alone equals $a$ with probability at most $p$.

(a) A machine draws the masters, and runs the forger, the real signers and the verifier on a lazily sampled $O$. Unless Hit occurs, Dec gives $`(\alpha^{*},a^{*})`$ with $`h(\alpha^{*},h(a^{*}))=h(\alpha,y_i)`$. So $`h(a^{*})=y_i`$, and then $`a^{*}=a_i`$, or else the machine outputs a collision.

Let $`\mathrm{Dec}_i`$ be the decoder run on $`\mathcal{L}_i`$. Without Hit it agrees with Dec on this key proof. Masks are never read. An unopened column from a run of $i$ has another message in its $`\mathrm{col}_0`$, which is the only match for the digest in its $`\mathrm{col}_1`$, so both decoders erase it. What remains is the event $S_i$ that $i$ is the key named, it is uncorrupted, and $`\mathrm{Dec}_i`$ gives $a_i$.

A reduction can test for this event. Fix a master, and stop if it is corrupted. Replace its children by uniform words, and then $`\mathrm{KMAC}_{\sigma}`$ by a random function. This costs $`2\,\mathrm{prf}'`$ for the union of its events $S_i$. Now fix one of its keys $i$, by order of creation, and stop if that is corrupted. Its values $\mu$ are uniform and independent for different inputs, so Lemma E2 replaces its runs by Sim at a cost of $q(\beta_0+5Q'p)$. Then $a_i$ enters only through $y_i$, and Lemma E3 gives $p$. Sum over keys and masters.

(b) The signer's own columns may now hold the forged message, so we leave them out by hand. For $j\le\Lambda$, consider the $j$-th key that is asked to sign $f$. Let *reading $j$* of a transcript query on $f$ skip the column queries that were first made in a run of that key on $f$ and not opened there. A refused run opens none. Add to Hit the event that a new transcript query has bad challenges in reading $j$, exempting those first made in runs of that key. Runs are atomic, so these readings are fixed when the query is made, and without Hit no later query changes them. The proof of Lemma E1 then charges $\Lambda Q'\epsilon_0$ more.

The collision finder runs $`\mathrm{Dec}_i`$. If $i$ was never asked to sign $f$, part (a) gives Hit, a collision or $S_i$. Otherwise let $i$ be the $j$-th key. Let $B_i$ be the event that a query outside a run of $i$ equals a column query of that run, before or without its opening. Exclude Hit and $B_i$. The forged proof passes Ver on logged queries, since the proof of Lemma E1 shows this for proofs that pass Chk. Reading $j$ is the reading of $`\mathcal{L}_i`$, apart from columns with other messages, which both erase as in (a).

Suppose that the forged proof's last transcript query was first made in a run of $i$. A run stops at the first nonce that passes, so this query ends that run's chain. Each digest has one match, so Ver makes that run's transcript, tree and column queries. Since $B_i$ did not occur, the run opened those columns. So it was returned, on this $u$ and $f$ and with these bytes, and the forger has not won.

Otherwise, any transcript query of the forged proof that was first made in a run of $i$ is not the last. If it has a challenge, it sees only the opened columns of that run, so by our last assumption it is not bad. No other transcript query is bad in reading $j$, and without $B_i$ no column that the forged proof opens is skipped. By (K1), $`\mathrm{Dec}_i`$ gives a witness, and hence a collision or $a_i$. End as in (a), with the event "$`S_i`$, or $B_i$ while $i$ is uncorrupted", which a reduction can also test. It costs nothing more, because step (2) in the proof of Lemma E2 already counts $B_i$ up to the first refusal, and step (3) counts the refusal.

(c) Answer mask queries from a private table, indexed by request and number. This changes nothing unless one of two events occurs. The first is that two different requests with one $\omega$ share $\mu$. They differ in $f$, $d$ or $o$, so this costs $\mathrm{Col}'$. The second is that another party, or a run on another draw of $\omega$, makes a query with this $\omega$ in its position. With the private table nothing reads $\omega$, so this has probability $Q'p$ per draw.

Steps (2) and (3) in the proof of Lemma E2 hold given all the witnesses, and for runs of any keys. They replace each run by Sim for at most $\beta_0+5Q'p$, and the same sum bounds the probability of a refusal. Sim reads only $u$ and $f$. Now $\alpha$ enters only through $u$, so we hop it, one handle at a time.

In the game of (I), let both sides run on every triple, the shown side first, and make the same changes to both. Replacing their $2m$ runs by Sim costs $2m(\beta_0+6Q'p)+\mathrm{Col}'$. Then $\alpha$ enters only through $h(\alpha,y_0)$ and $h(\alpha,y_1)$, and we hop it. The two sides are now simulations on uniform words, with one pattern of repeats, so the game does not depend on $b$. We pay once for each value of $b$. ∎

**Values.** [We compute](../../code/signing/signer-proof-payments/values.py) these terms at $\epsilon_0=2^{-132}$ and $`\beta_0<2^{-120.7}`$, which is Lean's bound on a refusal for our format on the test network (`releases`, Section 8). The term $D'$ reaches 1/2 near $Q'=2^{127}$. But $Q'$ includes the signers' own queries, up to $2^{17.5}$ for a run whose nonce searches all reach their caps. If $2^{30}$ keys each sign $2^{64}$ times, $D'$ is $2^{-20.5}$ before the attacker makes a query, and $Nq\beta_0$ is below $2^{-26.7}$. At the $2^{-73}$ of published coding theorems, $T$ says nothing after $2^{56}$ runs in all, fewer than the $2^{64}$ that [we ask](../../conventions.md) of one key.

In the forging game only $N$ bounds $\Lambda$, and at $\Lambda=2^{30}$ the term $\Lambda Q'\epsilon_0$ reaches 1/2 at $Q'=2^{101}$. On the ledger an honest key signs $f$ only for the account under $A_0$. Unless there is a collision, its at most 16 members and one dummy are then the only signers of $f$, and $D'+\Lambda Q'\epsilon_0$ reaches 1/2 near $Q'=2^{126}$.

In (c), with $g=m=2^{40}$, the term $4m\beta_0$ is below $2^{-78.7}$. The term $`2g\,\mathrm{prf}`$ is negligible for a random function. But BLAKE3's claimed level allows success $\tau'/2^{128}$ in time $\tau'$, and there the term reaches 1 at $\tau'=2^{87}$. Every reduction keeps the table of $O$, so its memory grows with $Q'$.

Proposition 3 gives neither (U) nor (I). In those, circuits compute the key proof's calls on real BLAKE3, and the machine of (U) runs the extractor of (X). It also leaves out inverse and quantum queries, several formats and faults. For the format of our prototype, Lean proves a bound like (a) with no hypothesis on the format, but for uniform keys and with no bound on the time to find the collision (Section 8).

## 5. Hiding

A payment now shows two things that the baseline's does not, the blinded key $u$ and the riding key proof. We would like them to reveal neither whose key signed nor whether it was a dummy. Their values could give this away, and Theorem 2 deals with that. So could the pattern in which they repeat between versions of one payment.

### Repeats

**Lemma 2 (repeats).** Fix one plan, with its account key, format and wary bit. Assume honest devices without faults, hosts that follow the host rule, true code digests, authentic channels to devices, and no collision. Then two versions that hosts make from the plan share $u$ exactly when they share txid. A linked key proof is the device's reply. Two dummies are equal if they were made for the same txid, by the same signing code, and from the same inlined replies (or, if no key proof came from a device, from the same saved random value).

*Proof.* Without a collision, the plan maps $f$ to $u$ injectively. A dummy is a function of the plan and the things listed. ∎

So a dummy stays when the host raises the fee, as a reply does. When a device approves again, the dummy gets a new $\omega$ and hence new masks, as a new reply would. To see whether the imitation survives restarts, we searched two finite models of the host rule exhaustively. They treat hashes as ideal symbols, and have no lifts or transparent outputs.

In [the first](../../code/signing/signer-proof-payments/repeat_patterns.py), a host takes replies, links, releases up to three versions, raises the fee once, and restarts from any saved plan file with its cache kept or lost. We record which of the statements, objects and key proofs are equal. Eight kinds of account, single and shared, with keys on devices or on hosts, all give the same set of patterns. [The second](../../code/signing/signer-proof-payments/repeat_events.py) puts a single device and a shared account through the same events, and over two versions they agree event by event. This is evidence from short runs, and it says nothing about how likely each pattern is.

Other events can separate the two, for an observer who knows that they happened: a software update, a plan file carried to another host, an unused reply, or a stuck generator on the host. Restoring an image of the host's memory can do so for any observer, since it allows a pattern of three versions that only a linked device produces. If the cache drops a link once it is used, two versions are enough. A host that is restored to a moment between its early link and the approval then releases the same object twice, with different key proofs.

### The games

In the real game $\mathcal{H}$, the attacker picks all the masters and drives the honest wallets, through rollbacks, clones, lost files and updates. It sees their jobs for value statements, and it makes all other objects and all blocks. Each honest step has a hidden $r$ that serves nothing else, and is either fresh or repeats with the same $w$. When a plan is fixed, the attacker declares it *open* or *unseen*. An unseen plan obeys these rules.

- Its $z$ is uniform and serves nothing else.
- The attacker never sees $z$, its child, $\theta$, the plan file, the cache, link jobs or unreleased objects. Anything encrypted under a master counts as seen.
- The attacker cannot write to the file or the cache, except by a rollback.
- If the plan is linked, its device is honest, and the attacker neither reads nor alters what passes between host and device.

The *name* of a riding key proof consists of its plan, the input from which its $\omega$ was derived, and its $d$ and $o$. In the ideal game $\mathcal{H}^{\circ}$, unseen plans keep their names and lose their keys. For each $f$, such a plan shows the $u$ of a fresh key and blinder. It shows one key proof for each name, made on a fresh $\omega$ with a fixed $o$ and a fixed build. Its links all close at $n=0$. To allow this in a linked plan, the game itself signs one hidden key proof for each $f$, without an approval, and the link inlines it. A linked device checks, displays and logs a request as before, but does not run its signer. Open plans and the attacker's moves are the same in both games.

### Assumptions

We assume, for the real hash, that key proofs hide their signer.

**(I)** A game holds a secret bit $b$. The attacker names $f$ and two signers, one for each side, by their $\sigma$ and id, so it knows both keys. The game draws $\alpha$ and shows $h(\alpha,y_b)$. To get a key proof, the attacker gives each side a *triple* of a label, $d$ and $o$. Each signer runs on a secret $\omega$ that is drawn for each new label of its side, and signer $b$ answers. Triples must repeat on both sides or on neither, and if either side refuses, both do. The digest $d$ ranges over honest builds for devices and hosts, which share one test for refusing and one distribution of views. Over $g$ blinded keys and $m$ new triples, the attacker's advantage is at most $I$.

The unlinkability game of [Balumuri, Eaton and Lamontagne](https://eprint.iacr.org/2024/945) (Definition 3) goes the other way: it hides even the public key, and lets the attacker choose the blinder.

We also need steps to hide their witness. By Theorem 9 of [the page on what a recursive step hides](../zero-knowledge/proof-cycle-node-hiding.md), steps with true randomness on two valid inputs, for the same masked circuit and root, differ by at most a statistical term $\varepsilon$. It covers all the steps of a game together, and grows as the square root of their number of attempts. That holds for any hash. It rests on the first three assumptions below, which that page states in full, and seeded randomness needs the fourth.

- **(Z)** No constraint reads the part of a table that holds the masks.
- **(S)** A circuit checks its input objects with the same code as a verifier outside it. Only the *fold*, which combines the claims left over from those checks, reads the prover's randomness, and its assertions other than the final check always hold.
- **(C)** Values that pass the circuit's program fill a satisfying table.
- **(D)** An attempt at a proof is a function of its inputs and seeds.

That page's evidence for them concerns the baseline's registry. For ours [we tested](../../code/signing/signer-proof-payments/prototype/properties.out) (Z) on every masked circuit. On the link and the merger we tested (D), and (C) apart from corner cases of the challenges, while (S) rests on reading the code.

### The bound

The proof is a standard swap of witnesses. Once every link closes at $n=0$, nothing in the wallet proof opens $u$, and we are free to replace the key behind it.

**Theorem 2 (hiding).** Assume (I), (F′), (Z), (S), (C) and (D). Assume also that devices and hosts use true code digests and least nonces, that there are no faults, and that hosts check their input objects. Let the unseen plans have $P$ draws of $z$, $g$ blinded keys and $m$ names. Then $\mathcal{H}$ and $\mathcal{H}^{\circ}$ differ by at most

```math
\Delta=\varepsilon+2\kappa_E+(g+2m)\beta+(6P+g)\,\mathrm{prf}+\mathrm{Col}+I.
```

Here $\varepsilon$ is taken at the number of attempts in all the closing steps of linked plans, repeated links included. The term $\kappa_E$ sums a collision term and the PRF terms for $E$ under $r$, for the halves of the steps' seeds, and for the attempt keys, each over all such keys in the game.

*Proof.* (0) Hop each $r$, the halves and the attempt keys, at a cost of $\kappa_E$. Now a step's randomness is uniform, does not depend on $w$, and repeats exactly when $r$ and the input do.

(1) For each $f$ of a linked plan, the game signs one hidden key proof, with the account's $\sigma$ and with a blinder and an $\omega$ that are fresh and secret. It is refused, or fails Chk, with probability at most $\beta$. Otherwise, by (F′), inlining it and closing at $n=0$ on the same $u$ is a second valid input for the closing step, with the same circuit and root. Where the two inputs differ, both are functions of the plan and $f$, which $u$ fixes unless there is a collision. So repeats, releases and cache hits agree, and other steps run on whatever this one returns. Swap in the second input by the Theorem 9 cited above. This costs $g\beta+\varepsilon+\mathrm{Col}$.

(2) Now no step's input reads the $\alpha$ or $\omega$ of a riding key proof, or a dummy's $\sigma$. Hop $z$, its child and $\theta$, and then the $\alpha'$ behind each linked $u$, for $`(3P+g)\,\mathrm{prf}`$. Different inputs now give independent uniform values $\omega$.

(3) Apply (I). On one side is the device or the plan's dummy, and the label is the input of $\omega$. On the other is a fresh key, and the label is the key proof's name. The reduction holds all the masters, so it can sign the hidden key proofs, and it proves each link on the $u$ that it is shown. Making both sides refuse together costs $2m\beta$.

(4) Undo the hops on $\theta$, the child and $z$, and then those of (0), for $`3P\,\mathrm{prf}+\kappa_E`$. Nothing reads those $\alpha'$ any more, so this is $\mathcal{H}^{\circ}$. Roots stay true throughout, and verifiers and mergers are just code that the reductions run. ∎

The counts cost bits. Let $P=g=m=2^{40}$, with as many closing steps of at most 8 attempts. The page of Theorem 9 then has $\varepsilon$ below $2^{-96.7}$. [We compute](../../code/signing/signer-proof-payments/values.py) about $2^{-79}$ for $(g+2m)\beta$, if $\beta$ is near the $\beta_0$ of Section 4. At BLAKE3's claimed level, $`(6P+g)\,\mathrm{prf}`$ reaches 1 near time $2^{85}$.

The theorem does not say that a single device looks like a shared account. It replaces only $u$ and the riding key proof. Names survive in $\mathcal{H}^{\circ}$, so the two accounts' patterns of repeats would also have to agree, and for that we have only the finite models. Someone who holds the seed can in any case recognize the account from its nullifiers.

The prototype's prover keeps the baseline's derivation of a step's randomness, in Section 7 of [the page on what a recursive step hides](../zero-knowledge/proof-cycle-node-hiding.md). It hashes $w$, the input and a string from the system's generator into the seed, and mixes a second such string into the masks. The theorem holds for it too, with that page's $\mathsf{prf}+\mathsf{col}$ as $\kappa_E$ and with $r$ the pair of strings, which are both fresh or both repeat. Since $r$ repeats only with the same $w$, the hops of (0) again give uniform draws that can be sampled without $w$, and that repeat exactly when $r$ and the input do.

Its host also uses $z$ and $\theta$ under other tags of $h$, where the games let $z$ serve nothing else. It seeds the plan's random words from $z$ and the account key, and takes $\theta$ as the viewing key of a one-plan account, from which $\eta$ and the account key come. Theorems 1 and 2 keep their bounds, because both words still serve only as keys of $h$, at a position that the tag fixes. The hops of $z$ and $\theta$ replace these further values by uniform words too, and step (4) undoes them together.

### Toward the ledger's privacy

For one simple ledger, we now sketch privacy in $\mathcal{H}^{\circ}$. The game of Section 9 of [the page on what a recursive step hides](../zero-knowledge/proof-cycle-node-hiding.md) draws the masters, and shows neither them nor the jobs. It has one signer per account, a fresh $r$ for each step, and a trapdoor constant drawn at random. It leaves out shared viewing keys, outside services, note delivery, rollbacks, clones, lost files and delegation. Theorem 2 holds in it too, since an attacker in $\mathcal{H}$ can draw the masters and ignore what it should not see.

Theorem 1 is not available in $\mathcal{H}^{\circ}$, so we assume instead that the attacker cannot put honest values into versions of its own. Its moves name the blockchain on which a wallet is to act. A *splice* is a version on that blockchain that copies no earlier release (apart from the anchor, $u$ and the key proof), yet publishes, as one of an action's two values or as its commitment to change, a word that an honest wallet derived from a secret and has shown.

**(Y)** In $\mathcal{H}^{\circ}$, a blockchain holds a splice at the moment that it is named with probability at most $\varepsilon_Y$.

**Corollary 1 (privacy).** (a) Under the hypotheses of Theorem 2, for two worlds of unseen plans, the advantage in telling them apart in $\mathcal{H}$ is at most that in $\mathcal{H}^{\circ}$ plus $2\Delta$, where the counts in $\Delta$ bound both worlds.

(b) (Sketch.) Take the game above, without one-plan accounts. Assume (F′), (Z), (S), (C) and (D), here and in $\Delta$, for every trapdoor constant and whether or not a step uses the trapdoor. Assume that page's facts (M1) to (M3) for these wallets: their verdicts on notes can be read from the releases, their keys can be hopped, and the two worlds' last games are equal. Assume (Y). Then the bound of that page's Theorem 13 holds in $\mathcal{H}^{\circ}$, with $\kappa_E$ in place of its $\mathsf{prf}+\mathsf{col}$. Its term $`\varepsilon^{*}`$ is $\varepsilon_Y$, and its $`P_{\mathrm{stop}}`$, the probability that an honest prover or signer fails, is taken in $\mathcal{H}^{\circ}$. Its $\varepsilon$ counts the attempts in all last links.

*Proof of (a).* Apply Theorem 2 in each world. ∎

*Proof sketch of (b).* Follow the proof of Theorem 13. Neither that page's versions nor the wallets' verdicts read $u$ or key proofs, so a copy under a second $u$ does not affect (Y). Each txid has one name, since the game has one signer per account and no lost files, and the host saves what rides. So the reduction can draw one dummy for each $f$, and simulate the last link on its root over the empty input, repeating where the cache would. ∎

Theorem 2 and part (a) also hold for quantum attackers whose moves are classical, if all their terms, $\beta$ among them, are taken against such attackers. This follows by the [one-run lift](../../12-quantum-proofs.md): the hops and the reduction to (I) run the attacker once, only the game calls keyed functions, collisions are among the game's own calls, and the swap is statistical. Our evidence for (I), Proposition 3(c), covers only classical attackers. Corollary 2 of [hash-based key blinding](../keys/hash-key-blinding.md) has a quantum bound for another compiler, if each $\omega$ serves one choice of $d$ and $o$, which (I) does not ask.

The sketch of (b) is classical. Its facts come from [a ledger](../systems/hash-signature-ledger.md) with no thresholds and no theorem for this signer. Theorems 12 and 13 of [the recursive pruned ledger](../systems/recursive-pruned-ledger.md) and Theorem 14 of [its supplement](../systems/recursive-pruned-ledger-privacy.md) cover both, with ideal proofs and key proofs, and it is open whether (b) holds for [their games](../zero-knowledge/recursive-privacy-liveness.md). For the real hash, the ledger's privacy also remains open with shared accounts, opened plans, early value jobs, an $r$ that repeats under another known $w$, a fixed trapdoor constant, timing or faults.

### What a leak gives away

| Whoever holds | Gains |
|-|-|
| A reply | The txid, and whether the reply rode, which marks a single device |
| A request | The txid and the threshold, which shows whether the account is single or shared. For a shared account, all the payment's openings and the viewing key. For a single one, all the openings but $\eta$ |
| A link job | All the openings, the quorum and the txid, even of a declined payment. One step reissues an approved payment under another $u$ |
| The plan file and $y$ | The kind of account, and whose key proof rode, at any later time |
| $a$ and $\alpha$, from guessable or faulted masks | The key, for good, and every recorded payment that was made with such masks. Given (N), no object that was seen can be moved to another txid. With a plan file too, an early link can be spent, even if the user declined it |
| $t'$ keys and one link job, plan or request (with $\eta$, if the request lacks it) | Those groups under any txid, and so their funds |

A malicious device needs no leak, since it can hide its seed in the key proofs that ride. A wary user closes that channel by inlining them on their own host.

## 6. Flows and costs

**The wallet.** These times are sums of steps in [the prototype](../../code/signing/signer-proof-payments/prototype/), for newly received notes. They are medians on one core of a Xeon 8488C. The baseline is timed in the same runs, which were up to 15% faster than those on [the page on timings](../systems/build-timings.md). The counts of steps hold for up to 16 groups in the baseline and 32 here.

| | Baseline | Single device | Other accounts |
|-|-|-|-|
| Proving before approval | 0.28 s | 0.62 s | 0.28 s |
| Proving after approval | 0.29 s | none | 0.30 s per link, and 1 ms for the dummy |
| Steps after the last approval, with earlier ones proved | 1 | 0 | 1 |
| The same, if all approvals arrive at once | up to 16 (computed) | 0 | up to 4 |

The single device's zero needs its early link to survive. A restart costs a new link, and a moved anchor a lift. A new fee costs value steps, as in the baseline, and a link. In both designs a lost reply costs one approval, a member who drops out voids nothing, and expiry calls for a new plan.

**The network.** Block provers have more to do, since every ten key proofs take a step of the merger. Here is [their time per payment](../../code/signing/signer-proof-payments/prototype/times.out), in milliseconds. In both designs, blocks of ten payments or more in this table go through the wide circuits, which verify many objects at once.

| Payments in the block | 1 | 10 | 75 | 910 |
|-|-|-|-|-|
| Baseline | 544 | 182 | 48 | 22.1 |
| With key proofs | 1,222 | 297 | 87 | 59.2 |

The last column is only a benchmark, because relays cap a list at 500 groups. A pairwise merge takes 0.6 s for two lists, and 1.2 s if a riding payment takes part, against the baseline's 0.6 s. One step moves at most 896 words of a list, and a payment now takes two, so lists that interleave over more than 448 payments need further steps. Admitting a payment to the mempool takes 9 ms, against 7. Validators keep 92 kB per payment for as long as a reorganization could undo it.

Relaying needs three more rules on this ledger, which the prototype, having no network, does not implement. A payment is announced without its $u$, since one payment can be reissued under many. Lists are cut by the payments' words. And relays and block provers refuse the merger's objects from strangers, who could list one key proof in each and so multiply the block prover's steps.

**The device.** Both signers run inside [one wallet firmware](../../code/shared/device-shell/), on an emulated Cortex-M4 with 16,384 bytes of RAM before drivers, and with the screen and port modeled. It makes all its checks on the device, for payments of up to 94 inputs or 14 payees. The cycles are for a whole approval of the reference payment, self-tests included.

| | Cycles | RAM while signing | Flash | Reply |
|-|-|-|-|-|
| [Baseline](../../code/signing/recursive-hash-signer/device_wallet.out), two passes | 317 million | 6.3 kB | 74 kB | 29.4 kB |
| [With key proofs](../../code/keys/hash-key-blinding/device/) | 94 million | 16 kB | 96 kB | 11.6 kB |

The baseline signs twice and compares, as a guard against faults, though [whether it refuses](../../code/signing/recursive-hash-signer/device_faults.out) can still give away the seed. The form of our signer that does the same takes 138 million cycles. It needs 16.2 kB while signing but 16.7 kB in its self-test, so it does not fit this device.

The checks need such a guard too. If they run once, [one skipped instruction](../../code/shared/device-shell/skips.out) gets 8 of 10 kinds of refused payment displayed and signed, or a refused enrollment accepted, which allows a theft. Running them twice stops these cases, though a skip can still hide a payee from the screen, or show or send part of a spending secret. The firmware also takes unlocking and approval as two presses of one button. A device must make them different gestures, or a double press can approve an unread screen.

Accounts must also be ready for this signer from the start. A seat whose $y$ was not derived as in Section 2 counts as corrupt, and if key proofs are sound, an honest device cannot sign for it.

## 7. Variants and what they lose

- *Two key proofs per group*, with dummies made by the host, as sketched in Section 8 of [hash-based key blinding](../keys/hash-key-blinding.md). This takes 23 kB per group, and the signers must be chosen before txid is. If the dummies are made only after the reply, either order is lost.
- *A fresh blinder for each request*, with shared accounts riding too. This needs kept state, and a $u$ that changes between versions marks a shared account.
- *Links stored on disk*, so that an early link survives a restart. A restored disk can then mark a single device within two versions, whether dummies are fixed or drawn afresh.
- *A link that does not wait for txid*, selected by a hidden bit. It needs another key proof, with an assumption of its own, and payouts can be moved once a key leaks.

## 8. Evidence and related work

### Tests

For (F), [a prover that we forced to cheat](../../code/signing/signer-proof-payments/prototype/cheats.out) broke each rule of the link and each kind of test in Chk. It was refused in all 194 attempts, and each attempt passed on circuits laid out without that rule. Two [finite models of the link](../../code/signing/signer-proof-payments/) find no theft under its rules, and find one under each rule that we weakened. (Dropping the rule on ranges matters only if devices sign parts of a payment.) [The link's relation in Lean](../../lean/signing/signer-proof-payments/RecursiveNode/Blake3FlowTests.lean), evaluated on real BLAKE3, accepts honest flows and refuses each attempted theft by the check that is meant for it. For (F′), we tested what idle slots hold, and Lean proves that the link's rules, run on values, accept any quorum (`flow_full`).

### Three games that are lost

Appendix B of [the recursive design's specification](../systems/recursive-design-specification.md) has formal games for a ledger, separate from those of Sections 4 and 5. We sketch why this signer loses three of them. The baseline loses the first two as well.

- *Order.* The game lets only a bare signature follow the approval, and asks that its statement follow from the device's request alone. The statement holds $u=h(\alpha,y)$, and our request does not give away $y$.
- *Full delegation* asks that a prover make every step from a job that shows no more than the plan, the signatures and the keys for proving. The link needs $u$, which is derived from the account key, and so from the viewing key.
- *Aggregation* lets a merge show at most 16 words beyond the payments' bodies. Each $u$ lies outside its body, so 16 payments and their anchor make one word too many.

### Lean

[The Lean](../../lean/signing/signer-proof-payments/) has two halves, both for classical attackers.

**From blocks to the ledger.** The first half works with the real hashes, which are BLAKE3, SHA-256 for the transparent pool and twelve-round Keccak for notes' histories. It starts from raw blocks that its validator accepts, and proves supply integrity with no assumption on key proofs (`uRows_sup`). It also proves that each spent honest note has $\max(1,t)$ seats with an accepted key proof, each of which comes from a leaked key, an approval or a forgery (`recU_chainO`). Both hold unless the hash calls that they list contain a collision, or a preimage of 0 or of the trapdoor's constant. For most calls the statement names the program that finds the break. For three kinds it says only that the break lies among the listed values.

These theorems take as given the tables behind each accepted proof. They assume that the hash calls in proofs of notes' histories, including those made by outside services, avoid certain events that would be rare for an ideal hash. The ledger's rules bound the number of lookups in a note's history, and the conclusions hold for every large enough bound, since caches let a history grow past any one step. Issuance is constant, and the signer never changes. The second theorem reads the tables from a list of real hash calls that it assumes free of collisions. It speaks only of listed keys, and assumes that all their requests are listed and that unleaked devices sign only after an approval.

The last hypothesis is a mechanical check of the consensus parameters and the 15 circuits. One of its tests compares the hash constants in the key proof's program, which are those of our test network, with those that the parameters give; hence both theorems are limited to that network. On this network, Lean proves the part on the parameters (`uTab_test`), together with the baseline's caps of 32 proved lists in a block and 4,095 groups in a list (`caps_test`). The part on the circuits [passes](../../code/signing/signer-proof-payments/prototype/checks.out) when it is run as compiled code. It looks for the constraints that the theorems need, so circuits that nothing satisfies would pass it too. Run the same way, the validator accepts a chain of 106 blocks from our prototype, with real proofs for single and shared accounts but no proof of history. These runs test the prototype against the Lean, and do not prove that the two agree.

The conclusions do exclude something. Barring a break, they fail on every chain that spends a listed note with too few key proofs, or whose pool holds less than a listed unspent note. On one such theft, which carries no proofs, the kernel evaluates the real hashes and finds no break among the calls of the chain and of the account (`theft_refused`). But no chain with a payment is shown to meet all the hypotheses together, because nothing checks the tables or the logs of a real chain.

**Key proofs with an ideal hash.** The second half treats the key proof's hash calls as a random function, and keys and mask secrets as uniform. Its models of the signer and of Ver, run as compiled code, [reproduce](../../code/shared/key-proof/lean.out) 13 key proofs of our prototype. An attacker may call the function, request key proofs and leak devices. Suppose that Ver or a slot of Chk, whose calls count as the attacker's own, accepts its key proof under a blinding of the key of an unleaked device, on a message that the device was never asked to sign. Then the log of calls decodes to a collision of $h$, which stays the real BLAKE3, with the device's own opening, except with a probability whose leading terms are

```math
\frac{15\,Q}{2^{132}}+\frac{1.5\,Q^2}{2^{256}}.
```

The statement above is `forgery_pin`, for our format on the test network; the kernel itself runs the format check. It depends on `step_F`, which has the same bound and additionally covers any accepted key proof that fails to decode to an opening of its $u$. $Q$ is the number of the attacker's calls plus $2^{21}$ for each request of a key proof, and the bound becomes 1/2 at roughly $Q=2^{126}$. Every device contributes roughly $15Q/2^{256}$ more. The factor of 15 comes from a union bound over Ver together with the 14 slots of the merger and the link.

The decoder is defined by choice among the codewords that fit the logged columns, and nothing bounds its running time. On a run that the signer completes, with a log free of collisions, it returns the signer's own $a$ and $\alpha$ (`released_own`). The game can therefore be lost. One request plus $2^{21}$ queries almost surely wins it against a signer that includes its key in every reply (`leaky_loses`). If leaked devices were not exempt, a leak by itself would win it against any signer (`leak_forges`). Further theorems simulate key proofs from $(f,u)$ only, with no bound on linking the values $u$, and bound the refusals of a device. The folder's README lists them, together with the theorems on versions in the mempool and on the link's completeness.

### Related work

The rerandomized spend key comes from Zcash's Sapling and Orchard, and key proofs follow [Bellebaum](https://eprint.iacr.org/2025/1193). Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), already has the shape of our inlined mode: authority is shown inside the proof, and a fresh key's signature rides beside it, with each input tied to that key. In Zexe, [Bowe et al.](https://eprint.iacr.org/2018/962) link randomized keys by a delegated proof, with thresholds, and approval follows proving. [Chen et al.](https://eprint.iacr.org/2024/650) split a hash-based attestation between a device and its host, much as we split the key proof from the link. [Katz](https://eprint.iacr.org/2009/220) signs, as we do, by proving knowledge of a long preimage of a short key.

[Eaton, Stebila and Stracovsky](https://eprint.iacr.org/2021/963) and [Balumuri, Eaton and Lamontagne](https://eprint.iacr.org/2024/945) blind post-quantum keys. The first paper outlines a blinded Picnic. It reduces unlinkability to signing by programming the oracle and to the independence of blinded keys, which are the two main steps in our proof of Proposition 3(c). The second paper proves its results for quantum queries. In the second EPID scheme of [Boneh, Eskandarian and Fisch](https://eprint.iacr.org/2018/261), a proof from symmetric primitives hides the signer's leaf in a Merkle tree of members, as our link hides a seat.

[Chase et al.](https://eprint.iacr.org/2017/279) use proofs as signatures, [Zhang et al.](https://eprint.iacr.org/2024/868) and [Feneuil and Rivain](https://eprint.iacr.org/2025/061) design such signatures to be verified inside other proofs, and [Daix-Moreux and Zhang](https://eprint.iacr.org/2026/634) have an aggregator fold its users' proofs. [Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048) and [Goldberg et al.](https://eprint.iacr.org/2026/474) check an account's signatures inside a proof, and [Boneh and Komlo](https://eprint.iacr.org/2022/1636) hide a quorum. One signature serves a whole payment in [Jivanyan and Feickert](https://eprint.iacr.org/2021/1173)'s Lelantus Spark and, under recursion, in [Nick, Eagen and Linus](https://eprint.iacr.org/2025/068)'s Shielded CSV.

[Abdolmaleki, Campanelli, Dao and Khoshakhlagh](https://eprint.iacr.org/2025/2037) study a relative of (X) for recursive proofs, and [Aardal et al.](https://eprint.iacr.org/2024/311) and [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) do so for aggregated signatures. Lemma 11 and Theorem 9 of [the recursive pruned ledger](../systems/recursive-pruned-ledger.md) make the argument of Theorem 1 with the witnesses taken as given.
