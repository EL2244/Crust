# Joint payments with session memory only

[Tachyon](../../01-tachyon.md) balances a transaction by adding Pedersen commitments to its values. That works for any number of payers, each of whom proves only their own part. Hashes do not add. Can several payers still share a transaction and prove separately?

They will have to talk to each other, and that raises a second question. Wallets crash, are restored from backups and run in two copies, and a protocol that is rolled back may use a one-time secret twice. We would like a joint payment to [need memory for one session only](../../goals.md#r47), and to stay safe when that memory is lost, cloned or replayed.

This page builds such a protocol on [the cell design](../systems/cell-design.md), which makes every transaction out of identical units called cells. Salted hashes carry the running balance from one payer's cells to the next. The payers exchange three rounds of messages, or *flows*, and a fourth if they want to mask what each contributes. Given the witnesses behind the proofs, we show that no replay of these messages creates value or costs a payer more than they approved, and we say what a replay can reveal. A session cannot stop a user from approving the same debt again after the first approval has been forgotten. For that we turn to a log, or to an identifier in the payee's request.

## The idea

### A running sum in place of commitments

A *cell* has two *actions*, each of which spends one note and makes one. Every cell has its own proof. A running sum passes through the cells in order, and each cell adds its inputs to it and subtracts its outputs. The transaction balances if the sum ends where it began.

Between two cells the sum is hidden in a *link*, a salted hash that is published with the transaction. One cell proves that the link holds the sum as it leaves, and the next proves that the same link holds the sum as it arrives. The two provers need to share the opening of the link, but none of their notes or keys. So we give each payer whole cells.

Say that Alice and Bob each have a bill to pay, and want to split a fee of 2.

| Cell | Spends | Pays | Change | Net |
|-|-|-|-|-|
| Alice's | 10 | 6 | 5 | $-1$ |
| Bob's | 8 | 3 | 4 | $+1$ |

A payer's *net* is their inputs less their outputs. The sum starts at a public constant, is 1 lower in the link, and returns to the constant after Bob's cell. Consensus takes the whole fee out of the transaction's first output, which is Alice's change. That leaves her 3, so each has paid a bill and half of the fee.

Both of them know what the link holds, but it holds only Bob's share of the fee. This is *open mode*: the nets are agreed in advance, and as long as each payer funds their own payees, the nets say nothing about the payments.

### Masking the nets

When several payers fund one output, their nets are their contributions, and they may want to hide them. Two payers cannot hide them from each other, since the nets sum to zero. Three can hope to, but not along a path: Bob, in the middle, opens the link from Alice and reads her net.

So in *blind mode* we close the path into a ring, with a link from the third payer, Carol, back to Alice. Now every two payers share a link. Each pair agrees on a random 64-bit *mask*, which one of them subtracts from their net and the other adds, as in the secure aggregation of [Bonawitz et al.](https://eprint.iacr.org/2017/281) Those authors name Chaum's DC-nets and the work of Ács and Castelluccia as earlier uses of such masks. The ValueShuffle of [Ruffing and Moreno-Sanchez](https://eprint.iacr.org/2017/238) uses them inside a joint payment, to sum the randomness of the payers' commitments.

Our three payers exchange their masked nets, which still sum to zero, and from these each can work out what their own two links must hold. Carol knows every mask but the one between Alice and Bob. She can compute the sum of their nets, which she knew already, but the masked nets tell her nothing about the split.

Two payers can run blind mode too, on the unchanged path. There it hides their nets only from whoever carries their messages.

### Surviving replay

Suppose that Alice and Bob change their minds, so that Alice gives 5 more and Bob 5 less, and they start again. Carol now has two sessions with each of them. If Bob's wallet can be made to resume the old one, a naive protocol lets her run it against Alice's new one. The sum of those two nets is off by 5, and she has learned the edit.

The usual defense is to mark a session as used, but a rollback erases the mark. We instead make it harmless to ask again. A session is a record that is written once, and every later step is a deterministic function of that record and the step's inputs. The same question always gets the same answer. This is the setting of the resettable zero knowledge of [Canetti, Goldreich, Goldwasser and Micali](https://eprint.iacr.org/1999/022), which Goyal and Sahai extended to multiparty computation. We borrow its usual tool, as in [Nilges](https://eprint.iacr.org/2016/1009), which is to draw a party's randomness as a PRF of the messages that it received. Three rules limit what a different question can get.

1. **A payer's nonce is bound to its plan.** The *plan* is the payer's part laid out in full, with its inputs and outputs. The nonce that opens the session is a PRF of the plan, so a changed plan has a new nonce even if the wallet's randomness repeats.
2. **Everything else is derived from all the nonces.** The randomness in a payer's cells and masks comes from its own secret together with everyone's nonce. Alice's new session and Bob's old one therefore make a third transaction, with new cells and new masks.
3. **No masked net, link or proof leaves before the payer has signed.** We call this check the *gate*. Carol gets the sum for her third transaction only if Alice and Bob both approve it.

## What it gives and what it costs

Each payer, or *party*, has a *device*, which holds the seed and signs when its user approves, and a *host*, the computer that reads the chain, runs the session and proves. Four results hold under any replay, mixing or rollback of session messages.

- **Funds are safe, even from the hosts** (Theorems 1 and 2). No value is created. For each approval an honest account loses at most what the screen showed, once, and by the deadline shown. These theorems are *given witnesses*: they take the witness of each accepted proof as handed over.
- **The session reveals little beyond the cells** (Theorem 9). A fixed coalition of co-payers that also runs the network learns the agreed layout, the cells, the *transparent data* (any of Zcash's public coins that move), the openings that it is shown, which steps succeed and which calls repeat. In blind mode it also learns the sum of the honest nets, for each combination of sessions that their owners signed for. The cells count as leakage here. That the nets stay hidden therefore also rests on [the privacy of the cells](../zero-knowledge/cell-privacy-theorem.md), and we only sketch how the two theorems compose.
- **A joint payment has no shape of its own** (Theorems 10 and 11). The shape of a mined transaction depends only on the number of cells, the transparent data and the *anchor*, the block at which the proofs read the tree of notes. There is, though, at least one cell for each party. With honest parties and private channels, an edit by anyone redraws every cell, and the links and proofs add only a pattern of repeats to what the cells show.
- **A payee can ask to be paid only once** (Theorem 14). If the payee's request has an identifier, and the user approves it by the code derived from that identifier, then each account pays it at most once within one note format. This option needs no log. It too is given witnesses, and it leaks a little more.

Balance is cheap. It takes one 32-byte link between consecutive cells, which the cell design has already, against Tachyon's 32 bytes per action and 64-byte signature. Two payers with a cell each make a transaction of 3,170 to 4,770 bytes without its proofs, depending on the ML-KEM set that encrypts the notes. That is 14 bytes more than paying apart, transaction headers aside. Each cell's proof has about 59 kB and takes under 0.1 s to make ([Costs](#costs)).

| | Open mode | Blind mode |
|-|-|-|
| Parties | Up to one per cell | Two on the path, three on the ring, and up to seven in some layouts with more links |
| Flows | Three | Four, and the users compare a code |
| Sent by a one-cell party before the last flow | 128 bytes | 1.7–4.9 kB with two or three parties, by ML-KEM set |
| Change to the circuit and consensus | None | None for two parties; beyond that, a new graph of links for every transaction |

The protocol has limits. Signing comes before proving, so we lose [signing and proving in either order](../../goals.md#r6), and any edit makes every party approve again. The last party to send its proofs can publish or withhold the transaction for 47 to 54 blocks, or longer if its peers prove again. An abort assigns no blame. After a retry or a second approval, the mempool may see which cells belong together. The privacy theorems do not cover parties that are corrupted later, whose session memory is read, or that delegate their proving. And a user who approves twice can *pay twice*, settling one debt with two valid payments. We give a retry rule against that, and prove it, given witnesses, for one honest host that alone proves its cells, whose log is complete, whose accounts are honest and give every approval through it, and whose plans each spend a real or transparent input. The proof covers requests that share a payee's address or the text that names a deal, unless the user chooses to pay again (Proposition 3).

## Notation and assumptions

We use three kinds of hash, and sizes throughout are those of [profile P1](../../conventions.md#security-bounds), with 256-bit digests and keys.

- $H_x$ is a hash that the circuit evaluates. There is one for each domain $x$, on inputs of fixed length.
- $G(\mathsf{tag};\cdot)$ is a hash that no circuit evaluates. Block hashes, transaction digests and the codes on a screen are instances. A block's hash covers the previous block's hash, the block's transactions as whole versions (defined below) and its newly minted notes, so it fixes the chain up to that block.
- $F(\eta;\mathsf{tag},\cdot)$ is a function with key $\eta$. Its output is cut or stretched to the length stated, or is 256 bits.

All inputs are encoded injectively, and every tag names the network. A *collision* is a pair of different evaluations of these functions whose first 256 output bits agree, even across domains or functions. For $F$, key and input count together, and only outputs of at least 256 bits count.

Our bounds are sums of the following errors. Each is a multi-instance advantage at the resources of the game, and we leave them as parameters.

- $`\varepsilon_{cr}`$ is the probability of finding a collision.
- $`\varepsilon_{prf}`$ is the advantage in telling $F$ under independent uniform keys from independent random functions.
- $`\varepsilon_{salt}`$ is the advantage in telling the links $`H_{\mathrm{lk}}(\theta\Vert e)`$ and $`H_{\mathrm{ch}}(\theta\Vert e)`$ from uniform strings, when each uniform 256-bit salt $\theta$ is used with one chosen $e$.
- $`\varepsilon_{euf}`$ is the probability of forging a signature on a new message under an unleaked key. $\varepsilon_X$ is the same for the keys of transparent inputs.
- $`\varepsilon_{dae}`$ is the advantage against deterministic authenticated encryption, for which we use the SIV mode of [Rogaway and Shrimpton](https://eprint.iacr.org/2006/221). Under uniform keys, ciphertexts should look uniform, and every string that encryption did not return should be refused.

**Signing keys.** Keys may leak at any time, a leaked seed leaks all its keys, and a key counts as unleaked if it has not leaked when the game ends. Both $`\varepsilon_{euf}`$ and $\varepsilon_X$ are for keys derived from seeds, and the attacker may hold other values that a seed derives, such as $Z$ and the hedge key (defined below). A generic reduction to one independent key guesses the key and replaces all that its seed derives by a random function. It gives the number of keys times the sum of the two advantages. For spend keys, Lemma V of [the cell design's bounds](../systems/cell-transfer-bounds.md) passes to independent keys without that factor. It takes the derivations as random oracles, and adds the cost of a search for any one seed. [The cell design](../systems/cell-design.md) (A.4) states its signature's security for $2^{30}$ keys with $2^{64}$ signing runs each, under adaptive corruption.

**Proofs.** The prover $\mathrm{Prove}(x,w;\xi)$ is deterministic given its randomness $\xi$, and its output verifies when $w$ is a valid witness for $x$. A host computes $\xi$ from a 32-byte seed and $(\mathrm{bd},x,w)$, where $\mathrm{bd}$ is a digest of the list of circuits and of the prover's build. $`\varepsilon_{coin}`$ is the advantage in telling this randomness from uniform, when each uniform seed meets one $(\mathrm{bd},x,w)$.

Proofs are simulated with a *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). A second branch of the circuit accepts a hash preimage $`w^{*}`$ of a fixed value as a witness for every statement. That value is a public constant, so nobody generates a secret, but whoever found a preimage could forge proofs. $`\varepsilon_{wi}`$ is the advantage in telling $\mathrm{Prove}(x,w;\xi)$ from $`\mathrm{Prove}(x,w^{*};\xi)`$, for uniform $\xi$ and a chosen valid pair $(x,w)$. We assume that $`w^{*}`$ exists, and that $`\mathrm{Prove}(x,w^{*};\xi)`$ has the same distribution for all builds. Both $`\varepsilon_{wi}`$ and $`\varepsilon_{salt}`$ are taken against attackers who hold $`w^{*}`$, so they are non-uniform.

**The session KEM.** Blind mode agrees on its masks with a KEM, which we cost as ML-KEM. Its key pairs are $(\mathrm{ek},\mathrm{dk})$. Let there be $n_s$ honest keys and at most $c_e$ encapsulations to each, and put $N_e=n_sc_e$.

- $`\varepsilon_{cca}`$ is the IND-CCA advantage with all these keys and challenges. It is at most $N_e$ times the advantage with one of each.
- $\delta$ is the probability that decapsulation fails, over the key and the randomness.
- $\mu$ bounds the probability that key generation outputs a given public key, and that encapsulation to an honestly generated key outputs a given ciphertext. If the second bound holds only on average over keys, one term $Q^2\mu$ in Theorem 9 becomes $N_eQ\mu$, where $Q$ bounds the number of fields in all the calls and answers of that theorem's game.

**What is assumed.** The session itself makes standard assumptions: $`\varepsilon_{prf}`$ and $`\varepsilon_{cr}`$ for cSHAKE256 and BLAKE2b, $`\varepsilon_{dae}`$, and $`\varepsilon_{cca}`$, whose published proofs are in the random-oracle model. The others come with the cell design, and are not standard. We use that design's *keyed-data mode*, which saves hash calls by putting data in BLAKE3's key input. So we need collision resistance of the compression function in that mode, and $`\varepsilon_{salt}`$ for a secret that sits in the message block. We also inherit the trapdoor, $`\varepsilon_{wi}`$ for a Fiat–Shamir proof, the design's hash-based signature and, where there is transparent data, its assumption on the transparent layer, of which $\varepsilon_X$ is one clause ([the cell design](../systems/cell-design.md), Appendix A.6).

**Quantum attackers.** No proof on this page treats a hash as an oracle or reruns the adversary. By [the one-run lift](../../12-quantum-proofs.md), the bounds therefore hold against quantum attackers who exchange classical messages, when every error is taken against such attackers. Only the challenger evaluates a function under a hidden key, so the assumptions need only classical queries to their keyed oracles. Each reduction runs the adversary once, does the challenger's work beside it, proofs included, and fills its random functions lazily, with one table entry per evaluation. An error whose own proof uses a random oracle, such as $`\varepsilon_{cca}`$ or $`\varepsilon_{euf}`$, needs the quantum form of that proof, and keeps its loss. [Costs](#costs) puts numbers on the errors.

## The cell format

This section restates as much of [the cell design](../systems/cell-design.md) as the proofs use, in the keyed-data mode of its Appendix A.12. Two things are new here: the rings of links, and a rule of the device (our D5) that shows a user an output in someone else's cell.

### Accounts and notes

An account $Z$ lists a threshold $t$ and $n_Z$ members, where $1\le t\le n_Z\le 15$. The members have distinct key digests $`\mathrm{ak}_i`$. The account's *policy* is $`\mathrm{pol}=H_{\mathrm{pol}}(\mathrm{alg},t,\mathrm{kr})`$, where $\mathrm{alg}$ names the signature scheme and $\mathrm{kr}$ is the root of a tree of depth 4.

Leaf $`i<n_Z`$ of that tree is $`H_{\mathrm{pl}}(\mathrm{ak}_i,\mathrm{uw}_i)`$. Here $`\mathrm{uw}_i`$, also listed in $Z$, is the member's *upgrade word*, a field reserved for a later change of signature scheme. The other leaves are in the domain $\mathrm{plf}$. One of them contains a digest of $Z$, so the policy fixes the account.

The nullifier key $\mathrm{nk}$, the change key $\mathrm{chg}$ and the outgoing key $\mathrm{ovk}$ are functions of $Z$, and the owner value is $`\mathrm{ow}=H_{\mathrm{ow}}(\mathrm{nk},\mathrm{pol})`$. A screen identifies the account by its *banner*, a digest of $Z$. An account is *honest* if fewer than $t$ of its member keys have leaked, where a key that the adversary made counts as leaked.

A host also has a *hedge key*, which protects it against bad randomness. This key is derived from the seed and is no part of $Z$. We model it as uniform, and use it only to start a session. Where it is the key that hides a session's secret, the derivation adds a PRF term to Lemma 7, and so to $`\varepsilon_{hid}`$ and $\varepsilon_N$ in Theorem 9. That term has the seed as key, covers all that the seed derives, and needs a seed that never leaks. The cell design's algorithms for a single payer hash their hedge key in a random oracle, so a wallet that runs both needs either that model or a second derived key.

A note has a value $v$, a predecessor $\rho$, randomness $\mathrm{rcm}$, and a key $\mathrm{pk}$ that hides its owner behind a blinding value $\mathrm{bl}$. From these come its commitment $\mathrm{cm}$, its leaf $\ell$ in the note tree, and the *nullifier* $\mathrm{nf}$ that is published when it is spent:

```math
\mathrm{pk}=H_{\mathrm{pk}}(\mathrm{ow},\mathrm{bl}),\qquad \mathrm{cm}=H_{\mathrm{cm}}(v,\rho,\mathrm{rcm},\mathrm{pk}),
```

```math
\ell=H_{\mathrm{leaf}}(\mathrm{cm},\mathrm{mode},\mathrm{amt},w_2,w_3),\qquad \mathrm{nf}=H_{\mathrm{nf}}(\mathrm{nk},\mathrm{rcm},\ell,\mathrm{bl}).
```

Consensus computes the leaves, and this is how it charges the fee $\varphi$. The output of action $a$ gets mode 0 and $w_2=w_3=0$. Its field $\mathrm{amt}$ is $\varphi$ if $a=0$ and is 0 otherwise, and the note is worth $v-\mathrm{amt}$. A *mint*, an output of a coinbase, gets mode 1, its public value as $\mathrm{amt}$, and its height and rank in the block as $(w_2,w_3)$. An *opening* is a tuple of all these fields, from which rule S1 below computes the policy, the leaf, the nullifier and the note's worth $\mathrm{val}$.

### Transactions

A transaction has $m\le 2^{11}$ cells, and action $a=2i+j$ is action $`j\in\{0,1\}`$ of cell $i$. A cell holds nullifiers $`\mathrm{nf}_0,\mathrm{nf}_1`$, commitments $`\mathrm{cm}_0,\mathrm{cm}_1`$ and a 24-byte nonce $N$. It also holds an *envelope*, from which the new notes are recovered: two 8-byte headers $`\mathrm{hdr}_j`$, one ciphertext $c$ of fixed length, the sender's 48-byte record $\mathrm{out}$ and a 528-byte memo $\mathrm{mem}$. Three digests together cover all of a cell's fields.

The transparent data $X$ lists the transparent inputs with their amounts, the transparent outputs, a lock time and an expiry height. The *body* is the cells together with $X$. The *sighash* $\mathrm{sh}$ and the transaction id are hashes of $m$, all the cell digests in order, $X$, and the id of the *branch*, the set of consensus rules in force. Every signature in $X$ covers the same data.

Outside the sighash lies the *mutable section*: the anchor height $h$, a 16-byte salt $s$ and the 32-byte links. A *version* is a body with a mutable section, so one approved body can be proved again as a new version. Validators compute the net outflow $\mathrm{pub}$ from $X$, and the fee $\varphi$ from $m$, $X$ and the chain up to $h$.

### Envelopes

What matters about the envelope is that it is deterministic, so that a device can recompute it and know what a payee will receive.

An address is a pair $(\mathrm{pk},\mathrm{ab})$, where $\mathrm{ab}$ holds a diversifier $d$ and an encryption key. Its fingerprint is $\mathrm{fp}=G(\mathsf{au};\mathrm{pk},\mathrm{ab})$, and its short form $\mathrm{adr}$ is $\mathrm{pk}$ with the first 16 bytes of $\mathrm{fp}$. The address string carries these 16 bytes too. It is *payable* if they check, and if the branch lists its network, address format and encryption scheme.

Action $a$ has the label $`\mathrm{ad}=G(\mathsf{ad};\mathrm{nf}_a,N,j)`$. Its output is made from a note key $\mathrm{kn}$, with $`\rho=\mathrm{nf}_a`$ and $\mathrm{rcm}=F(\mathrm{kn};\mathsf{rcm},\mathrm{pk},v,\rho)$. The header masks $v$ under $\mathrm{kn}$, and at $j=1$ the memo holds a text encrypted under $\mathrm{kn}$. There are two types of output.

- An *own* output returns value to the account. It has $\mathrm{kn}=F(\mathrm{chg};\mathsf{note},\mathrm{ad})$ and $\mathrm{bl}=F(\mathrm{kn};\mathsf{bl},\mathrm{ow})$, and the fields that it does not use are filler.
- A *pay* output goes to an address, and can stand only at $j=1$. Its seed is $\mathrm{ms}=F(\mathrm{ovk};\mathsf{seed},\mathrm{ad},\mathrm{adr},\mathrm{fs})$, where $\mathrm{fs}=0$ if the payer wants a record of the payment. The ciphertext $c$ is a deterministic function of the address, $\mathrm{ms}$ and $\mathrm{ad}$, and $d$ can be recovered from $(\mathrm{ms},c,\mathrm{ad})$. The note key is $\mathrm{kn}=G(\mathsf{note};\mathrm{ms},\mathrm{ad},d,\mathrm{pk})$, and the record is $\mathrm{out}=\mathrm{adr}\oplus F(\mathrm{ovk};\mathsf{out},\mathrm{ad},\mathrm{cm},\mathrm{fs})$.

An action with nothing to spend takes a *dummy* input. This has mode 0, $v=\mathrm{amt}=w_2=w_3=0$ and $(\rho,\mathrm{rcm},\mathrm{bl})=F(\mathrm{chg};\mathsf{dum},\mathrm{ow},N,j)$.

A wallet that scans the chain finds its own outputs by the test Own, using $\mathrm{chg}$ and $\mathrm{ow}$, and its recorded payments by the test Out, using $\mathrm{ovk}$ and $\mathrm{fs}=0$. Each test rederives $\mathrm{kn}$, unmasks $v$, recomputes $\mathrm{cm}$ and requires $\mathrm{amt}\le v$.

### Link graphs

Links lie on the edges of a graph whose vertices are the cells. A branch fixes one kind of graph for all transactions.

- The *path*, which the cell design uses, has an edge $(1,i)$ from cell $i$ to cell $i+1$ for each $`i<m-1`$.
- The *ring with span* $`\gamma\in\{1,2,3\}`$ has an edge $(b,i)$ from cell $i$ to cell $i+b\bmod m$ for each $1\le b\le\gamma$. So that no two cells are joined twice, this edge is *active* only when $`2b<m`$, or when $2b=m$ and $`i<b`$. Span 1 is the plain ring.

Edges are ordered by $(b,i)$, and each active edge has one link. Edges with $b=1$ are *state edges*. Their links are $`H_{\mathrm{lk}}(\theta\Vert\mathrm{st})`$, for a salt $\theta$ and the state $\mathrm{st}$ defined next. On a ring the state edge $(1,m-1)$ is the *wrap*, and it is active when $m\ge 3$. Edges with $b>1$ are *chords*, which let more pairs of parties share a link. A chord's link is $`H_{\mathrm{ch}}(\theta\Vert f)`$, for a 64-bit word $f$.

### The cell relation

The state has a second job beside the running sum. An action checks only one signature, so an account with threshold $t$ spreads its signatures over $t$ actions, and the state counts them.

A signature applies to a *scope* $\mathrm{sc}=(\mathrm{lo},\mathrm{hi},D,\mathrm{cap})$, which gives a *range* of actions from $\mathrm{lo}$ to $\mathrm{hi}$, a deadline height $D$ and a cap on the fee. The signed message is $`\mathrm{msg}=H_{\mathrm{msg}}(\mathrm{sh},\mathrm{sc})`$. A range splits into *runs* of consecutive actions under one policy. The state is

```math
\mathrm{st}=(u,\mathrm{open},\mathrm{sc},\mathrm{pol},\mathrm{need},\mathrm{last}).
```

Here $u$ is the running sum, and the bit $\mathrm{open}$ says whether a range is under way. The current run has policy $\mathrm{pol}$ and still needs $\mathrm{need}$ signatures, and $\mathrm{last}$ keeps any member from counting twice. A state is *closed* if every field but $u$ is 0.

On the path, $u$ is an integer that must lie in $[0,2^{63})$ after every step, and its starting value is $u^{\circ}=2^{62}$. On a ring, $u$ is taken modulo $2^{64}$ and $u^{\circ}=0$.

The statement $x_i$ of cell $i$ holds $i,m,h,\varphi,\mathrm{pub},\mathrm{sh},s$, the root $\mathrm{root}(h)$ of the note tree, and the cell's nullifiers and commitments. It also has one slot for the link of each possible edge at the cell, which is zero if the edge is inactive. The circuit computes which edges are active from $(i,m)$, and range-checks all packed fields.

*Entry.* If the incoming state edge is active, its link opens to $\mathrm{st}$. Otherwise $\mathrm{st}$ is closed, with $u=u^{\circ}$. If $i=0$, the state must be closed, and $u:=u-\mathrm{pub}$. The following rules then apply to $a=2i$ and to $a=2i+1$.

- *S1 (input).* Recompute the input's policy $`\mathrm{pol}_a`$, with a listed $\mathrm{alg}$ and $1\le t_a\le 15$. Recompute $\mathrm{ow},\mathrm{pk},\mathrm{cm},\ell$ and the nullifier, which must be $`\mathrm{nf}_a`$, with $`v,\mathrm{amt}<2^{51}`$. In mode 0, $\mathrm{val}=v-\mathrm{amt}\ge 0$. In mode 1, $v=0$ and $\mathrm{val}=\mathrm{amt}$.
- *S2 (source).* Either $\mathrm{val}=0$, or $\ell$ has a path to $\mathrm{root}(h)$.
- *O (output).* $`\mathrm{cm}_a=H_{\mathrm{cm}}(v',\mathrm{nf}_a,\mathrm{rcm}',\mathrm{pk}')`$, with $`v'<2^{51}`$.
- *A1 (scope).* A witnessed bit $\mathrm{sw}$ says whether a run starts here. If $\mathrm{open}=0$, then $\mathrm{sw}=1$ and a new scope is witnessed, with $\mathrm{lo}=a$. Always $a\le\mathrm{hi}$ and $h+64\le D\le h+1216$. If $a=0$, then $\varphi\le\mathrm{cap}\le v'$.
- *A2 (run).* If $\mathrm{sw}=1$, require $\mathrm{need}=0$ and then set $`(\mathrm{pol},\mathrm{need},\mathrm{last}):=(\mathrm{pol}_a,t_a,0)`$. Otherwise require $`\mathrm{pol}_a=\mathrm{pol}`$.
- *A3 (signature).* The action's signature check is either idle, and checks a public filler signature, or active. An active check requires $\mathrm{need}>0$ and a signature on $\mathrm{msg}$ that verifies under the scheme of $`\mathrm{pol}_a`$. Its key must be at a leaf of $`\mathrm{kr}_a`$ in the domain $\mathrm{pl}$, whose index has $\mathrm{ix}+1>\mathrm{last}$. Then $\mathrm{last}:=\mathrm{ix}+1$ and $\mathrm{need}:=\mathrm{need}-1$.
- *A4 (close).* If $a=\mathrm{hi}$, require $\mathrm{need}=0$ and close the state. Otherwise $\mathrm{open}:=1$.
- *B (balance).* $u:=u+\mathrm{val}-v'$.

*Exit.* Open each active chord at the cell to its word $f$. Subtract $f$ from $u$ if the chord leaves the cell, and add it if the chord enters. If $i=m-1$, require $\mathrm{open}=0$. If the outgoing state edge is active, its link commits to $\mathrm{st}$. Otherwise require $u=u^{\circ}$.

### Consensus

A version in a block of height $T$ must meet five rules.

- *V1.* Fields have their fixed lengths, $\lvert\mathrm{pub}\rvert$ and $\varphi$ are below $2^{51}$, and $X$ meets the transparent rules ([the cell design](../systems/cell-design.md), A.6).
- *V2.* The anchor $h$ is a multiple of 8 in the same branch as $T$, and $T-64\le h\le T-11$.
- *V3.* Every cell has an accepted proof for the statement that the validator computes. Both ends of an edge read its link from one field of the transaction.
- *V4.* Each nullifier in turn must be absent from the nullifier set, and then enters it. The new leaves, and those of each block's mints, are appended in order to the note tree. This is a Merkle tree of fixed depth, whose inner nodes and empty positions are hashes in domains of their own.
- *V5.* The pool's balance starts at 0, with an empty tree. It rises by each mint and falls by $\mathrm{pub}+\varphi$ for each version.

Our statements are for validators that keep the whole nullifier set, and do not cover the cell design's pruning. On a chain with tip $T$, the *newest* anchor is the greatest multiple of 8 that is at most $T-10$. The *allowed* anchors are the newest and the one before it.

### The device

The device stores only the seed. Its host calls Approve with a transaction, a scope and *references* to the accounts that are spending: one shared account, or up to four single-key accounts of the seed. The device rebuilds each from its $Z$. The scope must cover whole cells, with $`\mathrm{hi}<2m`$, and must have $\mathrm{cap}=0$ unless $\mathrm{lo}=0$. The device then accounts for the value in its own range.

- *D1 (sighash).* Recompute $\mathrm{sh}$. Read every cell of the range whole and at its index, the other cells as digests, and $X$ in full.
- *D2 (inputs).* For every action $a$ in the range, recompute $`\mathrm{nf}_a`$ by S1 under some reference $`\mathrm{ref}_a`$, and add $\mathrm{val}$ to $`\mathrm{in}[\mathrm{ref}_a]`$. Only the dummy of $(N,j)$ may have $\mathrm{val}=0$. Every reference must occur.
- *D3 (outputs).* Output $a$ must be an own output, or a pay output to a payable address, under $`\mathrm{ref}_a`$. Recompute all its fields but the filler. Own values at or above a dust threshold count in $`\mathrm{kept}[\mathrm{ref}_a]`$. If $\mathrm{lo}=0$, output 0 must be own, and it counts as $v'-\mathrm{cap}\ge 0$. With several references, require $\mathrm{kept}\le\mathrm{in}$ for each.
- *D4 (transparent data).* If $\mathrm{lo}=0$, name every transparent output on the screen. Transparent inputs must then be absent, or must all belong to the single-key account $`\mathrm{ref}_0`$ and count in its $\mathrm{in}$. If $\mathrm{lo}>0$, the device signs no input of $X$.
- *D5 (seen lines).* The host may point to an output at $j=1$ outside the range. The device reads that cell whole, computes from it the digests that D1 uses at its index, and recomputes $c,\mathrm{kn},\mathrm{cm},\mathrm{hdr},\mathrm{mem}$ from a payable address, $\mathrm{ms}$, $v$ and the text. It shows the output as a *seen line*, marked "also made, not only for you", by its fingerprint and never by a request's code. A seen line counts in no total, and each index is listed at most once. The sender's record and the proof of payment belong to the range that names the output.
- *D6 (screen).* Show the banners, $\mathrm{in}$, $\mathrm{kept}$, $\mathrm{cap}$, $D$ and the named outputs, which are the pay outputs and transparent outputs, of total value $\mathrm{named}$. Show also what the totals leave over, $\mathrm{rest}=\mathrm{in}-\mathrm{kept}-\mathrm{named}-\mathrm{cap}$. If the user approves, sign $\mathrm{msg}$ for each reference and, if $\mathrm{lo}=0$, sign each transparent input.

Outside Approve, a spend key signs only messages whose first argument is a digest under another tag, and a transparent key signs only transactions without cells.

The line $\mathrm{rest}$ is what makes a joint payment visible to the user: dust aside, it is the value that this range hands to the other ranges. The user accepts $\mathrm{rest}>0$ only as the agreed share of the fee, or against seen lines whose text names this deal and whose value is the deal's total. The user also compares banners and fingerprints in full.

## The session

A session takes three flows in open mode: Hello, Draft and Release. The users approve after the second. Blind mode puts a fourth flow, Mask, between the approval and Release. Messages may pass through an untrusted *relay*, except where we say otherwise.

### Layouts and plans

The parameters $\mathrm{par}$ are the network, the branch id and a parameter text. That text includes the link graph, the session KEM and the exact text of the algorithms below, Cells among them, so two builds that compute anything here differently have different parameters.

Parties $p=0,\ldots,k-1$ own consecutive *segments* of whole cells, in order. An edge is *own* if both its ends lie in one segment, and *cross* otherwise. The parties start from a shared *layout* $\lambda$. It gives the mode, $m$, the segments, an anchor $h_0$ with the hash of its block, and the deadline $D$. In open mode it also gives the agreed nets $`\nu_0,\ldots,\nu_{k-1}`$, which are integers with sum 0.

The plan $\pi$ of party $p$ is private. It lists:

- the party's accounts, each as the whole of $Z$;
- scopes with deadline $D$ that tile its segment;
- in each scope, consecutive runs, each with one account, at least $t$ actions, the indices of $t$ signers, and its *real* inputs, which have positive value;
- the outputs, each with its type, address, value and text, and a bit that says whether to keep a record;
- $X$, if $p=0$;
- the openings to show to peers, for their seen lines.

The remaining inputs are dummies, and all values are below $2^{51}$. For party 0, output 0 is own and is at least $\mathrm{cap}$. The net $v_p$ is the party's inputs less its outputs, and less $\mathrm{pub}$ if $p=0$.

The algorithm $\mathrm{Cells}(\pi,\lambda,p;R)$ builds the party's cells. It makes every random choice by reading a function $R$, at tags other than $\mathsf{glue}$. These choices are each nonce $N$, the order of inputs within a run and of payees among cells, the filler and $\mathrm{fs}$. The first $t$ actions of a run check its signers in increasing order.

### The algorithms

**Hello** starts a session, and runs only on an act of the user. It takes the accounts, the chain, the user's request, the host's log, $\lambda$ and $p$. It also takes keys $\eta_1,\ldots,\eta_J$, which are every hedge key of the accounts and 32 fresh bytes.

1. Refuse unless $m\le 2^{11}$, the segments are nonempty and tile the cells, and the party's segment size and net are those of the request.
2. Compute $\pi$ by the host's deterministic selection of notes under $\mathrm{root}(h_0)$, subject to the log tests of the retry rule below.
3. Refuse unless block $h_0$ is in the chain, $h_0$ is allowed, $h_0+64\le D\le h_0+1216$, and the inputs and the outputs each total less than $2^{53}$.
4. In open mode, refuse unless $v_p=\nu_p$, $\sum\nu_q=0$ and every prefix sum of $\nu$ is below $2^{53}$ in absolute value. In blind mode, refuse unless $k\ge 2$ and every two segments share an edge.

Now put $V_0=G(\mathsf{plan};\mathrm{par},\lambda,p,\pi)$ and $\mathrm{id}(\eta)=F(\eta;\mathsf{id})$. The session's secret is

```math
r_0=\bigoplus_{i=1}^JF\big(\eta_i;\mathsf{hello},i,(\mathrm{id}(\eta_{i'}))_{i'\ne i},V_0\big).
```

One secret key is enough to hide this sum. Since that key's term reads the plan and the ids of all the other keys, a change to any of them gives an unrelated $r_0$ (Lemma 7).

The *session record* is $(r_0,\mathrm{par},\pi,\lambda,p)$, and it is written once. Every later call reads $\lambda$ and $p$ from it, and refuses unless the host's $\mathrm{par}$ is the stored one. The party sends its *hello*, which is the nonce $n_p=F(r_0;\mathsf{n})$ and, in blind mode, a KEM key $`\mathrm{ek}_p`$ generated from the 64 bytes $F(r_0;\mathsf{kg})$ that ML-KEM's key generation takes.

**Draft** takes a *roster*, the list of everyone's hellos. It refuses unless the roster has $k$ hellos, with distinct nonces, with distinct keys that pass the check of FIPS 203, and with the party's own hello at position $p$. It derives a session id and two keys:

```math
\mathrm{sid}=G(\mathsf{sid};\mathrm{par},\lambda,(\mathrm{id}(n_q),\mathrm{ek}_q)_q),\qquad r=F(r_0;\mathsf{draft},\mathrm{sid}),\qquad g=F(r;\mathsf{glue}).
```

The cells are built with $R=F(r;\cdot)$, and $g$ supplies the party's remaining private randomness. The party sends its *draft* $`\mathrm{dr}_p`$, which holds the digests of its cells, and $X$ if $p=0$. In blind mode the draft also holds a ciphertext for each peer $q$, from $`(\kappa_{pq},\mathrm{ct}_{pq})=\mathrm{Encaps}(\mathrm{ek}_q;F(g;\mathsf{enc},q))`$.

**Approve** runs on the devices, in any order among the parties, since the drafts fix the sighash. In blind mode the users first compare the code $G(\mathsf{show};\mathrm{sid})$ in full, and not through the relay, which could otherwise play all of a party's peers. The cells and openings for seen lines travel over a private authenticated channel. In blind mode they are sent only after this comparison, and in open mode only on an act of the user for each $\mathrm{sid}$.

Equal codes mean equal rosters, up to a collision, and each honest party's Draft has checked its own hello. So every honest party that compares has its position in the set $K$ of Theorem 9, outside the halt of Game 3 there. The code must keep all its 256 bits. A relay picks the other hellos in both rosters after seeing the honest ones, so it matches $b$ bits in about $2^{b/2}$ hashes, or $2^{b/3}$ quantum queries.

Before each call of the device, the host repeats the log tests on its plan, with its present log and chain. It also refuses an $X$ that the user did not agree to. It keeps the first signature that verifies for each key and message, and the signatures in $X$ for each $\mathrm{sh}$.

**Gate** is the first step of both Mask and Release. It takes the roster, the drafts and a list $\Sigma$ of signatures, and reruns Draft. It refuses unless:

- each draft has its segment's number of cells and all its ciphertexts;
- only $`\mathrm{dr}_0`$ has an $X$, and $`\lvert\mathrm{pub}\rvert<2^{51}`$;
- the draft received at position $p$ is the party's own;
- for each planned signer, $\Sigma$ holds a signature that verifies on the $\mathrm{msg}$ of its scope, and for party 0 it holds the signatures of $X$.

The *context* is $`\mathrm{ctx}=G(\mathsf{ctx};\mathrm{sid},(\mathrm{dr}_q)_q)`$. We say that a session that passes the gate *answers* this context.

**Mask** runs in blind mode only. Party $p$ decapsulates $`\kappa'_{qp}=\mathrm{Decaps}(\mathrm{dk}_p,\mathrm{ct}_{qp})`$, and so shares with each peer $q$ the function

```math
\psi_{pq}(l)=F(\kappa_{pq};\mathsf{pair},\mathrm{ctx},p,q,l)\oplus F(\kappa'_{qp};\mathsf{pair},\mathrm{ctx},q,p,l).
```

The first half is under a key that $p$ sent, so forging the ciphertext that $p$ receives does not reveal $`\psi_{pq}`$. And both halves read the context, which covers that ciphertext, so each forgery meets a fresh first half. Proposition 13 shows how our protocol leaks a net if either precaution is dropped. The function $`\psi_{pq}`$ has the PRF-then-XOR form of the KEM combiner of [Giacon, Heuer and Poettering](https://eprint.iacr.org/2018/024), who also show that a plain XOR of the keys is in general insecure under chosen ciphertexts.

The first edge between the segments of $p$ and $q$ carries the 64-bit mask $`f=\psi_{pq}(\mathsf{f})`$, and every other edge carries $f=0$. The party's *masked net* is

```math
z_p=v_p-\sum_{\mathrm{out}}f+\sum_{\mathrm{in}}f\bmod 2^{64},
```

where the sums run over the cross edges that leave and enter its segment. The party sends each peer $q$ a *seal* of $z_p$, which is its SIV encryption under the key $`\psi_{pq}(\mathsf{seal},p)`$.

**Release** makes the links and proofs. Beside the gate's inputs it takes the seals, the chain, an anchor $h$ and a string $\tau$. That string is 16 fresh bytes, which whoever asks for the release sends with the previous flow. In open mode $z=\nu$ and all masks are 0. In blind mode the party recomputes $z_p$, and reads each $z_q$ from the seal of $q$ under $`\psi_{pq}(\mathsf{seal},q)`$. It refuses, without giving a reason, unless:

- every seal opens, and $\sum z_q=0\bmod 2^{64}$;
- the *chain tests* pass: $h\ge h_0$, $h$ is allowed and in the branch, block $h_0$ is in the chain, $h+64\le D$ and $`\varphi<2^{51}`$;
- the *own checks* pass: $\varphi\le\mathrm{cap}$ if $p=0$, none of the party's nullifiers is in the nullifier set, and every real input has a path to $\mathrm{root}(h)$.

Two neighbors must now compute the same link without another message, so its content and salt come from what they already share. Let $\mathrm{bh}$ be the hash of block $h$, and recall that $n_0$ is the nonce of party 0.

- Put $y=G(\mathsf{y};\mathrm{ctx},z,h,\mathrm{bh},\tau)$. The version's salt is $s=F(n_0;\mathsf{s},\mathrm{ctx},h,\mathrm{bh},\tau)$.
- The running sum has an *offset* $o$. On the path $o=2^{62}$. On a ring $o=0$ in blind mode or if $`m<3`$, and otherwise $o$ is the 64-bit value $F(n_0;\mathsf{off},y)$.
- The party's segment is entered in the closed state with $`u=o+f+z_0+\ldots+z_{p-1}\bmod 2^{64}`$, where $f$ is the mask of the entering state edge.
- The salt of an own edge $e$ is $F(g;\mathsf{lk},y,e)$. The salt of a cross edge is $`\psi_{pq}(\mathsf{salt},y,e)`$ in blind mode and $F(n_0;\mathsf{salt},y,e)$ in open mode.
- The seed for the proof of cell $i$ is $F(g;\mathsf{coin},y,i,G(\mathsf{sig};\Sigma),\mathrm{bd})$.

The seed reads all of $\Sigma$ because a member who approves again may give a different signature. Without that digest, only the proof that checks this signature would change, which would show where the signer stands.

Release draws no fresh bytes. The party sends its cells with their indices, $(m,h,s)$, all the links at its cells and its proofs. Party 0 also sends $X$ with its signatures.

**Assemble** joins the releases into a version, and anyone can run it. It refuses unless they tile the cells $0,\ldots,m-1$, agree on $m$, $h$ and $s$, and give equal copies of every shared link.

### Edits, restarts and files

To prove a payment again at a newer anchor, the parties run Release with the new $h$, and need no device. After an edit, a drop-out or a lost session, the party concerned says Hello again, and everyone drafts and approves again. If the layout changes or $h_0$ is no longer allowed, everyone says Hello under a new layout. To cancel, a party spends one of its inputs.

A single payer runs the same algorithms in open mode, with $k=1$ and $\nu_0=0$. Two parties in open mode need only three messages. The first sends its hello, the second its hello and draft, and the first its draft and release. The second then finishes.

The secrets $r_0$ and $r$ stay in RAM. To survive a crash, a host may write a *cache file* with the openings, the cells, the roster, its own draft, $\mathrm{dk}$, $g$ and the signatures. Such a file also holds $\mathrm{par},\pi,\lambda,p$ and $\mathrm{sid}$. A call on the file reads $\lambda$ and $p$ from it, and refuses unless the host's $\mathrm{par}$ and the recomputed $\mathrm{sid}$ are the stored ones. The sighash does not cover $\mathrm{sid}$, so without this test a file resumed under another layout or roster would pass the gate on the old approval.

### The retry rule

An approval can outlive its session. If a user starts again and the new plan spends other notes, both payments can be mined. The remedy is to make the retry conflict with the earlier attempt by sharing an input with it.

For this the host keeps a *log* of its calls of Approve, each with its request, plan and sighash. It writes the entry for a call first, then runs the tests below against the other entries, and calls the device only if they pass. An entry counts as an approval, and is removed only if the tests of its own call refuse. Entries may be lost, so in our model the log is any subset of them.

A logged approval, under any account of the seed, *overlaps* a request if the two share a payee's address or the text that names a deal. The layout, segment size and net make no difference. An approval with a real or transparent input is *pending* unless $h_0$ has reached its deadline, or has reached the height of a mined spend of one of its real inputs. An approval with neither kind of input is never pending. The *log tests* read the host's present chain, and refuse unless block $h_0$ is in it. Then they run as follows.

1. Refuse if an overlapping approval was mined above $h_0$.
2. The user may *waive* any other overlapping approval, by the explicit act "pay again". The plan lists the waived approvals.
3. Refuse if an overlapping approval that is not waived was mined.
4. The plan must share a real or transparent input with each overlapping, pending approval that is not waived. Refuse if no such input lies under $\mathrm{root}(h_0)$ or fits a run.

The *retry rule* is to run these tests in Hello and again before each Approve. Proposition 3(d) says what it achieves. A spent transparent input does not end an approval. So if no other input is left to share, a retry waits for the deadline or needs a waiver.

## Integrity

The safety of funds does not depend on the session at all. It follows from the cell relation, consensus and the device, and so we can hand every session to the adversary.

In the *integrity game*, the challenger runs the devices and records each call that a user approves. The adversary holds every account $Z$, hedge key and session, and plays every host, prover and miner. Every replay, mix or rollback of session messages thus happens inside it. It outputs a chain that is valid under V1, V2, V4 and V5, and openings of nullifiers. In place of the proofs of V3 it gives a witness for every cell's statement, which must satisfy the cell's rules and cannot be the trapdoor.

The results extend to accepted proofs if we also assume that witnesses can be extracted from the merged proofs of a chain. This then adds to each bound the extraction error and the probability that a prover finds $`w^{*}`$. The cell design merges its proofs recursively, and for such merging [extraction is assumed](../../07-recursion.md). [Theorem 0 on the cell-design page](../systems/cell-design.md#c5-theorem-0-and-what-the-recursion-heuristic-asserts) carries out this transfer for that design's own events of supply and spend authority, on the path and for honest accounts that hold no transparent key, with the random-oracle heuristic invoked at each level of merging.

The results hold for the path and for every ring. Lemmas 1 and 2 are stated on the event that no collision occurs, and the theorems charge $`\varepsilon_{cr}`$ for a collision. Saying that a hash *fixes* its input, or that something has one opening, means that, were it not so, the reduction would output a collision.

### Supply integrity

We first check that each note has exactly one nullifier, and that the separate proofs of the cells describe a single pass through the transaction.

**Lemma 1 (names).** (a) A nullifier has one opening, and a leaf has one opening. So each of them fixes the other, and fixes $\mathrm{pol}$, $(\mathrm{alg},t,\mathrm{kr})$ and $\mathrm{val}$. (b) Distinct leaves of a valid chain have distinct values $\ell$.

*Proof.* (a) Open the hashes from the outside in. The nullifier fixes $(\mathrm{nk},\mathrm{rcm},\ell,\mathrm{bl})$. The leaf fixes $(\mathrm{cm},\mathrm{mode},\mathrm{amt},w_2,w_3)$, and $\mathrm{cm}$ fixes $(v,\rho,\mathrm{rcm},\mathrm{pk})$. In turn $\mathrm{pk}$ fixes $(\mathrm{ow},\mathrm{bl})$, $\mathrm{ow}$ fixes $(\mathrm{nk},\mathrm{pol})$, and $\mathrm{pol}$ fixes $(\mathrm{alg},t,\mathrm{kr})$. These are all the fields of an opening, and they give $\mathrm{nf}$ and $\mathrm{val}$.

(b) By rule O, the commitment in a leaf of mode 0 has as its $\rho$ the nullifier of the action that made it, and no value enters the nullifier set twice. Mints differ from these leaves in their mode, and from each other in $(w_2,w_3)$. ∎

**Lemma 2 (tiling).** The actions of a version with witnesses split into consecutive ranges $[\mathrm{lo},\mathrm{hi}]$, each under one scope with $h+64\le D\le h+1216$, and each range splits into runs. All the inputs of a run have one policy, and the keys at $t$ distinct member leaves of its tree have signatures that verify on $\mathrm{msg}$ under its scheme. The range of action 0 has $`\varphi\le\mathrm{cap}\le v'_0`$.

*Proof.* The edges $(1,i)$ with $`i<m-1`$ are active in every graph. (On a ring with $m=2$, the case $2b=m$, $`i<b`$ gives $(1,0)$.) By V3 both ends of an edge read one link, so they open it to one state. Cell 0 starts closed, cell $m-1$ ends with $\mathrm{open}=0$, and chords touch only $u$. So the fields other than $u$ follow one execution over $a=0,\ldots,2m-1$, from closed to closed.

A scope is set only when none is open, and then $\mathrm{lo}=a$. It is kept until $a=\mathrm{hi}$, where the state closes, and the last action closes. This gives the ranges, and A1 gives the bounds.

A run starts wherever $\mathrm{sw}=1$, which is forced at $\mathrm{lo}$. It starts with $\mathrm{need}=t\ge 1$, and the next start or the close requires $\mathrm{need}=0$. Inside the run, $`\mathrm{pol}_a=\mathrm{pol}`$ fixes $(\mathrm{alg},t,\mathrm{kr})$. Each decrement of $\mathrm{need}$ uses a strictly larger index, and a path to $\mathrm{kr}$ from a leaf in the domain $\mathrm{pl}$, which is a member's leaf. ∎

A ring has no natural beginning, so the test for a closed end matters. If our circuit tested neither end, a state with $\mathrm{open}=1$, $\mathrm{need}=0$ and $\mathrm{hi}\ge 2m$ could pass through every action unchanged and meet itself at the wrap. Each cell would take the signatures to have been checked earlier, and a holder of $\mathrm{nk}$ could spend with none.

**Theorem 1 (supply integrity).** Value a leaf of mode 0 at $v'-\mathrm{amt}$, taking $v'$ from the witness that made it, and value a mint at $\mathrm{amt}$. An accepted action *opens* a leaf if its witness computes that leaf's $\ell$ in S1, whether the leaf is appended before the action or after it. In the integrity game, except with probability $`\varepsilon_{cr}`$:

- every version has $\sum\mathrm{val}-\sum v'=\mathrm{pub}$ over the integers;
- no leaf is opened by two accepted actions;
- after each transaction, the pool's balance equals the total value of the leaves that no accepted action has yet opened, and each value is at least 0.

*Proof.* Both ends of an active edge open one link to one value. On the path, the cells' equations hold over the integers, and telescope from $2^{62}-\mathrm{pub}$ to $2^{62}$.

On a ring, add the $m$ equations modulo $2^{64}$. The value $u$ of each active state edge and the word $f$ of each active chord appear once with each sign, and a missing state edge contributes 0. So $\sum\mathrm{val}-\sum v'-\mathrm{pub}\equiv 0$. Each of the two sums lies in $[0,2^{12}\cdot 2^{51})=[0,2^{63})$, and $`\lvert\mathrm{pub}\rvert<2^{51}`$. The left side is therefore below $2^{64}$ in absolute value, and must be 0.

Leaves have nonnegative values because $`\varphi\le v'_0`$. Two actions that open one leaf show the same nullifier, by Lemma 1(a), and V4 forbids that.

It remains to see that each input takes out of the pool what its leaf put in. An input with $\mathrm{val}>0$ has a path to $\mathrm{root}(h)$. It is then a leaf of the chain, since a path can leave the true tree only at a collision, and empty positions are in another domain. It is just one leaf, by Lemma 1(b). Its value is $\mathrm{val}$, because $\mathrm{cm}$ fixes $v=v'$ and $\ell$ fixes the mode and $\mathrm{amt}$. An input with $\mathrm{val}=0$ needs no path, but if its $\ell$ is or becomes a leaf, then that leaf has value 0 for the same reason.

So a transaction changes the total by $-\sum\mathrm{val}+\sum v'-\varphi=-(\mathrm{pub}+\varphi)$, just as V5 changes the balance. Mints add equally to both. ∎

### What an approval can cost

A device does not see what the other parties spend, and cannot tell whether the transaction balances. It does not need to. Whatever the others do, it knows how much leaves its own accounts.

**Theorem 2 (spend authority and loss).** In the integrity game, except with probability $`\varepsilon_{euf}+\varepsilon_{cr}`$, the following holds for every version accepted at height $T$, and every action of it whose nullifier, real or dummy, opens under an honest account $Z$. An unleaked member of $Z$ approved the message $\mathrm{msg}$ of the action's range. For every recorded call on that message:

(a) $Z$ is among the call's references. The inputs that it counted are the inputs of the range, at their values. Every own, named and seen output that it recomputed is made, with the recomputed envelope.

(b) $T\le D$. The fee is $\varphi\le\mathrm{cap}$ for the cap of the range with $\mathrm{lo}=0$, and it is taken from output 0 only.

(c) The sighash is accepted at most once, and with all its cells.

(d) For a set $W$ of honest accounts, pick one such call for each range that holds an action of $W$. The *loss* of $W$ is the value of its leaves that are spent, plus the transparent inputs counted for it, less the own outputs made for it. This loss is at most $\sum(\mathrm{in}-\mathrm{kept})$ over the references in $W$, and at most $\sum(\mathrm{named}+\mathrm{cap}+\mathrm{rest})$ over the picked calls.

(e) With $\varepsilon_X$ added to the error, every transparent input under an unleaked seed is counted on the picked call with $\mathrm{lo}=0$, provided that $W$ holds the single-key account that owns the input.

*Proof.* By Lemma 1(a), the witness has the policy of $Z$. By Lemma 2, signatures on $\mathrm{msg}$ verify at $t$ distinct member leaves, and so under $t$ distinct keys. One of these keys is unleaked, so either it signed $\mathrm{msg}$ or we have a forgery. Its other messages have a first argument under another tag, so it signed in Approve.

(a) The message fixes $\mathrm{sh}$ and the scope, and $\mathrm{sh}$ fixes $m$, $X$ and every field of every cell. The call read the cells of the range and of the seen lines at their indices, so they are cells of the version. It opened each nullifier, and by Lemma 1(a) its opening is the witness's. The policy fixes $Z$. The call also recomputed each $\mathrm{cm}$, which fixes $(v',\mathrm{pk}')$, and V4 appends its leaf.

(b) V2 and Lemma 2 give $T\le h+64\le D$ and the bound on the fee. Only action 0 has $\mathrm{amt}\ne 0$.

(c) The sighash fixes $`\mathrm{nf}_0`$, which enters the nullifier set once, and V3 needs all $m$ cells.

(d) By the proof of Theorem 1, an input spends a leaf of value $\mathrm{val}$, or none of positive value if $\mathrm{val}=0$. The ranges are disjoint and every action of $W$ lies in a picked range, so each input and output is counted once. An own output is worth at least what $\mathrm{kept}$ counts for it, since $`v'_0-\varphi\ge v'_0-\mathrm{cap}`$. This gives the first bound. If a picked call has references outside $W$, then it has several references, and D3 gives $\mathrm{in}-\mathrm{kept}\ge 0$ for each. So we may sum over all its references, and by D6 the total is $\mathrm{named}+\mathrm{cap}+\mathrm{rest}$.

(e) The input's signature on this transaction comes from a call with $\mathrm{lo}=0$ on this body, and that call opened $`\mathrm{nf}_0`$ under the input's account. So action 0 is an action of $W$, and the call picked for it has $\mathrm{lo}=0$ and the same $`\mathrm{ref}_0`$. By D4 it counts all the transparent inputs or refuses. ∎

The bound treats all of $\mathrm{cap}$ as lost, although what the fee leaves of it goes to the owner of output 0. A large cap can thus move value between the references of one call, and a host should not raise the cap to make its change fit.

### Paying twice

Theorem 2 bounds the loss for each approval. A user whose session keeps failing may approve many times, and needs all but one of those approvals to come to nothing. The device remembers none of them, so here we must rely on the host: what follows about sessions and the retry rule is for a host that keeps to the protocol.

**Proposition 3 (re-signing and retries).** Let the accounts be honest, and let each transparent input be spent at most once on a chain. Except with the probability of Theorem 2:

(a) Of all the sighashes that cover a draft of one session with a real or transparent input, at most one is accepted on a chain. A draft with neither kind of input costs its accounts nothing in its own ranges.

(b) Of the sighashes of any two approvals that share a real or transparent input, at most one is accepted on a chain. The retry rule enforces such a shared input with each overlapping, pending approval in the host's log that the plan does not waive.

(c) The message signed in an approval that comes from an honest Hello at tip $T_0$ serves no version mined above height $D\le T_0+1206$, or above $T_0+102$ if the layout takes the default deadline of [the cell design](../systems/cell-design.md), $D=h_0+112$. A released version cannot be mined above $h+64$.

(d) Let the challenger also run one host by the protocol, on valid chains with witnesses, with a log that loses no entry. Its sessions stay with the challenger, as in the real game of Theorem 9, with a hidden key in each Hello. Let the unleaked members of its accounts approve only in calls from this host, and let the cells of its ranges be accepted only under statements for which it has released proofs. Take two approved calls $a$ and $b$ for overlapping requests, with different sighashes, such that each plan has a real or transparent input and waives no approval from the other's session. Then no chain accepts both sighashes, except with the further probability $\varepsilon_N$ of Theorem 9(c).

*Proof.* For (a) and (b), all the drafts of a session spend the inputs of its plan. A leaf has one nullifier, which enters the nullifier set once. (For transparent inputs, the hypothesis is the lemma in A.6 of [the cell design](../systems/cell-design.md), under the transparent rules of V1.) With only dummies, $\mathrm{in}=0$, and the first bound of Theorem 2(d) is $-\mathrm{kept}\le 0$. Part (c) follows from Theorem 2(b), $h_0\le T_0-10$ and V2.

(d) For two calls of one session this is (a). Otherwise, each call writes its entry before it tests, so one of the two, say $b$, ran its tests with the other's entry in the log. Let $h_0$ be that of $b$'s layout, and let $C_0$ be the chain up to its block $h_0$. The tests ran on a chain that extends $C_0$. Suppose that a chain $C^{*}$ accepts both sighashes, that of $b$ at the anchor $h$. Outside the event of $\varepsilon_N$, only the session of $b$ builds these cells. So that session released their proofs, at this $h\ge h_0$, on a chain $C'$ that extends $C_0$ and has the same $\mathrm{root}(h)$ as $C^{*}$. So the two chains have the same leaves up to height $h$. By rule O a leaf of mode 0 fixes the nullifier spent beside it, so the pairs $(\mathrm{nf},\mathrm{cm})$ of the actions accepted up to height $h$ are the same on both.

We use one fact about these pairs. Let an action in a range of $a$ show $(\mathrm{nf},\mathrm{cm})$, and let a version $V$ on a valid chain show the same pair. By Theorem 2, some call $a'$ of the host approved the sighash of $V$ and recomputed this output. The commitment fixes $\mathrm{rcm}$, then $\mathrm{kn}$, the label and $N$. Outside the event of $\varepsilon_N$, cells built for different pairs of session and roster have different $N$. So $a'$ comes from the session of $a$, and has its request, its plan and its deadline. It overlaps the request of $b$ and is not waived. If $V$ lies in $C_0$, then $a'$ was logged before the tests of $b$, and test 3 refused $b$.

Test 1 or 3 would have refused $b$ if $a$ had been mined on the chain of the tests. If $a$ was pending, test 4 gave the two plans a common input, and (b) applies. So $a$ was not pending, for one of two reasons.

- A real input of $a$ is spent by a version $V$ in $C_0$. Its pair is on $C'$ up to height $h$, and so on $C^{*}$, where only the version of $a$ shows that nullifier. So $V$ shows a pair of $a$, and the fact applies.
- The deadline of $a$ is at most $h_0$. Then $C^{*}$ accepted $a$ at a height of at most $h_0\le h$, by the fact and Theorem 2(b). So some version $V$ on $C'$ shows a pair of $a$. It too was approved under that deadline, so it lies at a height of at most $h_0$, in $C_0$.

Both cases contradict the approval of $b$. ∎

So on an honest host whose plan has a real or transparent input, approving again within one session cannot pay twice, even with no log. Across sessions we depend on the retry rule. The hypothesis on proofs in (d) stands for the fact that an honest host shows nobody its signatures. The proof uses only the tests before Approve, and those in Hello save a session that could not be approved. Part (d) does not cover a shared account whose members approve through different hosts.

Each of the following simpler versions of the rule can pay twice, and [a script](../../code/wallets/session-memory-joint-payments/retry.py) plays out all but the last, each under the weakened rule and under the rule as stated.

- *Testing only in Hello.* A host says Hello twice before any approval, at the two allowed anchors. A note arrived between the anchors, so the two plans pick disjoint inputs, and the log as yet holds nothing to stop them. The user approves one. The peer stalls and then drafts the other, and a second approval pays again.
- *Treating a new layout as a new request.* After a late edit, the host skips the inputs that are pending, as it would for an unrelated payment, and both payments are mined.
- *Requiring equal accounts and payees, in place of overlap.* A user who edits the payees from $`\{A\}`$ to $`\{A,B\}`$ is forced to share no input, and can pay $A$ twice.
- *Judging what is pending at the newest anchor, in place of $h_0$.* A peer proposes the older anchor as $h_0$, and the spend that ended the old approval lies between the two. A fork of 11 to 25 blocks can then undo that spend and keep block $h_0$, which revives the old approval beside the new one.
- *Testing on a chain without block $h_0$.* The miners show the host a fork on which the old approval's input is already spent. The new approval passes there, and the miners return to the first chain, where both are valid.
- *Testing before writing.* Two calls at once each find the log empty.
- *Letting any spend of a transparent input end an approval.* A version is tied to its chain only by $\mathrm{root}(h)$. A transaction without cells adds no leaf, so a fork can drop it and keep the root, which revives the old approval.

Some double payments are beyond the rule.

- It does not recognize a request with a fresh address and a new text.
- A plan that spends only dummies has no input to share. Say that Carol's cell pays a bill entirely with Alice's money, Alice stalls, and Carol approves again with Bob in Alice's place. The dummies are redrawn, even within one session, so both transactions can be mined. Carol loses nothing, but the bill is paid twice.
- If an entry of the log is lost, or is held by another copy of the wallet, a new Hello may pick other notes while the old approval is alive or after it was mined.
- A malicious host can simply ask for two approvals on disjoint inputs.

The request tokens of Theorem 14 close the last three gaps within one account, for requests that carry an identifier.

The cell design's own retry rules (B.7 there) follow a request by an id from the first attempt, and keep a log at every signer's host.

## Completeness

Honest parties should end with a valid transaction. The privacy proof needs something more, that a party holds valid witnesses even when its peers lie, since only then may we replace those witnesses with the trapdoor.

**Lemma 4 (completeness).** (a) Whatever messages it received, a session whose Release does not refuse holds valid witnesses for its cells. Its entering and leaving state links contain the closed state, with

```math
u=o+f+\sum_{q<p}z_q\qquad\text{and}\qquad u=o+f'+\sum_{q\le p}z_q
```

modulo $2^{64}$, where $f$ and $f'$ are the masks of these two edges.

(b) Suppose that all parties are honest and hold sessions under one $\mathrm{par}$ and one layout, their inputs are disjoint, $\sum v_p=0$ and $X$ meets V1. Suppose also that every planned signer approved, messages are delivered, the parties' chains agree, they run Release with the same $h$ and $\tau$, and the log tests, chain tests and own checks pass. Then Assemble outputs a version that is valid in the next block of that chain, if that block is in the same branch. This fails only if one of the $k(k-1)$ decapsulations fails, or a nonce, key or nullifier repeats.

*Proof.* (a) Rules S1, S2, O and A1 to A4 follow from the plan, the gate and the tests of Hello and Release. In particular $D\le h_0+1216\le h+1216$. The scopes tile the segment, so it ends in a closed state.

Across the segment, $u$ changes by $v_p$, less the masks of the chords that leave, plus those of the chords that enter. By the definition of $z_p$ this is $z_p+f'-f$, which gives the leaving value. The same holds in open mode, where $v_p=\nu_p$ and the masks are 0.

If no state edge enters, then $p=0$, and the formula gives $u=o=u^{\circ}$. If none leaves, then $p=k-1$, and $\sum z_q=0$ gives the same. For $k=1$ on a ring, both ends of the wrap contain $o$.

That leaves the range test on $u$, which only the path has. In open mode the segment is entered at $2^{62}$ plus a prefix sum below $2^{53}$ in absolute value, and its steps move $u$ by less than $2^{53}+2^{51}$ either way. In blind mode the path allows only $k=2$, since with three segments there is no edge between the first and the last. Party 0 enters at $2^{62}$. Party 1 has $z_1=v_1+f$ and has checked that $z_0=-z_1$, so it enters at $2^{62}-v_1$, where $`\lvert v_1\rvert<2^{53}`$. Every value thus stays in $[0,2^{63})$, where the integer and its residue agree.

(b) Unless a decapsulation fails, $`\psi_{pq}=\psi_{qp}`$. So the seals open, the masks cancel to give $\sum z_q=\sum v_q=0$, and all parties share $\mathrm{ctx},z,y,s$ and $o$. By (a), both ends of a cross edge hash the same content, which at the wrap has $u=o+f'+0$, and they use the same salt. ∎

The simplest use of the protocol is the one that we began with. Each payer funds their own payees, so that the nets are zero apart from shares of the fee. We call this the *zero-net form*. It has the outline of Maxwell's CoinJoin in Bitcoin, as [Ruffing and Moreno-Sanchez](https://eprint.iacr.org/2017/238) describe it: one transaction for several payers, which each of them must sign.

**Proposition 5 (zero-net form).** Take any list of payments, each with a payer, a payable address and a value. Take public fee shares $\nu_p\ge 0$ for $p>0$, with total below $2^{53}$, and put $`\nu_0=-\sum_{p>0}\nu_p`$. Let $X$ be empty. Suppose that each payer is funded, party 0 also for $\mathrm{cap}$, and that the size limits and log tests of Hello hold. Then the payments form one open session on the unchanged path relation, with at least one cell for each pair of payer and payee. Under the hypotheses of Lemma 4(b), it ends in a valid version.

Let each party use one scope, and let its users approve no other scope on the same sighash. Let them approve only if $\mathrm{rest}$ is at most $\nu_p$ plus the dust that they tolerate and, for $p>0$, the cap shown is 0. Except with the probability of Theorem 2, the transaction executes entirely or not at all, and a party whose accounts are all honest loses as follows, in total. Party $p>0$ loses at most $\mathrm{named}+\nu_p$ plus dust. Party 0 loses at most $`\mathrm{named}+\varphi-\sum_{p>0}\nu_p`$ plus dust. Apart from these shares and the dust, every destination is on its payer's screen.

*Proof.* Each payer puts its payments at the outputs $j=1$ of its own cells, and sets its change so that $v_p=\nu_p$. Party 0 holds at least $\mathrm{cap}$ in output 0. Lemma 4 gives the version, and on an honest plan $\mathrm{rest}$ is $\nu_p$ plus dust. A party $p>0$ has $\mathrm{cap}=0$, so Theorem 2(a), (c) and (d) give its claims. For party 0, output 0 is worth $v'_0-\varphi$ where $\mathrm{kept}$ counts $v'_0-\mathrm{cap}$, so the second bound of Theorem 2(d) holds with $\varphi$ in place of $\mathrm{cap}$. ∎

Two transactions of one cell are about as long as one of two cells, and need no session. What the zero-net form adds is only that the payments happen together and share a fee.

An output that several parties fund is different. Pooling keeps the shares from the payee, who would see them if they were paid apart, but it gives each payer a weaker promise. A seen line says only "I lose $\mathrm{rest}$, and these outputs are made". For an honestly made address the seen output also decrypts, up to the envelope's failure term, which grows with the number of seeds $\mathrm{ms}$ that the peer tries ([the cell design](../systems/cell-design.md), C.10). Without seen lines no screen says what the peers pay, so a pooled transparent item comes with no promise.

A seen line is not exclusive, since several payers can be shown the same output. If Alice and Bob each give 6 toward a bill of 10 that Carol's cell pays, both screens are right and Carol keeps 2. Such a surplus can go unseen in blind mode, or behind a lying host in open mode. And a payer who later restores their wallet from its seed finds the loss, but not the payee.

## Privacy of the session

What can a dishonest co-payer learn by replaying and mixing sessions? It sees the cells, which are meant for the chain. In blind mode it also learns the sum of the honest nets, which its own net has to cancel. We show that it learns little else, by simulating the session's messages from a short list of leaks.

### The two games

In the *real game*, the adversary plays the network and all corrupted parties, and chooses every request. It knows every account $Z$, and so all keys for viewing and proving. Honest parties are never corrupted later. Their hosts prove for themselves, and talk to their devices in private. The adversary has these oracles.

- Key draws a hidden uniform key, and returns a handle to it.
- Hello takes the accounts, a chain, a request, a log, $\lambda$ and $p$. It takes each of its keys as a handle or as a string, and at least one must be a handle. Reusing a handle models randomness that repeats, and a string models randomness that the adversary chose.
- Approve runs a member's device on a session's cells for a given roster, with any drafts, chain and log. It records the approval, keeps the signatures under handles and returns the screen.
- Show returns the cells and openings that a plan shows to a peer.
- Draft, Mask and Release run on any session, in any order and any number of times. They take any messages, chain, $h$, $\tau$ and $\mathrm{bd}$, and any list $\Sigma$ of strings or handles of signatures.

Let $Q$ bound the number of fields in all calls and answers, where each cell that a call builds counts as a field. The *name* of a session consists of its keys, as handles or strings, and $(\mathrm{par},\lambda,p,\pi)$. A hat marks the full data behind a hash:

```math
\widehat{\mathrm{sid}}=(\mathrm{par},\lambda,\text{roster}),\qquad \widehat{\mathrm{ctx}}=(\widehat{\mathrm{sid}},\text{drafts}),\qquad \hat{y}=(\widehat{\mathrm{ctx}},z,\text{chain up to }h,\tau).
```

In blind mode we write $K$ for the honest positions of a roster. Precisely, these are the positions whose $\mathrm{ek}$ was returned by Hello before the roster was first used in Draft, Mask or Release. Approve and Show rerun Draft, so their rosters count as messages of Draft, here and in Game 3 below.

In the *ideal game*, a functionality holds the plans, devices and signatures. For each pair of a name and a $\widehat{\mathrm{sid}}$, it draws an independent random function $R$ and builds the cells from it. It answers Approve and Show itself, and sees the simulator's answers, reruns of Draft included. The simulator holds $`w^{*}`$ as advice, and must answer Hello, Draft, Mask and Release from this leakage alone.

1. For each call: $\mathrm{par},\lambda,p$, the messages, the chain, $h$, $\tau$ and $\mathrm{bd}$. Also whether Hello succeeds, and which names repeat.
2. At Draft, and at its rerun in the gate: the cell digests, and $X$ if $p=0$.
3. At the gate: whether $\Sigma$ verifies. At a Release that passes the gate: whether the own checks pass.
4. At a Release that passes the gate, the chain tests and the own checks: the cells, the signatures of $X$, and which earlier lists $\Sigma$ of this session were equal. In blind mode these are given only after item 5 was given for this context, with sum 0 if $K$ is everyone.
5. In blind mode, once every position of $K$ has answered the same $\widehat{\mathrm{ctx}}$ in Mask or Release: the sum $`\sum_{p\in K}v_p\bmod 2^{64}`$. If $K$ is everyone, only whether this sum is 0.

### Three lemmas

The real game has no oracle for crashes or backups. It needs none, because a session has no progress that a rollback could undo.

**Lemma 6 (session memory).** Loss, cloning, rollback, crash and replay of session memory or cache files, which the adversary neither alters nor reads, give it no answer beyond the calls of the real game.

*Proof.* Hello reads keys, a chain, a request, a log and randomness, which are all arguments in the game. Draft, Mask and Release are deterministic functions of the session record, their arguments and $\Sigma$, and they refuse under another $\mathrm{par}$. Approve and Show read the record only by rerunning Draft. The record is written once and has no step counter, so any past state of memory is the record with a subset of the signatures made so far.

A cache file stores one $\widehat{\mathrm{sid}}$ and what the record derives for it. It gives the record's answer under that session id, and refuses under any other. So a call on any copy is either a call of the game, on that session and naming that subset of signatures, or a refusal that the adversary can predict. ∎

[A script](../../code/wallets/session-memory-joint-payments/memory.py) makes 12,000 mixed calls on saved records and files, and finds no other answer. It also shows what the test of $\mathrm{sid}$ prevents. Without it, a co-payer puts its own key in the place of an honest peer's, passes the gate on the old approval, and reads the party's net.

Reading a copy is a later corruption, which the game excludes. A record or a file shows the plan, with the party's inputs and payees and each account $Z$ whole. It also opens the seals that the party sends and receives, under any roster for a record and under the stored $\mathrm{sid}$ for a file. A copy that holds the signatures also lets its reader prove the party's cells for versions up to height $D$. Proposition 3(d) does not cover such a reader. Theorems 1 and 2, Proposition 3(a) to (c) and the parts of Theorem 14 in the integrity game still hold.

Next, a session's secret repeats when its name does, and otherwise looks fresh.

**Lemma 7 (plan-bound keys).** The values $r_0$ are indistinguishable from one independent uniform value for each session name, up to $`\varepsilon_{prf}+\varepsilon_{cr}+Q^22^{-256}`$.

*Proof.* Hidden keys are used only as keys of $F$, so replace $F$ under them by random functions ($`\varepsilon_{prf}`$). For each name, take its first hidden key $\eta_i$ and the point $(\mathsf{hello},i,\text{ids of the other keys},V_0)$. If nothing else evaluates this point under $\eta_i$, then $r_0$ is uniform and independent of all else.

The name's other terms have another index. Another name evaluates the point only if it has $\eta_i$ at index $i$, the same $V_0$ and the same list of ids. Then two plans collide in $G$, or two chosen keys collide in $F$, or the id of a hidden key equals the id of another key. In the game that draws $r_0$ by name, the ids of hidden keys are uniform and never used, so the last event has probability at most $Q^22^{-256}$. ∎

A watch-only host has no hidden hedge key, so it needs hidden randomness, although that randomness may repeat. The lemma does not cover a hedge key derived from $Z$, which would put the key's source inside $V_0$.

Last, values that are masked along a connected graph reveal only their sum, and not even that until all of them are out.

**Lemma 8 (masks).** Take a connected oriented graph on $K$, with independent uniform masks $f\in\mathbb{Z}/2^{64}$ on its edges, and values $c_p$. The masks are independent of the $c_p$ and of all else that the adversary holds. An adversary asks vertices adaptively, and gets $`z_p=c_p-\sum_{\mathrm{out}}f+\sum_{\mathrm{in}}f`$ from vertex $p$. Its view has the same distribution as under this sampler: each new answer is uniform, except that the answer that completes $K$ is $\sum_Kc_p$ minus the earlier ones.

*Proof.* Fix the adversary's randomness, the $c_p$ and a transcript, which fixes the set $I$ of vertices asked. Root a spanning tree at a vertex outside $I$, or at the last vertex asked if $I=K$, and condition on the masks outside the tree. Each vertex but the root has a mask of its own, on the edge to its parent. If we put children before parents, the map from these masks to the $z_p$ of these vertices is triangular with diagonal $\pm 1$. So it is a bijection, and these $z_p$ are uniform.

All masks cancel in $\sum_Kz_p=\sum_Kc_p$, which fixes the root's value. The transcript therefore has probability $2^{-64\lvert I\rvert}$ if $I\ne K$, and $2^{-64(\lvert K\rvert-1)}$ if $I=K$ and the sum is right. The sampler gives the same. ∎

### The hiding theorem

**Theorem 9 (hiding under replay).** (a) The real and ideal games differ by at most

```math
\varepsilon_{hid}=5\varepsilon_{prf}+2\varepsilon_{cr}+\varepsilon_{coin}+\varepsilon_{wi}+\varepsilon_{salt}+\varepsilon_{cca}+N_e\delta+\varepsilon_{dae}+Q^2(2^{-255}+2\mu).
```

If all sessions are in open mode, the terms in $`\varepsilon_{cca},\delta,\varepsilon_{dae},\mu`$ and one $`\varepsilon_{prf}`$ drop.

(b) Except with probability $`\varepsilon_{euf}+\varepsilon_{cr}`$, a session passes the gate on $\mathrm{sh}$ only after each unleaked planned signer has approved $(\mathrm{sh},\mathrm{sc})$.

(c) Put $`\varepsilon_N=3\varepsilon_{prf}+\varepsilon_{cr}+Q^22^{-191}`$. Except with probability $\varepsilon_N$, cells built under different pairs (name, $\widehat{\mathrm{sid}}$) have different $N$. So passed gates and recorded approvals under different pairs, for segments with a cell index in common, have different $\mathrm{sh}$. The value in item 5 depends only on $\widehat{\mathrm{sid}}$.

*Proof.* (a) Games 1 to 5 replace the derived secrets and the seals between honest parties by uniform strings. Game 6 takes the witnesses out of the proofs, and Game 7 takes the running sums out of the links that the adversary cannot open. The nets of blind mode then appear only under masks.

*Game 1 (session secrets).* Follow the proof of Lemma 7. After its first step, add a halt when two of the challenger's evaluations of $G$, block hashes included, or of $\mathrm{id}$ on strings collide. The collisions in that proof are among these, so one $`\varepsilon_{cr}`$ pays for both. While the game runs, a table indexed by $\mathrm{sid},\mathrm{ctx},y$ or $G(\mathsf{sig};\Sigma)$ can be indexed by the preimage instead, and we do so for every random function below.

*Game 2 (derived keys).* Replace $F(r_0;\cdot)$, then $F(r;\cdot)$, then $F(g;\cdot)$ by random functions ($`3\varepsilon_{prf}`$). At each step the key is uniform and is used only as a key. Now the nonce $n$ and the randomness of key generation are uniform for each name, and the cells are built as in the ideal game. The randomness of encapsulation, the own salts and the proof seeds are uniform for each (name, $\widehat{\mathrm{sid}}$, input), and independent of what Cells reads from $R$.

*Game 3 (fresh hellos).* Halt if a newly drawn $n$, $\mathrm{ek}$ or ciphertext to an honest key equals an earlier string in a message or answer of Hello, Draft, Mask or Release. This costs $Q^2(2^{-256}+2\mu)$. Halting here means that these four oracles refuse from then on, and the simulator will make the same test.

Now a hello names one session, a session that drafts at position $p$ has $p\in K$, and at most one session can answer a given $\widehat{\mathrm{ctx}}$ at a given position. If an honest $\mathrm{ek}$ is copied to another position, under another layout or beside another $n$, then that position is in $K$ and never answers.

*Game 4 (pair keys).* Call $(\mathrm{ek},\mathrm{ct})$ *listed* if an honest Draft made $\mathrm{ct}$ for an honest $\mathrm{ek}$. Answer decapsulations of a listed pair with the key that was encapsulated, wherever the pair is copied ($N_e\delta$). Replace these keys by uniform ones, sending the other decapsulations to the KEM's oracle ($`\varepsilon_{cca}`$). Then replace $F$ under each by a random function ($`\varepsilon_{prf}`$).

*Claim.* For pairs inside $K$, the values $\psi$ are now one uniform value for each $`(\widehat{\mathrm{ctx}},\{p,q\},l)`$, the same at both ends and independent of everything else.

To see this, let $p$ be the first of the two to answer $\widehat{\mathrm{ctx}}$. The gate makes $`\mathrm{ct}_{pq}`$ its own ciphertext, which is therefore listed. The point $(\widehat{\mathrm{ctx}},p,q,l)$ is evaluated, under any key, only by the session at $p$ as its first half, or by the session at $q$ as its second half. Both are answering this context, so both use the function of $`(\mathrm{ek}_q,\mathrm{ct}_{pq})`$. The other half has the point $(\widehat{\mathrm{ctx}},q,p,l)$, whatever $`\mathrm{ct}_{qp}`$ is. So each value has a uniform term of its own. If $q$ answers too, then $`\mathrm{ct}_{qp}`$ is its own, and by Game 3 it was listed before $p$ read it. Both ends then compute the same two terms.

*Game 5 (seals).* Inside $K$, the key for $`(\widehat{\mathrm{ctx}},\{p,q\},(\mathsf{seal},p))`$ is used only to open strings and to seal one value $z_p$, which the session and $\widehat{\mathrm{ctx}}$ fix. Make these seals uniform, and refuse all other strings ($`\varepsilon_{dae}`$). Now the seals open in a Release at $p$ only if every other member of $K$ answered $\widehat{\mathrm{ctx}}$ in Mask, and $p$ then reads their true $z_q$. Remove the halt on collisions ($`\varepsilon_{cr}`$), leaving the tables indexed by preimages. No game so far uses $`w^{*}`$.

*Game 6 (proofs).* The index (name, $\hat{y},i,\Sigma,\mathrm{bd}$) of a proof seed fixes $x_i$ and the witness. Indeed, the cells, states and signers follow from the session and $\widehat{\mathrm{ctx}}$, and the root, fee and paths from the chain up to $h$. The salts and $u$ follow from $\hat{y}$, and the signatures from $\Sigma$. So make the prover's randomness uniform for each index ($`\varepsilon_{coin}`$). The witnesses are valid by Lemma 4(a), and we replace them by $`w^{*}`$ ($`\varepsilon_{wi}`$).

*Game 7 (links).* Consider the own edges, and in blind mode the cross edges inside $K$. Their salts are uniform for each (name or pair, $\hat{y},e$), and are now read only by the link hash. Each salt meets one content. On an own edge the session and $\hat{y}$ fix it. On a cross edge both ends use the formula of Lemma 4(a), or the chord's mask, with the same $f$ and with the $z$ in $\hat{y}$. Replace these links by one uniform string for each index ($`\varepsilon_{salt}`$).

*Game 8 (masked nets).* Masks between members of $K$ now occur only in $`z_p=c_p-\sum_{\mathrm{out}}f+\sum_{\mathrm{in}}f`$, where $c_p$ is $v_p$ plus the terms of the edges to positions outside $K$. A session that answers has checked in Hello that every two segments share an edge, so the graph on $K$ is complete. Masks of different contexts are independent, and $c_p$ does not depend on the inner masks of its context. Apply Lemma 8 to each context. The distribution does not change.

*The simulator* draws the nonces, key pairs, encapsulations and random functions itself. It can thus compute $\psi$, the masks, the seals and the salts on all edges to positions outside $K$. It samples $z_p$ as in Lemma 8, and for the last answer it needs $\sum_Kc_p$, which is item 5 plus terms that it knows. The sum test is reached only after all of $K$ has answered. If $K$ is everyone, then $\widehat{\mathrm{ctx}}$ fixes $z$ at every Release whose seals open, and $z$ serves only as an index and in the sum test, so one bit suffices.

It computes $s$, the links to positions outside $K$ and all cross links of open mode as Release and Lemma 4(a) prescribe, from $z,f,o,n_0$ and digests of public data. Item 4 and the links give it the statements, and items 1 to 3 give it the other refusals. This is the ideal game. Sessions in open mode skip Games 4, 5 and 8, but for the removal of the halt.

(b) Run the real game with a signing oracle. A signature on $\mathrm{msg}$ that verifies under an unleaked key is a forgery or comes from an approval of $\mathrm{msg}$, and $\mathrm{msg}$ fixes $(\mathrm{sh},\mathrm{sc})$.

(c) After Lemma 7 and the steps of Game 2 for $r_0$ and $r$, the nonces $N$ are uniform and independent for each (name, $\widehat{\mathrm{sid}}$, cell). So are the nonces $n$, for each name. All of these differ, except with probability $Q^22^{-191}$. The gate and Approve put the party's own digests under $\mathrm{sh}$, so an equal $\mathrm{sh}$ would be a collision. Finally, the roster fixes $K$. Item 5 is given only once every position of $K$ has answered, and a session answers only where the roster holds its own $n$. So the roster fixes these sessions too, and hence the sum. ∎

Against a quantum attacker, Game 8 still costs nothing, since both samplers of Lemma 8 give each new answer the same distribution given the earlier ones. We leave open whether the cell design's statistical witness indistinguishability bounds $`\varepsilon_{wi}`$, as defined here, for such an attacker.

### What the leakage amounts to

**The cells.** The theorem can give the adversary every viewing key only because it also gives away the cells, which show the nets to anyone who holds those keys. For everyone else, the nets are hidden only if the cells and their digests hide them. We return to this after Theorem 11.

**The sum.** Parts (b) and (c) tie item 5 to the users. Except with probability $`\varepsilon_{euf}+\varepsilon_{cr}+\varepsilon_N`$, the adversary learns the sum for a roster only after every unleaked planned signer of the sessions in $K$ has approved for that roster. Users who approve two rosters do reveal the difference of the two sums. And if they do not compare $G(\mathsf{show};\mathrm{sid})$, a relay can fill the rest of the roster, so that $`K=\{p\}`$ and the sum is $v_p$ itself. How the parties find nets that balance without showing them is outside the protocol, and a sum that fails wastes their approvals.

**Success and refusal.** In the zero-net form, the only amounts that the session reveals, beyond what the cells and $X$ show, are the public fee shares. It does tell whether Hello succeeds and whether the own checks pass, and each answer is a bit about the party's funds. These bits concern the host's own chain and its user's own request, and the test on $h_0$ keeps a peer from asking about a balance from before the allowed anchors. A host that took its chain or its share from a peer would leak balances and inputs through them.

**What leaves before approval.** Draft gives out $X$, and Show gives out the nullifiers of the cells shown. Each new roster reshuffles the inputs, so a host that showed cells unattended would reveal its real nullifiers as the ones that recur. In [a script](../../code/wallets/session-memory-joint-payments/double_pay.py) with three real inputs in two cells, one of them shown, 12 rosters exposed all three in every one of 100 trials. (Each input is in the shown cell with probability $1/2$, so it recurs except with probability $13/2^{12}$.) Both games hand the adversary whatever Show returns. That only the intended peer sees it rests on the private channel described under Approve, which we assume, and the theorem does not cover a channel built from the keys $`\kappa_{pq}`$.

**Outside the game.** We have assumed that hosts prove for themselves. A delegated prover would learn more: in blind mode the offset is a public constant, so the prover of a single cell can see running sums. The game also has no faults or side channels, although a peer can have the deterministic Release repeated at will. For deterministic signatures, [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) show that comparing a faulty run with a correct one can reveal the key. The theorem says nothing about a Release under such faults.

## What an observer sees

We turn from co-payers to outsiders, who watch the mempool and the chain. To them, we would like a joint payment to look like one payer's payment of the same size. The difficulty is in a *rebuild*, the transaction that replaces another after some party starts a new session. If Bob edited his part and Alice's cell came out as before, the two side by side would show where her part ends. A single payer who starts again redraws every cell, so a joint payment must too.

### The observer game

The *observer game* is the real game with all parties honest and their messages private. Every call returns only a handle, whether or not it refuses. The adversary passes whole messages by their handles, in any mix, and there is no Show. Only Assemble returns something that it can read: the version with its proofs and the signatures of $X$, or a refusal.

In the ideal form of this game, the functionality builds cells as before and decides by itself what succeeds. It compares drafts by their digests and, in blind mode, by name.

- A Release succeeds exactly when its gate, chain tests and own checks pass and, in blind mode, two more conditions hold. Its seals must come from Mask calls of all the peers on its $\widehat{\mathrm{ctx}}$, and $\sum v_p=0\bmod 2^{64}$.
- Assemble succeeds exactly when it gets one successful release for each position, all with the same $(\widehat{\mathrm{ctx}},\text{chain up to }h,\tau)$.

For each version, the simulator gets the body, the signatures of $X$ and the chain up to $h$. It gets a *version handle*, which shows only when $(\widehat{\mathrm{sid}},\text{chain up to }h,\tau)$ repeats. For each cell $i$ it gets a *proof handle*, which shows only when the version handle, $i$, and the owner's $\Sigma$ and $\mathrm{bd}$ all repeat. It is not told the number of parties, the mode, the segments, the nets, $D$, $\mathrm{cap}$, the thresholds or the signers, except that proof handles change segment by segment.

**Theorem 10 (versions are redrawn whole).** The two forms of the observer game differ by at most $`\varepsilon_{hid}+\varepsilon_{prf}+Q^22^{-255}`$. This and the following hold for every $k\ge 1$, mode and layout.

(i) In the ideal form, versions with the same $\widehat{\mathrm{sid}}$ have the same body. Versions with different $\widehat{\mathrm{sid}}$ have all the cells of all parties built from independent functions $R$. A session of any party with a new name gives a new $\widehat{\mathrm{sid}}$.

(ii) In the ideal form, $s$ and all links are uniform. They are equal for equal version handles, and independent otherwise.

(iii) In the real form, except with probability $\varepsilon_N$, cells built for different triples (name, $\widehat{\mathrm{sid}}$, index) share no $N$, label, dummy nullifier or $\mathrm{cm}$. Outside the same event, inputs with different openings have different nullifiers, and different bodies have different sighashes. For the versions that are output, this carries over to the ideal form at the distance above.

*Proof.* Run Games 1 to 5 with $K$ everyone, and insert one step after Game 3. Each nonce $n$ is now hidden. Compare nonces by name, which replaces the halt on equal nonces at the same cost. Each is then uniform and used only as a key, so replace $F(n;\cdot)$ by random functions ($`\varepsilon_{prf}`$). The halt on collisions reads its ids from these functions, and removing it costs $Q^22^{-256}$ more, for equal ids.

Remove also the halt on keys and ciphertexts, and compare hellos and blind drafts by name, inside $\widehat{\mathrm{sid}}$ and $\widehat{\mathrm{ctx}}$ too. There are at most $Q^2/2$ pairs, so the term $2Q^2\mu$ of $`\varepsilon_{hid}`$ pays both for adding this halt in Game 3 and for removing it here. Now everything derived from $n_0$ is uniform for each preimage: the salt $s$, and in open mode the cross salts and a ring's offset. Run Games 6 and 7. Game 7 now covers every link, since by Lemma 4(a) a cross edge of open mode has one content for each $(\hat{y},e)$.

We check that calls succeed as the functionality says. For Release this is direct in open mode, and follows from Game 5 in blind mode, where the masks cancel in the sum. Links and seals are uniform for each index, so equal ones have equal indices, except with probability $Q^22^{-256}$. Neighboring releases that Assemble accepts share the link of a state edge. So they have one $\hat{y}$ and hence one layout, and since they tile the cells there is one for each position. Conversely, releases with one $\hat{y}$ agree on $m$, $h$ and $s$, and both ends of a cross edge have the same content by Lemma 4(a), and the same salt by its formula in open mode and by the claim of Game 4 in blind mode.

Each position answered with its own draft for $\widehat{\mathrm{sid}}$. So $\widehat{\mathrm{sid}}$ fixes $\widehat{\mathrm{ctx}}$, the body and $z$, and $\hat{y}$ repeats exactly when the version handle does. The simulator draws $s$ and the links once for each version handle, and proves with $`w^{*}`$, drawing its randomness once for each proof handle. Items (i) and (ii) describe this game, in which nonces are compared by name.

(iii) As in Theorem 9(c), and before any use of $`w^{*}`$, all the $N$ differ. Unless the challenger's evaluations collide, different $N$ give different labels, note keys, $\mathrm{rcm}$ and $\mathrm{cm}$. They also give different dummy openings, and so different dummy nullifiers by Lemma 1(a). The last two claims are Lemma 1(a) and the definition of $\mathrm{sh}$. The adversary can test the event on the versions that are output, so it carries over. ∎

### One shape

The body remains, and its shape might still give a joint payment away. Call a request *plain* if each party $p$ uses one account, one scope and one run over its segment, and puts its change in the segment's first output. It uses none of the request tokens defined below, and its texts fit in the 512 bytes that a memo can carry. Each version is released at the anchor that was newest at its first release. With $\alpha_p$ real inputs, $\omega_p$ payees and threshold $t_p$, it takes the fewest cells that it can:

```math
m_p=\max(\lceil\alpha_p/2\rceil,\omega_p,\lceil t_p/2\rceil,1).
```

The *shape* of a set of versions is the $m$, $X$ and $h$ of each, together with which sighashes are equal, and which nullifiers are equal and where they stand.

**Theorem 11 (shape).** (a) In every version, all field lengths, the link graph, the circuit, $\mathrm{pub}$ and $\varphi$ are functions of $m$, $X$ and the chain up to $h$.

(b) For a plain request, every placement of a party's inputs among its $2m_p$ actions, and of its payees among its $m_p$ cells, passes the device's rules and can be proved. So Cells draws both placements uniformly.

(c) In the ideal form of Theorem 10, let the requests be plain, and let the adversary's requests and calls depend on the versions only through their shape. Outside the event of Theorem 10(iii), the shape of the versions can then be sampled from these data alone:

- $m=\sum m_p$, $X$ and the height at each version's first release;
- which versions share a $\widehat{\mathrm{sid}}$;
- which real inputs recur;
- the segments that hold the recurring inputs.

For $k=1$ the last item says nothing. If also $t_0\le 2m^{\circ}$, where $m^{\circ}=\max(\lceil\alpha_0/2\rceil,\omega_0,1)$, then $m=m^{\circ}$ does not depend on $t_0$. Among the versions accepted on one chain no input recurs, so only $m$, $X$ and the heights remain.

*Proof.* Part (a) follows from the format, V1 and V3.

(b) All inputs, dummies included, have the run's policy, and the first $t_p\le 2m_p$ actions check the signers whichever inputs are real. Any output at $j=1$ may be pay or own. Rules D2 and D3 and the totals do not read the order, and Lemma 4(a) holds for every order.

(c) The anchor is a function of the height at the first release. By Theorem 10(i) and (iii), sighashes are equal exactly when $\widehat{\mathrm{sid}}$ is. Across different $\widehat{\mathrm{sid}}$, a nullifier repeats exactly when a real input recurs, again by (iii), and since no dummy has the positive value of a real input. By (b), the positions of these inputs are uniform within their segments, independently for each $\widehat{\mathrm{sid}}$. On one chain, V4 bars any recurrence. ∎

Theorems 2, 9 and 10 also allow several accounts in one range. Their runs then show as the segments do in (c).

**Composing with the privacy of cells (a sketch).** Under its assumptions, [the cell design's privacy theorem](../zero-knowledge/cell-privacy-theorem.md) says that cells built from uniform randomness under hidden keys show only the data of (c), and what is owed to payees and to revealed keys. It covers that design's own way of building payments. The first steps of its proof arrange that the cells come from independent random functions and that all else is simulated, which is what Theorems 9 and 10 deliver for our session. It remains to show that its later steps carry over, and that they cover the digests that Draft gives out before any approval.

### What still shows

The leakage that these theorems allow is sometimes enough to recognize a joint payment, and a relay that reads the session sees more.

**Proposition 12 (what still shows).**

1. *Size.* Always $m\ge k$, and $m\ge t/2$ for each spending account. In a plain request with two inputs and one payee, a single-key payer has $m=1$, while a 3-of-5 account or a pair of payers has $m\ge 2$. The chain tells the first case from the others with advantage 1.
2. *Positions.* Take $m=2$ and two real inputs, and watch a dropped version and its rebuild on the same inputs. If two payers have one input each and keep their order, each cell repeats one nullifier from the same cell as before. For one payer with a plain request this happens with probability $2/9$, so the observer has advantage $7/9$.
3. *Anchor.* A version that is finished after the newest anchor has advanced shows the older allowed anchor, unless the earlier parties release again.
4. *Second approval.* If a party repeats a Release under the same $(h,\mathrm{bh},\tau)$ with another $\Sigma$ or another build, then all the proofs of its segment change, and no others. For party 0 the signatures of $X$ can change too. A delegated prover that adds its own randomness has the same effect on the proofs.
5. *Renewal.* A new version with an old sighash shows that all the sessions survived, that $D\ge h+64$ and that $\mathrm{cap}\ge\varphi$.
6. *Transparent data.* When only a peer of party 0 starts a new session, $X$ repeats byte for byte.
7. *Relays.* In open mode, whoever has read the layout, the hellos, the drafts and $\tau$ can recompute every cross link of the mined version. In both modes, the drafts and releases show the segments.

*Proof.* (1) Segments are whole cells, and by Lemma 2 a run needs $t$ actions. (2) By Theorem 11(b), one payer's inputs fall in different cells with probability $2/3$, and a fresh placement puts each back in its cell with probability $\frac{2}{4}\cdot\frac{2}{3}=\frac{1}{3}$. (3) Assemble needs a release from every party at one $h$. (4) The seeds of the segment's proofs read $\Sigma$ and $\mathrm{bd}$, and nothing else in a version does, apart from the signatures of $X$. (5) A rebuild has a new sighash by Theorem 10(iii), Assemble needs a release from every party, and A1 holds. (6) $X$ is part of the plan. (7) Use the formulas of Release and Lemma 4(a). ∎

Of these items, an observer of the final chain sees only 1 and 3. Through item 1 even the log has an effect there, since the retry rule can add an input and so raise $m$. The cell design's Appendix F has three ideas against this item, which we do not use: two owners in one cell, three or four signature checks in a cell, and [any quorum in one cell](../zero-knowledge/hidden-selector-child-proof.md).

A different $\Sigma$ in item 4 arises only when a session is resumed without the signatures that it kept. A host can avoid that by starting a new session whenever it reads one from disk, unless its RAM is rolled back or its randomness repeats. Item 7 calls for private channels, which would need a KEM in open mode too. Our costs leave them out.

## Why the rules are needed

Each of the first six items below weakens our protocol in one way, and then attacks it. The last is a limit of the protocol as it stands.

**Proposition 13 (rules that cannot be dropped).** In items 1 to 3, take three parties on the ring. Parties $p$ and $q$ are honest, and the third is corrupted and runs the network. We leave failures of decapsulation aside.

1. *Masks must be bound to the ciphertexts.* Let $\psi$ read $\mathrm{sid}$ or $\mathrm{sh}$ in place of $\mathrm{ctx}$, and model its halves as uniform. After one approval, $M$ calls of Mask at $p$ give $v_p$, except with probability $63\cdot 2^{1-M}$.
2. *Both directions are needed.* If the pair's key comes from $`\mathrm{ct}_{pq}`$ alone, then after $q$ approves, one call of Mask at $q$ gives $v_q$.
3. *The gate is needed.* Without it, let $p$ have two sessions under one layout, with nets $v_p$ and $`v'_p`$. Two rosters give $`v_p-v'_p`$, with no approval.
4. *Every two segments must share an edge.* For any $k$, suppose that the masks inside $K$ form several components, and that the masked nets are sealed to a corrupted party. The corrupted parties then learn the sum of the nets in each component. If $p$ and $q$ share no edge and all others are corrupted, these sums are $v_p$ and $v_q$.
5. *Nonces must be bound to plans.* If a party's hello can repeat while its plan changes, then two approved sighashes can share all the cells of the other parties.
6. *Two messages do not suffice.* Let the second of two parties sign in the second message, and let it obtain the digests of the first party's cells only by choosing among at most $L$ candidates in the first message. If the first party's session can be replayed, then among $L+1$ runs in which the second party starts afresh, two approved sighashes share the first party's cells.
7. *The last party has an option.* The last party to release holds all the other releases, and sees the others' nullifiers. It can publish or withhold the version for its whole life, which is 47 to 54 blocks from a first release at the newest anchor. Each further Release that its peers answer renews the option, up to height $D$. Any co-payer can also invalidate the version by spending an input.

*Proof.* (1) The sighash does not cover the ciphertexts. So the gate passes for forged ciphertexts $`\mathrm{ct}_{qp}`$, which give the mask known second halves $B_1,\ldots,B_M$, while its first half $A$ stays the same. Say that the edge leaves $p$; the other case changes only signs. After removing its own mask, the attacker reads

```math
v_p-(A\oplus B_i)=v_p-A-B_i+2(A\wedge B_i).
```

The difference of two readings gives $(A\wedge B_1)-(A\wedge B_i)\bmod 2^{63}$. Adding the known word $B_i\wedge\neg B_1$ removes the borrows. What remains has the bits of $A$ where only $B_1$ is set, and their complements where only $B_i$ is set. So each of the low 63 bits of $A$ stays unknown only if all the $B_i$ agree there, which has probability $2^{1-M}$. These bits give $v_p\bmod 2^{63}$, and $`\lvert v_p\rvert<2^{54}`$.

(2) Forge $`\mathrm{ct}_{pq}`$, and both masks in $z_q$ are known. (3) The two rosters yield the honest sums $v_p+v_q$ and $`v'_p+v_q`$. (4) In the sum of $z$ over a component, the inner masks cancel and the corrupted parties know the others. (5) The roster repeats, and the other parties' drafts are functions of their sessions and the roster. (6) Two runs choose the same candidate. Their sighashes differ in the second party's cells, unless its fresh nonces repeat, and the replayed first party approves each. (7) The newest anchor at tip $T$ lies in $[T-17,T-10]$, V2 admits heights up to $h+64\le D$, and Release needs no device. ∎

The harm in items 5 and 6 is that the shared cells show the mempool where the parties divide.

[The cell design's mempool policy](../systems/cell-specification.md) bears on item 7 in two ways. Mempool nodes take a new version only at an allowed anchor, so the later part of the option needs a miner's help. But the first version that they see blocks its rivals until its height $h+64$, so for that long a co-payer can tie up the others' inputs and hold off a cancel.

## Request tokens

The retry rule needs a log because nothing else remembers that a request was paid. But consensus already keeps a list of things that may happen only once, the nullifier set. Suppose that a payment of an invoice must spend, beside its real inputs, a worthless note derived from the account and the invoice. Every copy of the wallet derives the same note, and so the same nullifier. Two payments of the invoice from that account then conflict, whichever real notes they pick.

Rule S2 already lets an input of value zero go without a path, so neither the circuit nor consensus changes. The work is in the device, which must keep a lying host from leaving this note out.

### The rules

A payee's request may carry an identifier $\mathrm{rid}=(\mathrm{fmt},\mathrm{xp},\text{16 bytes})$, where $\mathrm{fmt}$ names a note format and $\mathrm{xp}$ is an expiry height. Its encoding has a fixed length, so that it can be read off the start of a text. In place of the fingerprint, the screen then shows the request's *code* $G(\mathsf{req};\mathrm{fp},\mathrm{rid})$, which the user compares with the one that the payee gave. The *token* of $(Z,\mathrm{adr},\mathrm{rid})$ is the input with mode 0, $v=\mathrm{amt}=w_2=w_3=0$ and

```math
(\rho,\mathrm{rcm},\mathrm{bl})=F(\mathrm{ovk};\mathsf{once},\mathrm{adr},\mathrm{rid}).
```

We write $`\mathrm{nf}^{*}`$ for its nullifier. Spending a token without paying the request *cancels* the request for that account.

An upgrade during the life of a request must not give one code two nullifiers. So this derivation names the network, but no branch or build. The *note format* fixes every function that $`\mathrm{nf}^{*}`$, the code and the banner depend on: this derivation, the hashes of S1, and $\mathrm{nk},\mathrm{ovk},\mathrm{adr}$ and $\mathrm{fp}$. Hosts and devices refuse a request whose $\mathrm{fmt}$ is not the branch's. Our theorem stays within one format.

The device gets three more rules. Theorem 2 still holds with them, and covers tokens as it does dummies, since its proof does not read the form of a zero input.

- *T1 (tokens).* At $\mathrm{val}=0$, D2 also admits a token that the host declares with its full address and $\mathrm{rid}$. The device recomputes the token under $`\mathrm{ref}_a`$, and recomputes $\mathrm{fp}$, $\mathrm{adr}$ and the code from the address. For a cancel, the address need not be payable. A call that declares a token, whether to pay or to cancel, has one reference.
- *T2 (codes).* A pay output is shown under a code only if the code is that of its own address and an $\mathrm{rid}$, their token is declared in the same cell, $\mathrm{fs}=0$, and the text starts with $\mathrm{rid}$. A declared token with no such output is shown as "cancels" with its code, and the range must then have no output to its $\mathrm{adr}$. The output of a token's action is either own or the pay output under its code.
- *T3 (expiry).* If a code names an output, then $\mathrm{xp}-1152\le D\le\mathrm{xp}$. An honest host does not raise $D$ to fit.

The one reference matters for cancels. With several, a host could spend the token of another account of the seed under the same line of the screen, and the payment would stay alive. [The script for Lemma 6](../../code/wallets/session-memory-joint-payments/memory.py) shows this, and a second payment after a change of format when $\mathrm{fmt}$ is not tested.

The plan, and hence $V_0$, lists every token with its address, its $\mathrm{rid}$ and whether it pays or cancels. Otherwise one replayed hello could have two drafts, and a cell could repeat under two sighashes, against Theorem 10(i).

Tokens count as inputs in $m_p$, which must also leave room for an own output in each action that cancels. Cells draws the placement of inputs and payees uniformly among those that T2 allows, so where an input stands now depends on the tokens and payees around it. Theorem 11(c) extends to requests with tokens, which count as inputs that may recur. For each segment that holds a recurring input, the data then also give its number of payees and all its tokens, saying which pay, which cancel and which recur. Among the versions accepted on one chain, still only $m$, $X$ and the heights remain.

A restored wallet finds its spent tokens by scanning, with no query to a server. The scan starts at the account's *birthday*, a height from before the account existed ([the cell design](../systems/cell-design.md), B.8). It keeps the nullifier of every action whose output passes Own. It does the same if the output passes Out and stands beside the nullifier of a held note, of the dummy, or of the token for the recorded $\mathrm{adr}$ and the $\mathrm{rid}$ in the text. Hello refuses a request whose $`\mathrm{nf}^{*}`$ has been kept.

### Paying once

One sighash can be approved on several screens, with different scopes. We say that a screen is *executed* if its message is the one that an accepted version's witnesses use for that range.

**Theorem 14 (once).** In the integrity game, within one note format, let $Z$ be an honest account and fix a code. The following hold except with probability $`\varepsilon_{euf}+\varepsilon_{cr}`$.

(a) Consider the sighashes for which an approved screen names an output under the banner of $Z$ and this code. At most one of them is accepted on a chain, and only once, and all such screens for it name the same output. If one of these screens is executed, the height is at most $\mathrm{xp}$.

(b) Let the address be made by an honest payee. Add to the error the probability $`\varepsilon_{au}`$ that the adversary, given the address, finds another with the same short form. Then $`\mathrm{nf}^{*}`$ enters the nullifier set only through a version with an executed screen that showed the code as paid or canceled, and no sighash of (a) is accepted afterward. Conversely, for any address, if an approved screen showed the code as canceled under the banner of $Z$, and its sighash is accepted, then $`\mathrm{nf}^{*}`$ enters the set.

(c) A token spends no value. Outside this game, with $\mathrm{ovk}$ modeled as a hidden uniform key, its $(\rho,\mathrm{rcm},\mathrm{bl})$ is uniform up to $`\varepsilon_{prf}`$, as a dummy's is for hidden $\mathrm{chg}$, and is equal for equal requests.

(d) For any address, a scan of whole mined bodies, without gaps and from the true birthday, keeps $`\mathrm{nf}^{*}`$ exactly when it is in the nullifier set.

*Proof.* (a) The code fixes $\mathrm{fp}$ and $\mathrm{rid}$, and so $\mathrm{adr}$ and the format. The banner fixes $Z$. Together they fix $`\mathrm{nf}^{*}`$. By T1, T2 and D1, each such sighash has $`\mathrm{nf}^{*}`$ in the cell of the named output. V4 admits a nullifier once, also within a transaction. So at most one sighash is accepted, once, and the named output is at $j=1$ in the one cell that holds $`\mathrm{nf}^{*}`$. Theorem 2(b) and T3 give the height.

(b) Since $`\mathrm{nf}^{*}`$ opens under $Z$, Theorem 2 gives an approved call that opened it, and by Lemma 1(a) the opening was the token's. As $\mathrm{val}=0$, the device read it as a dummy or as a declared token. A dummy, or the token of another $(\mathrm{adr},\mathrm{rid})$, would be a collision in $F$. So by T2 the screen showed $G(\mathsf{req};\mathrm{fp}',\mathrm{rid})$ for an address with the same short form, and $\mathrm{fp}'\ne\mathrm{fp}$ would give the second preimage. After that, V4 refuses $`\mathrm{nf}^{*}`$. The converse is the first step of (a), since by T1 the token was recomputed under the one reference $Z$.

(c) This is the case $\mathrm{val}=0$ of Theorem 1, and one PRF step.

(d) If $`\mathrm{nf}^{*}`$ is in the set, then the first steps of (b), which need no honest address, give a call that read it as the declared token of $(\mathrm{adr},\mathrm{rid})$. By T2 the call recomputed the output of its action, either as own or as a pay output with $\mathrm{fs}=0$, the short form $\mathrm{adr}$, and $\mathrm{rid}$ in its text. Own or Out repeats that deterministic computation, $\mathrm{amt}\le v'$ holds by Lemma 2, and the test after Out recomputes the token. Conversely, a scan keeps only nullifiers of mined actions. ∎

It therefore makes no difference which notes, amount, deadline or further payees the host chooses, or how often the wallet is cloned and restored. The theorem does not guard a request with a new address or identifier, a payment from another account, a share paid against a seen line, or a user who accepts a plain fingerprint in place of the code. A cancel needs the request, the same account and a note to pay the fee, and counts only once it is mined. Part (b) needs its honest address because a dishonest payee can find two fingerprints with one short form in about $2^{64}$ hashes, or $2^{43}$ quantum queries.

The errors are multi-instance, so the theorem holds for all honest accounts and codes at once, and the adversary may name them last. For $`\varepsilon_{au}`$, many targets do not help if honest addresses have distinct $\mathrm{pk}$, since a query reads $\mathrm{pk}$ and so aims at one of them. For an ideal $G$, with the honest fingerprints given, [Lemma K2](../quantum-proofs/quantum-oracle-kit.md#k2-search-for-targets-fixed-in-advance) bounds it by $(T_G+1)2^{-128}$ for $T_G$ classical queries and by $(2T_G+1)^22^{-128}$ for quantum ones. These [reach 1](../../code/wallets/session-memory-joint-payments/bounds.out) at about $2^{128}$ and $2^{63}$ queries, which leaves no margin over the aims of profile P1.

### The price in privacy

An account that refuses to pay a request again reveals that it has paid before. This leak comes with the guarantee itself.

**Proposition 15 (the price is forced).** Take any wallet that has property (a) of Theorem 14, and that pays a request with a code only on screens that name the output under that code. Call a request *live* while every funded account that has not yet paid it would pay it, in a version that the payee's chain accepts. A payee who shows the same request at two visits, both while it is live, by funded accounts that had not paid it before the first visit, can tell one account from two, up to the error of (a).

*Proof.* Count the payments accepted on the payee's chain. Two accounts both pay, and by (a) one account pays at most once. ∎

Rule T3 limits how far apart the visits can be. It confines the deadline to a span of 1,152 blocks, so an honest host builds the payment only within a span of about a day at the default deadline, or of 2,304 blocks if the user may ask for another. T3 does not bind a cancel, and canceling a request long before its expiry could mark the account for any length of time. So an honest host cancels only at anchors with $`\mathrm{xp}-2368\le h<\mathrm{xp}`$.

Our tokens have three more leaks, which Proposition 15 does not force. The payee learns that its cell has a zero input. A dropped version shows $`\mathrm{nf}^{*}`$ beside a real input, which links the later spend of that input to a retry on other notes. And since T2 restricts the order, the positions of the nullifiers that recur in rebuilds can suggest that tokens are in use. A token also takes an input's place, so it is free in a one-cell payment with one real input, and costs another cell with two. We therefore use tokens only when the request asks for them.

## Costs

[A script](../../code/wallets/session-memory-joint-payments/counts.py) computes the bytes and layouts in the tables below, and the time windows. Proving costs are those of the cell on the path, from [Appendix E of the cell design](../systems/cell-design.md#appendix-e-cost-tables).

**On chain.** A cell has 128 bytes of nullifiers and commitments, 40 of nonce and headers, 576 of record and memo, and its ciphertext. On the path, a version adds $17+32(m-1)$ bytes for its mutable section and, at these sizes, one more for $m$. The table gives the totals in bytes, without proofs, transparent data or the transaction header.

The cell design *wraps* ML-KEM: its ciphertext $c$ is the standard one plus 48 bytes, which carry the output's seed $\mathrm{ms}$ and the diversifier. The table's last row is [a KEM of ours](../delivery/lwe-diversified-addresses.md) that gives one key many addresses.

| Envelope | Ciphertext | One cell | Two cells | Each further cell |
|-|-|-|-|-|
| Wrapped ML-KEM-512 | 816 | 1,578 | 3,170 | 1,592 |
| Wrapped ML-KEM-768 | 1,136 | 1,898 | 3,810 | 1,912 |
| Wrapped ML-KEM-1024 | 1,616 | 2,378 | 4,770 | 2,392 |
| Diversified KEM, Gaussian set L34 | 1,488 | 2,250 | 4,514 | 2,264 |

**Proofs.** In the keyed-data mode the circuit [makes](../../code/shared/cell-prototype/counts-keyed.out) 634 hash calls, each a BLAKE3 compression, at the note tree's initial depth, and 646 at the depth for 50,000 transactions per second. A cell's proof has 58.5 or 58.8 kB. In [BLAKE3's standard mode](../systems/cell-standard-blake3-mode.md) these become 826 and 844 calls, and 59.2 or 59.3 kB.

In the standard mode a proof [takes](../../code/shared/cell-prototype/times.out) 74 to 78 ms to make and 0.7 ms to verify, and the parties prove in parallel. Merging a block of 512 cells takes 8 to 10 ms per cell on one core, and more core time when jobs run side by side. Appendix E of the cell design compares the times of the two modes. A payment by three parties depends on merging, since a block has room for only two unmerged cells, and mempool policy limits a transaction to 64 cells ([A.10 there](../systems/cell-design.md#a10-mempool-and-roles)).

**More blind parties.** Every transaction of a branch pays for its link graph. A cell already hashes two state links, in four calls, so the plain ring adds no calls. Each further span adds three calls to a cell, one for each of two chord links and one for 64 more bytes of statement. The last three columns give the bytes of links beyond the path's, of which there are none at $m\le 2$.

| Graph | Parties in blind mode | Added calls per cell | Bytes, $m=3$ | $m=4$ | $m\ge 7$ |
|-|-|-|-|-|-|
| Path | 2 | 0 | 0 | 0 | 0 |
| Ring | 3, in every layout | 0 | 32 | 32 | 32 |
| Span 2 | 4 in some layouts; 5 at $m=5$ | 3 | 32 | 96 | $32m+32$ |
| Span 3 | 5 in some layouts; 6 in some with $m\le 8$; 7 at $m=7$ | 6 | 32 | 96 | $64m+32$ |

A segment's edges reach only $\gamma$ cells on either side, so span $\gamma$ allows at most $2\gamma+1$ parties. For spans 2 and 3 we enumerated the layouts up to $m=14$. At the tree's initial depth the proof has [672 blocks](../../code/shared/cell-prototype/counts-keyed.out), of which 33 hold masks and a constant. That leaves room for 639 calls, so span 2 fits there and span 3 needs a larger proof.

**The session.** Before Release, a party sends a 32-byte nonce and 96 bytes of digests for each cell. Blind mode adds a KEM key, and a ciphertext and a 40-byte seal for each peer. These are the bytes that a one-cell party sends in blind mode, counting one copy of its draft. Without broadcast it sends up to $k-1$ copies.

| Session KEM | $k=2$ | $k=3$ | $k=5$ | $k=7$ |
|-|-|-|-|-|
| ML-KEM-512 | 1,736 | 2,544 | 4,160 | 5,776 |
| ML-KEM-768 | 2,440 | 3,568 | 5,824 | 8,080 |
| ML-KEM-1024 | 3,304 | 4,912 | 8,128 | 11,344 |

The release is much larger, since a cell with its proof has 60 to 62 kB. A seen line needs its cell, the address, and 552 bytes of seed, value and text. These come to 3.0 kB with wrapped ML-KEM-512 and 4.6 kB with wrapped ML-KEM-1024.

**The device.** A signature has 16.7 kB, and [our firmware](../../code/signing/one-call-device-signatures/device/cycles.out) makes one in 63 million cycles on an emulated Cortex-M4. Every signer pays this again after an edit by anyone. Each zero input or code adds one hash. A seen line costs the device about what a payee does, which for the diversified KEM is estimated at 1.6 million cycles in [B.4 of the cell design](../systems/cell-design.md#b4-the-kem-slot). A call of Approve that encapsulates also runs that KEM's self-test, which B.10 there estimates, in its prototype's form, at over 5 billion cycles.

**Time.** An anchor that was newest when chosen stays allowed for 8 to 15 more blocks. The last party must approve within that time, or the others must release again. A version lives for 47 to 54 blocks, which is about an hour, or for 39 to 46 at the older anchor.

**Bounds.** [A script](../../code/wallets/session-memory-joint-payments/bounds.py) computes the errors for ideal hashes under $T$ queries, the challenger's included. Given witnesses, the only term in Theorem 1 is $`\varepsilon_{cr}`$. It is at most $T^22^{-257}$ for classical queries and $\frac{8}{3}T^32^{-256}$ for quantum ones (K4c of [the toolkit](../quantum-proofs/quantum-oracle-kit.md)). These reach 1 at about $2^{128}$ and $2^{85}$ queries, and the second is $2^{-62.6}$ at $2^{64}$. For accepted proofs we rely on [the cell design's bounds](../systems/cell-transfer-bounds.md), which are for the path and assume, among other things, ideal hashes, correct circuits and the random-oracle heuristic with no loss. In the keyed-data mode, the bound on supply integrity reaches 1 at about $2^{126}$ classical or $2^{62.8}$ quantum queries, for the attackers modeled there.

The privacy theorems have $`\varepsilon_{cr}`$ too, so they are void at the same numbers of queries. Their other hash terms are smaller at such budgets. For $U$ keys, salts or seeds, $`\varepsilon_{prf}`$, $`\varepsilon_{salt}`$ and $`\varepsilon_{coin}`$ are each at most $TU2^{-256}+U^22^{-257}$ for classical queries, and about $4T^2U2^{-256}$ for quantum ones (K3a and K5 there). At $U=2^{40}$ these are $2^{-88}$ for $2^{128}$ classical queries and $2^{-86}$ for $2^{64}$ quantum ones. At $Q=2^{40}$ the terms $Q^22^{-255}$ and $Q^22^{-191}$ are $2^{-175}$ and $2^{-111}$. At $N_e=2^{40}$, the term $N_e\delta$ is $2^{-98.8}$, $2^{-124.8}$ or $2^{-134.8}$ for ML-KEM-512, -768 or -1024. That uses the failure rates in FIPS 203, which are heuristic estimates ([Barbosa et al.](https://eprint.iacr.org/2025/1562)).

At the same $N_e$ the reduction of $`\varepsilon_{cca}`$ to one instance loses 40 bits. Let one instance have advantage $T2^{-128}$ at classical work $T$, as a key search at ML-KEM-512's category 1 has. Then the bound reaches 1 at $T=2^{88}$, and at ML-KEM-768's category 3 it does so at $2^{152}$. This is a loss in the proof, not an attack.

## Related work

Sapling and Orchard balance a transaction with value commitments that add, and a binding signature. Such commitments also join the payments of any number of parties, in the ValueShuffle of [Ruffing and Moreno-Sanchez](https://eprint.iacr.org/2017/238) and the Zswap of [Engelmann, Kerber, Kohlweiss and Volkhov](https://eprint.iacr.org/2022/1002). In WabiSabi, [Ficsór, Kogman, Ontivero and Seres](https://eprint.iacr.org/2021/206) join payments through a coordinator. Our running sum is closer to Sprout, which passes value along a chain of JoinSplits.

The links play the part of the shared commitments through which [Alghazwi, Bontekoe, Visscher and Turkmen](https://eprint.iacr.org/2024/1209) compose the proofs of separate groups of provers. [Ozdemir and Boneh](https://eprint.iacr.org/2021/1530) instead let several parties make one proof by multiparty computation, which could hide how many payers there are. Thresholds can be hidden too, as in the threshold transactions of Zexe ([Bowe et al.](https://eprint.iacr.org/2018/962)) and the signatures of [Boneh and Komlo](https://eprint.iacr.org/2022/1636).

Our masks come from secure aggregation. [Bell et al.](https://eprint.iacr.org/2020/704) replace the complete graph of [Bonawitz et al.](https://eprint.iacr.org/2017/281) by a sparse one, and in ACORN [Bell et al.](https://eprint.iacr.org/2022/1461) validate masked inputs through commitments. The closest to our setting is Flamingo, in which [Ma et al.](https://eprint.iacr.org/2023/486) reuse pairwise keys over many rounds of federated learning. They also describe hashing the model that a client received into the seeds of its masks, much as we hash in the context. Another of these notes, on [balancing with masked sums](../commitments/masked-sum-balance.md), checks balance with a challenge or with committed pads, but its parties must remember the sessions that they have answered.

Multiparty Schnorr and EdDSA signers face our problem of rollback, and stateless ones also derive their randomness from a secret and the session's inputs. There are such schemes by [Nick, Ruffing, Seurin and Wuille](https://eprint.iacr.org/2020/1057), [Garillot, Kondi, Mohassel and Nikolaenko](https://eprint.iacr.org/2021/1055), [Kondi, Orlandi and Roy](https://eprint.iacr.org/2023/216), [Feng et al.](https://eprint.iacr.org/2024/358) and [Komlo and Goldberg](https://eprint.iacr.org/2024/466). After Canetti et al., security under resets is studied by [Yilek](https://eprint.iacr.org/2009/474) for encryption, by [Nilges](https://eprint.iacr.org/2016/1009) for two-party computation and by [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) for non-interactive proofs. [Halevi et al.](https://eprint.iacr.org/2017/871) work with the *residual function*, which a coalition learns when it can reuse the honest parties' messages with inputs of its own.

A token is a serial number with a scope, like those with which [Camenisch et al.](https://eprint.iacr.org/2006/454) limit anonymous authentications in each period, and like the rate-limiting nullifiers that [Gürel, Şen and Yayla](https://eprint.iacr.org/2026/1259) extend to groups.

## Lean and code

[A Lean model of the cell design's ledger](../../lean/wallets/scan-stateless-wallet/README.md) proves the core of the integrity results, for the path only and within one branch. In its namespace `ShieldedLedgerModel`, it has parts of Lemma 1 (`lam_inj`, `leaf_nf_distinct`), Lemma 2 (`cells_run`, `tiling`) and the last clause of Theorem 1 (`solvency`). From Theorem 2, it proves that each spend from an honest account is covered by an approval within its deadline and cap (`cover`, `no_burn`), that the approved message fixes the scope and the transaction's fields (`no_theft`), and that a sighash is accepted once (`txid_once`).

Hashes in that model are free constructors, so they never collide, and a path in the note tree is just a position in it. Transparent inputs are taken to exist. Unforgeability is a hypothesis on a log, which is meant as the set of approved messages: under a key that has not leaked, only messages in the log verify. Nothing else ties the log to a device, or orders an approval before its spend. Its relation is S1 to B on the path, with key leaves that omit the upgrade word. The envelopes enter the sighash as one opaque term, the version's salt and the block headers are left out, and the README describes its consensus rules. It does not cover the device, the bound on loss, the session or the tokens. Separately, Lemma 8 is proved as `Mask.graph_masks` in [the Lean for masked sums](../../lean/commitments/masked-sum-balance/README.md), for an adaptive adversary that asks each vertex at most once.

[A Python model](../../code/wallets/session-memory-joint-payments/README.md) runs the cell relation on all four graphs, the session with its cache files and log, and the device with its tokens. It has real hashes and an ideal signature, KEM and proof. Its scripts try mixed rosters, rebuilds, forks and lying hosts against the protocol and against weakened variants, and its README lists where the model is simpler than this page. The path relation also runs with real proofs, in [the cell design's Rust prototype](../../code/shared/cell-prototype/README.md).
