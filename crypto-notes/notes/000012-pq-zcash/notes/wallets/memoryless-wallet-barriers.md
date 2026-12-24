# Lower bounds for stateless wallets: delivery, lookups and joint signing

A wallet can save a good deal by remembering things. In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, a sender posts one KEM ciphertext, of 0.8–1.6 kB, the first time that it pays someone. After this *first contact* the two share a key, and the recipient finds later payments by privately looking up tags derived from it. But wallet files get lost, rolled back and copied, so we would like [a wallet whose files are only a cache](../../goals.md#r39). Such a *stateless* wallet acts on nothing but its keys, the chain, the user's request and fresh randomness. Which savings can it keep?

It loses several, in classes of schemes that we make precise. Three observations do most of the work.

- **Anyone who holds an address can pay it again.** If a payment is made from the address alone, a stranger can make as many as it likes, post none, and compare them with the chain. A public tag that lets the wallet look its payments up lets the stranger find them too.
- **A clone can spend behind the wallet's back.** A wallet that may have been copied has to ask whether its coins, or *notes*, are still unspent. If even a server with unlimited computation must not learn which spend the wallet cares about, the answer has to say something about every spend.
- **A peer can replay a session.** Parties to a joint payment can hide their amounts under one-time pads. If a party can be rerun with the same randomness, the protocol must keep its peers from putting two different questions about one pad and solving for it.

These lead to five groups of results, none of which uses a hardness assumption.

1. **History saves nothing.** Suppose that a repeat payer's transaction can be told from a newcomer's with advantage at most $\varepsilon$. Then turning $N$ payments into first contacts moves any efficient test of the ledger by at most $N\varepsilon$, so repeat payments are as long as first ones (Theorem 2 and Corollary 3). Now suppose that a first contact is one message, made from the address alone, that delivers a secret and hides its payee. Suppose also that no *helper*, such as a server that indexes the chain for wallets, holds a secret or takes registrations from payees. Then that message is the ciphertext of a one-way KEM whose ciphertexts hide their public key, and the address is that key (Proposition 4).
2. **Something must be kept for each payment.** To recover the secrets of $N$ independent one-message payments takes about $127N$ stored bits or more, if an address holder can guess each secret with probability at most $2^{-128}$, on average over the payees (Theorem 5). This is little: a 32-byte note commitment already meets it, and no size of ciphertext is forced.
3. **The usual indexes cannot replace a scan.** Again take one message made from the address alone, with no registration and no helper secret. If a payment carries $\ell$ public tags and the wallet looks up $q$, with few misses and few false hits, then an address holder recognizes payments with advantage about $1/(2q\ell)$ or more. If payees are to stay hidden, and a public rule with an independent salt sorts each of $N$ payments into a few cells of a table, at most $\kappa$ to a cell, then the wallet must read about $N/(2\kappa)$ cells (Theorem 7). Exact linear tests and, asymptotically, a constant number of fixed reads have bounds of the same kind (Theorems 8 and 9). If addresses are drawn at random and unlinkable, the bounds for tags and rules that read a single payment survive interaction among senders and short-lived helpers, so long as the payee stays silent (Theorem 11).
4. **Asking whether a note is spent costs bits for every spend.** Let a wallet search $n$ independent nullifiers, the values that spends publish, while hiding perfectly, from servers that collude, which of them is its own. They may learn whether one is. Let it never miss a spend, and raise a false alarm with a small probability $\varepsilon$. On average it downloads at least $(n-1)\log_2(1/\varepsilon)$ bits if the note is spent, and about $1.44n$ bits if it is not. If the nullifier is ever shown and must not be linked to the search, an unspent note costs $n\log_2(1/\varepsilon)$ bits too. These bounds are asymptotically tight, for sessions with an enormous upload and servers that answer truthfully (Theorem 13 and Proposition 14). With negligible errors and computational privacy, a mean download of $O(n\log\lambda)$ bits for a spent note, where $\lambda$ is the security parameter, implies oblivious transfer (Theorem 15). And if the wallet privately fetches one row of a table, a server that can spoil rows and see the resulting failure learns something about which row it was (Proposition 18).
5. **Joint payments cost turns and commitments.** If each of $m$ parties approves all parts of a transaction, they need $2m-1$ *turns*, in each of which one party reads and then sends, and that many suffice (Proposition 19). Hiding from all the others how each pair splits its total, with linear pads and under replay, takes $\binom{m}{2}$ commitments or checks, in a class of protocols defined by axioms (Theorem 20). Shorter arguments bound the cost of canceling forgotten transactions, what an approval can promise about ciphertexts that no honest party has hashed, and the data that a shared account needs beside its members' seeds (Theorem 21, Lemma 22 and Theorem 23).

The table sets the bounds beside a concrete design. The [cell design](../systems/cell-design.md) builds each transaction from identical units with one ciphertext each, and its [scanning wallet](scan-stateless-wallet.md) tries to decrypt every payment, here with ML-KEM-1024. A pair of figures is for 100 or 50,000 transactions per second, each with one ciphertext and two independent nullifiers. An epoch is 4,096 blocks. Sections B.2 and E derive the bounds' values.

| | Lower bound, in its class | Cell design, with ML-KEM-1024 |
|-|-|-|
| Scan, per day | Table cells read, times $\kappa$: about 4.3 million or 2.2 billion, which is half the payments. No bound on bytes | Every payment: 15.4 GB or 7.7 TB |
| Ciphertext | A first contact's length in every transaction; 127 bits of each payment stored | 1,616 bytes |
| Address | A KEM key, of no forced size | 1,667 bytes; a wallet's addresses fall into 8 linkable classes |
| Status of a note, per epoch | 0.31 or 154 GB at a false-alarm rate of $2^{-40}$; 11 MB or 5.5 GB for an unspent note whose nullifier is never shown | Comes with the scan |
| Joint payment | $2m-1$ turns; $\binom{m}{2}$ commitments or checks to hide amounts | $3m-2$ turns, by a sketch; net amounts are not hidden from the other parties |

That scan reads 1,784 bytes per transaction, which is 216 more than ML-KEM's ciphertext. ML-KEM-768 cuts it to 1,304 bytes (11.3 GB or 5.6 TB per day), and ML-KEM-512 to 984 (8.5 GB or 4.3 TB). The design's ciphertext, which is ML-KEM's with 48 bytes added, then takes 1,136 or 816 bytes. Its address, which is ML-KEM's key with 99 bytes added, takes 1,283 or 899.

Tachyon's wallet keeps state, so it lies outside our model. It knows which notes it has spent, and a *sync service*, which holds no key, extends the proof that a note is unspent.

Each hypothesis also suggests a way around its bound. The scan bounds leave room for payees who register or respond, and for tables in which every payment affects the same cell. [Keyless message detection](../delivery/keyless-message-detection.md) takes that last route, in theory, and under its assumptions rules out any general lower bound of $N^{\Omega(1)}$ reads for readers that show a rounded count of their receipts. The download bounds leave room for computational privacy, and for servers that do not collude. Section F sketches further routes, and lists what is open.

## A. Statelessness, notation and one tool

**Statelessness.** A wallet may be split into a *device*, which holds the seed and asks for the user's *approval*, and a *host*, the computer that drives it. An algorithm of a wallet, host or device is *stateless* if the distribution of its output depends only on keys, the chain so far, the user's request and fresh randomness. A read that resumes from a cached height has the block range in its request. So a restored copy, a rolled-back copy and a *clone* that runs alongside all behave just as the original would.

We use this in four ways. Two addresses of one wallet are independent given its key (Section B). An attacker can be given a wallet's payments as an oracle, on any ledger (Theorem 2). A wallet that asks about a note knows nothing of what a clone has spent or shown (Lemma 12). And a restored host knows nothing of earlier approvals (Theorem 21). Only Theorem 20 needs more, namely that a session's memory and randomness can be replayed.

**Attackers.** Honest parties are classical, and so are the distinguishers that our proofs build. A scheme that is private against quantum distinguishers of the same resources is private against these, so the lower bounds apply to it. Theorem 2 and Proposition 4 also hold with quantum tests throughout, by [the one-run lift](../../12-quantum-proofs.md), since the first runs its test once and the second leaves its games unchanged. Lemma 22 has a form for quantum queries. The other statements that start from an arbitrary attacker or conclude security are for classical attackers. They include Theorem 15 and the sketches of Section F.

**Notation.** $H$, $I$ and $\mathrm{KL}$ are entropy, mutual information and relative entropy, in bits, and $\mathrm{TV}$ is total variation distance. All spaces are finite. The entropy of a biased bit, and the relative entropy of two biased bits, are

```math
h(x)=-x\log_2x-(1-x)\log_2(1-x),\qquad d(a\Vert b)=a\log_2\frac{a}{b}+(1-a)\log_2\frac{1-a}{1-b}.
```

We write $\bar{h}(x)=h(\min(x,1/2))$, which is concave and non-decreasing. The *advantage* of a distinguisher is the absolute difference between its probabilities of outputting 0 in two worlds. The security parameter is $\lambda$, and other letters are local to their section.

Besides the chain rule and data processing, we use three standard facts. Pinsker's inequality says that $\mathrm{TV}\le\sqrt{\mathrm{KL}\ln 2/2}$. Fano's says that $H(X\mid V)\le\bar{h}(s)$ if a bit $X$ can be guessed from $V$ with error probability $s$. And a message must make separate room for what it says about independent things: if $X_1,\ldots,X_n$ are independent given $Z$, then $\sum_iI(X_i;Y\mid Z)\le I(X_1\ldots X_n;Y\mid Z)$.

Our one tool turns a test into bits. Suppose that a test always passes on a real pair $(X,Y)$, but passes with probability $2^{-40}$ when $X$ and $Y$ are drawn independently. Then $Y$ holds at least 40 bits about $X$.

**Lemma 1 (binary test).** Let a randomized test pass with probability at least $a$ under a distribution $P$, and at most $`b<a`$ under a distribution $Q$. Then

```math
\mathrm{KL}(P\Vert Q)\ge d(a\Vert b)\ge a\log_2\frac{1}{b}-1.
```

In particular, if $P$ is the distribution of $(X,Y,Z)$ and $`Q=P_ZP_{X\mid Z}P_{Y\mid Z}`$, then $I(X;Y\mid Z)\ge d(a\Vert b)$.

*Proof.* Data processing gives $\mathrm{KL}(P\Vert Q)\ge d(a'\Vert b')$ for the true probabilities of passing, $a'\ge a>b\ge b'$. Wherever its first argument exceeds its second, $d$ increases in the first and decreases in the second, so $d(a'\Vert b')\ge d(a\Vert b)$. Finally, $d(a\Vert b)=-h(a)+a\log_2\frac{1}{b}+(1-a)\log_2\frac{1}{1-b}$, and $h(a)\le 1$. ∎

## B. Delivery

To [deliver a payment](../../09-delivery.md) is to get its secrets to the payee over the public chain, without showing who the payee is. In Zerocash, [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) attach a ciphertext to each output and let the wallet *scan*, by trying to decrypt every one. Sapling and Orchard do the same. We ask whether a stateless wallet can avoid the ciphertext, and then whether it can avoid the scan.

### B.1 The model

A scheme has a public setup $\sigma$, which may contain a random oracle, and five algorithms, all randomized and stateless.

- $\mathsf{Gen}$ draws a wallet key $k$. This determines an *incoming viewing key*, for reading payments to the wallet.
- $\mathsf{Addr}(k)$ draws an address.
- $\mathsf{Tx}(q;k,\mathcal{L})$ draws the transaction that wallet $k$ posts on the ledger $\mathcal{L}$. The *request* $q$ lists payees' addresses, and the contents that each is to receive.
- $\mathsf{Pre}(\mathcal{L})$ is the preprocessing that a server or other *helper* might do. It builds tables of *cells*, which include the ledger itself.
- $\mathsf{Find}(k)$ looks for the wallet's payments. Each cell that it reads is a *probe*.

We model only the data for delivery, and leave funding aside: a request fixes the number of inputs, and any wallet can make any request. A scheme has *no helper secret* if anyone can run $\mathsf{Pre}$, and *no registration* if $\mathsf{Pre}$ receives nothing from payees.

The simplest payment comes from a *fresh* payer, a new key from $\mathsf{Gen}$ that is used once. Let a fresh payer pay one address $a$, with contents from a fixed distribution. The scheme is *one-message* if this transaction depends only on $\sigma$, $a$ and the payer's randomness. We then call it an *envelope*, and write it $\mathsf{Send}(a)$.

To measure a scan, we show the wallet a *board* with $N$ slots, each holding an envelope. An envelope is *foreign* if it goes to an address of a new wallet that occurs nowhere else, and a *foreign board* holds only these. An *own board* has $\mathsf{Send}(\mathsf{Addr}(k))$ in one slot and foreign envelopes in the rest. $\mathsf{Find}$ *has error* $\delta$ if it reports a payment with probability at most $\delta$ on a foreign board, and at least $1-\delta$ on an own board with a uniform slot. Every envelope here is honestly made, so the bounds hold even if nobody attacks the scan.

An envelope should not show whom it pays. In the game of **key privacy**, we draw two keys $k_0,k_1$ from $\mathsf{Gen}$, and their addresses $`a_{\beta}=\mathsf{Addr}(k_{\beta})`$. The distinguisher gets $(\sigma,a_0,a_1)$ and $`\mathsf{Send}(a_{\beta})`$, and tries to tell $\beta=0$ from $\beta=1$. We write $\varepsilon_K$ for a bound on its advantage. Like every such bound below, it is for distinguishers of the running time named in the statement that uses it.

**Envelopes that read the chain.** "One-message" is a real restriction, because a stateless payer may read the chain and $\mathsf{Send}$ does not. An envelope with a label taken from a height, an epoch, a block hash or an anchor (a recent root of the tree of notes) is outside Corollary 3(c), Proposition 4, Theorem 5, Lemma 6 and Theorems 7 to 9. If later envelopes read earlier ones, we can no longer change a single slot, as the proofs of Theorems 7(c) and 9 do.

We can still count a common prefix of the chain as part of $\sigma$, with wallets drawn independently of it. That gives these statements for the envelopes of one block, 7,500 or 3.75 million at our two loads, but we do not know how to add them up over blocks. Do they extend to envelopes whose labels are public, and independent of the wallets and the board? The scanning wallet in the table above labels a payment's ciphertext with a hash of a nonce, the output's position in its unit and the nullifier of the input beside it. With fresh randomness and a random oracle the nonce is uniform. So on one branch of the consensus rules the labeled ciphertext is one-message, if we set funding aside as the model does and count that nullifier among the payer's randomness. The anchor and the proof beside it read the chain, and so does the label of a newly minted note.

### B.2 History saves nothing

A stateless payer might find its own earlier payment on the chain, rebuild the key that it shares with the payee, and leave the ciphertext out. But its transaction is then shorter than a newcomer's, and everyone can see that it is a repeat. Suppose that a scheme promises that nobody can see this. We can apply the promise to one transaction after another, until every payer on the ledger is a newcomer. Any cost that we can measure on that ledger is then a cost of the real one.

The promise comes in several strengths. In each game below, a challenger holds the wallets. Before and after one challenge, the distinguisher may create wallets, ask for addresses, ask for $\mathsf{Tx}(q;k_P,\mathcal{L})$ with any wallet $P$, request and ledger, ask for $\mathsf{Pre}(\mathcal{L})$, and reveal keys as the game allows.

- **One shape per request**, $\varepsilon_S$, hides repeats from outsiders. The challenge $(P,q,\mathcal{L})$ returns either $\mathsf{Tx}(q;k_P,\mathcal{L})$ or the transaction of a fresh payer on the same $q$. The payer and the payees of $q$ are never revealed.
- **Payer anonymity**, $\varepsilon_P$, hides them from the payee too. The challenge is the same, but all incoming viewing keys may be revealed, and so may the full keys of all wallets except $P$.
- **Shape only**, $`\varepsilon_{S'}`$, asks only that a transaction look like some newcomer's. It is the first game, except that the fresh payer makes the request $\Phi(q)$, for a fixed efficient map $\Phi$ that keeps the public shape and may drop payees.
- **Key privacy with oracles**, $\varepsilon_K^{+}$, hides the payee in the same setting. The challenge names two unrevealed wallets, an address of each, a ledger, and a request with one payee left blank. It returns the transaction of a fresh payer, with address number $\beta$ in the blank.

All the oracles stay available after the challenge, so these games ask more than our informal goals of [reusable, unlinkable addresses](../../goals.md#r41) and [one shape for transactions](../../goals.md#r45).

A *history* is a list of $N$ pairs $(P_j,q_j)$, each a payer and a request, over named wallets and their addresses. Its ledger grows as $`\mathcal{L}_j=\mathcal{L}_{j-1}\Vert\mathsf{Tx}(q_j;k_{P_j},\mathcal{L}_{j-1})`$. In the theorem, $G$ is the thing measured, such as whether the ledger fits in a gigabyte or whether one wallet's search succeeds.

**Theorem 2 (collapse).** Fix a history and a wallet $w$. Let $G\in[0,1]$ be an efficient function of $`\mathcal{L}_N`$, $`\mathsf{Pre}(\mathcal{L}_N)`$ and $k_w$. Distinguishers run in the time of building the ledger and evaluating $G$, with one call to $\mathsf{Pre}$.

(a) Giving a fresh payer to every transaction that is neither from nor to $w$ moves $`\mathrm{E}\,G`$ by at most $N\varepsilon_S$.

(b) Giving a fresh payer to every transaction that is not from $w$ moves $`\mathrm{E}\,G`$ by at most $N\varepsilon_P$, even if $G$ also reads the incoming viewing keys of all the named wallets.

(c) Let $G$ read no key but $k_w$. After (a) or (b), replacing every payee other than $w$ in the changed transactions by a new wallet, a different one for each output, moves $`\mathrm{E}\,G`$ by at most $N_o\varepsilon_K^{+}$, where $N_o$ is the number of outputs replaced.

(d) Statement (a) holds with $`\varepsilon_{S'}`$ if the fresh payers make the requests $\Phi(q_j)$.

*Proof.* (a) Call a transaction *eligible* if it is neither from nor to $w$. In hybrid $j$, the eligible transactions after the $`j`$th have fresh payers. Hybrid $N$ is the real history, and hybrid 0 is the target. Hybrids $j$ and $j-1$ are equal unless transaction $j$ is eligible, and in that case we build a distinguisher.

It creates the wallets and addresses through the oracles, and reveals only $w$. It gets the transactions before $j$ from the oracle, and submits $`(P_j,q_j,\mathcal{L}_{j-1})`$ as its challenge, which is allowed because $w$ is neither the payer nor a payee. It builds the later eligible transactions with fresh keys of its own, and gets the other later ones from the oracle. Since $\mathsf{Tx}$ is stateless, the oracle's answers are distributed as in the history. Finally it asks for $\mathsf{Pre}$, and outputs 0 with probability $G$. The two worlds of the game are the two hybrids.

(b) Do the same, with every transaction that is not from $w$ eligible. The game allows the extra keys.

(c) Replace one output at a time. The challenge names the true payee, a wallet created for this output, and the request with all other payees as in the current hybrid. Neither wallet is revealed, and their other addresses and payments come from the oracles.

(d) Do as in (a), with $\Phi(q_j)$ in the replaced transactions. ∎

Part (d) compares whole transactions. So if only the shape is hidden, a transaction may still pay several repeat payees and carry just one ciphertext, as Section F sketches. Under either of the stronger promises, a ledger is no smaller for being full of old acquaintances, a repeat payment is no shorter than a first one, and a wallet that watches for new payers gains nothing from other people's repeats.

**Corollary 3 (repeats cost as much as first contacts).** Put $\varepsilon=\min(\varepsilon_S,\varepsilon_P)$.

(a) For every $s$, the probability that the ledger, the tables, or any efficient pruning of them has at most $s$ bits is within $N\varepsilon$ of its value when all payers are fresh.

(b) Take an efficiently testable public property of transactions, such as carrying some field or having at least $s$ bits. Let $\mathcal{L}$ be the ledger of a fixed history, and take probabilities over it too. If a fresh payer's transaction on request $q$ and ledger $\mathcal{L}$ has the property with probability $1-\delta$, then a repeat payer's transaction on the same $q$ and $\mathcal{L}$ has it with probability at least $1-\delta-\varepsilon$, with $\varepsilon$ for the time of building $\mathcal{L}$ and one test.

(c) Take a one-message scheme, and a history that does not involve $w$ and whose requests each have one payee and contents from the fixed distribution. Suppose that $\mathsf{Find}(k_w)$, stopped after $t$ probes, errs with probability at most $\delta$ on this history, and also on the history in which a uniform slot is replaced by a fresh payment to $w$. Then it has error $\delta+N(\varepsilon+\varepsilon_K^{+})$ on boards.

*Proof.* (a) Take for $w$ a wallet outside the history, and for $G$ the indicator of the event. (b) A distinguisher in either game builds $\mathcal{L}$ through the oracles, and runs the test on its challenge. (c) Let $G$ indicate that $\mathsf{Find}$ reports a payment. After Theorem 2(a) or (b), and then (c), every slot but the payment to $w$ holds a foreign envelope. Average over the slot. ∎

Part (c) is why it will be enough to study boards. The corollary covers the running time of $\mathsf{Pre}$ only if the distinguisher can see that time. A scheme is also free to let first contacts show.

What, then, does a first contact cost? The wallet may need a whole board and its tables in order to read one envelope, so it is not obvious that an envelope is a ciphertext. But if anyone can build the tables, the wallet can make up the rest of the board itself.

**Proposition 4 (an address is a KEM key).** Take a one-message scheme with no helper secret and no registration. Let $\mathsf{Send}(a)$ also give the payer a secret $K$. Let the wallet output $K$ with probability $1-\delta$ on an own board with a uniform slot, and let $\varepsilon_W$ bound the probability of computing $K$ from $(\sigma,a,\mathsf{Send}(a))$. Then there is a KEM whose public key is the address and whose ciphertext is the envelope, with error $\delta$, and with one-wayness $\varepsilon_W$ and anonymity $\varepsilon_K$ under passive attack, against attackers of the same running times. In the anonymity game the distinguisher gets both public keys and the ciphertext, but not $K$.

*Proof.* Key generation outputs $(a,k)$, and encapsulation is $\mathsf{Send}(a)$. Decapsulation puts the ciphertext in a uniform slot and fills the other slots with foreign envelopes of its own making. This is an own board, on which it runs $\mathsf{Pre}$ and then the wallet. The KEM's two security games are exactly those of the hypotheses. ∎

So the address and the envelope are at least as long as the key and the ciphertext of some KEM that is anonymous in this sense. By Corollary 3(b), a repeat transaction on the same request exceeds any given length as often as that ciphertext does, to within $\varepsilon$. This is a reduction, and it gives no number of bytes. [Mizuno and Emura](https://eprint.iacr.org/2026/922) prove a result in the same spirit, by building public-key encryption from signatures for stealth addresses.

Proposition 4 also shows that a random oracle alone gives at most quadratic security. The messages $a$ and $\mathsf{Send}(a)$ form a key agreement, and [Barak and Mahmoody](https://eprint.iacr.org/2008/032) show that one built from only a random oracle cannot resist a number of queries quadratic in the honest parties' count. That count includes making the $N-1$ filler envelopes, unless an envelope can be opened alone.

An envelope has to be posted, but it might be compressed or pruned afterward. How much has to stay? Anyone who holds the address can *resample*: run $\mathsf{Send}$ again, and hope to draw the same secret. If that rarely works, the secret has entropy even to someone who knows the payee's key, and whatever is stored has to carry that entropy.

**Theorem 5 (entropy bound).** Take $N$ one-message sends by fresh payers to any wallets, with independent randomness $r_i$, which includes the payer's key. Send $i$ defines a secret $K_i$, a function of $(\sigma,a_i,r_i)$. Suppose that a second draw of $r_i$ gives the same $K_i$ with probability at most $\varepsilon_R$, over $\sigma$, the wallets, the addresses and both draws. Let $Y$ be any $b$-bit string, which may depend on the sends in any way. If an algorithm given $Y$, $\sigma$ and all the payees' keys outputs $(K_1,\ldots,K_N)$ with probability $1-N\delta$, then for every $`0<\zeta<1-N\delta`$,

```math
b\ge N\log_2\frac{\zeta}{\varepsilon_R}-2\log_2\frac{1}{1-N\delta-\zeta}.
```

*Proof.* Let $W$ consist of the setup, the payees' keys, the addresses and the algorithm's randomness. Given $W$ the $K_i$ are independent. Let $c_i(W)$ be their collision probabilities, so that $`\mathrm{E}\,c_i\le\varepsilon_R`$. By Markov's inequality, the mean of the $c_i(W)$ over $i$ exceeds $\varepsilon_R/\zeta$ with probability at most $\zeta$. Otherwise $\prod_ic_i\le(\varepsilon_R/\zeta)^N$, since a geometric mean is at most the arithmetic mean.

Given $W$, the algorithm's output ranges over a set $S$ of at most $2^b$ tuples. By Cauchy–Schwarz, $\Pr[(K_1,\ldots,K_N)\in S\mid W]\le\sqrt{2^b\prod_ic_i}$. Hence $1-N\delta\le\zeta+\sqrt{2^b(\varepsilon_R/\zeta)^N}$, and we take logarithms. ∎

Resampling is one way to compute the secret. So if each payee comes from $\mathsf{Gen}$ and each address from $\mathsf{Addr}$, the $\varepsilon_W$ of Proposition 4 can serve as $\varepsilon_R$. With $\zeta=1/2$ and $N\delta$ small, the bound is 127 bits per send at $\varepsilon_R=2^{-128}$, and 255 at $2^{-256}$, less about 2 bits in all. Every stored bit counts toward $b$, so a 32-byte note commitment can meet it alone. The bound is per independent send, however many outputs that has, and it does not cover secrets that are made by helpers or fixed in a second message.

### B.3 The work of a scan

In this section the scheme is one-message and has no helper secret. Try the obvious shortcut: the wallet has a thousand tags of its own, each envelope to it carries one of them, and it looks those up instead of scanning. A payer has to produce a valid tag from the address alone, so anyone who holds the address can. An attacker makes a million envelopes, posts none, and lists their tags. A real payment to that address is just one more sample from the same distribution, so its tag is missing from the list with probability at most a thousandth. It does not matter how cleverly the tags are derived. [Aronesty et al.](https://eprint.iacr.org/2022/071) point out a similar obstacle in public-key searchable encryption, where anyone can index a word and try a search token on it.

The general form of this argument needs only two samples. Describe each envelope by a public vector of features, such as the indicator of its tags. If the mean of that vector depended much on the address, an envelope would tend to resemble another to the same address, and an inner product would show it. So key privacy forces a typical address to have nearly the same mean as everyone else. Statisticians know this as the linear kernel two-sample test. The features may depend on side data $\omega$, such as a salt or the rest of the board.

**Lemma 6 (variance and margin).** Let $\omega$ be data that contains $\sigma$ and, given $\sigma$, is independent of the challenge wallets. It is sampled by the distinguisher or fixed as advice. Let $`f_{\omega}`$ map envelopes into the unit ball of a real inner-product space. Put $`\mu_{\omega}(a)=\mathrm{E}f_{\omega}(\mathsf{Send}(a))`$, and let $`m_{\omega}`$ be its mean over a new wallet $k$ and its address $a$. Let $\varepsilon_K$ hold for the time of sampling $\omega$, two sends, three evaluations of $`f_{\omega}`$ and two inner products.

(a) $`\mathrm{E}\Vert\mu_{\omega}(a)-m_{\omega}\Vert^2\le 2\varepsilon_K`$.

(b) If $`f_{\omega}\in[0,1]`$, and $\mathcal{K}$ is an event on $(\omega,k,a)$ of probability $p$, then $`|\mathrm{E}[\mu_{\omega}(a)-m_{\omega}\mid\mathcal{K}]|\le\sqrt{\varepsilon_K/(2p)}`$.

(c) Let $\psi$ be any random vector with $\Vert\psi\Vert\le 1$, jointly distributed with $(\omega,k,a)$. Let $c=\mathsf{Send}(a)$ and a foreign envelope $c'$ be drawn afterward, with fresh randomness. Then

```math
\mathrm{E}\langle\psi,f_{\omega}(c)\rangle-\mathrm{E}\langle\psi,f_{\omega}(c')\rangle\le\sqrt{2\varepsilon_K}.
```

*Proof.* (a) Given the challenge $c$, draw $\omega$, $x_0=\mathsf{Send}(a_0)$ and $x_1=\mathsf{Send}(a_1)$. Lean toward whichever of the two is more like $c$, by outputting 0 with probability

```math
\frac{1}{2}+\frac{1}{4}\langle f_{\omega}(c),f_{\omega}(x_0)-f_{\omega}(x_1)\rangle.
```

The inner product lies in $[-2,2]$, so this is a probability. Write $`\mu_{\beta}=\mu_{\omega}(a_{\beta})`$. Given $(\omega,a_0,a_1)$ the three envelopes are independent, so the output is 0 with probability $`\frac{1}{2}+\frac{1}{4}\langle\mu_{\beta},\mu_0-\mu_1\rangle`$. The advantage is therefore $\frac{1}{4}\mathrm{E}\Vert\mu_0-\mu_1\Vert^2$. Given $\omega$, the vectors $\mu_0$ and $\mu_1$ are independent with mean $`m_{\omega}`$, so this equals $\frac{1}{2}\mathrm{E}\Vert\mu-m\Vert^2$, where we abbreviate $`\mu=\mu_{\omega}(a)`$ and $`m=m_{\omega}`$.

(b) Applying (a) to $2f-1$ gives $\mathrm{E}(\mu-m)^2\le\varepsilon_K/2$. By Cauchy–Schwarz, $`|\mathrm{E}[1_{\mathcal{K}}(\mu-m)]|\le\sqrt{p\,\varepsilon_K/2}`$. Divide by $p$.

(c) The difference is $\mathrm{E}\langle\psi,\mu-m\rangle\le\mathrm{E}\Vert\mu-m\Vert\le\sqrt{2\varepsilon_K}$. ∎

The useful feature of (c) is that the distinguisher never computes $\psi$, which may depend on the wallet's secret key in any way at all. If some such vector separates own envelopes from foreign ones by a mean *margin* $\rho$, then $\varepsilon_K\ge\rho^2/2$. Only the features have to be public and independent of wallet keys, so features that depend on keys held by a server are not covered.

We now apply this to two kinds of index. One is a lookup by tags, where $\psi$ marks the tags that the wallet looks up. The other is a table in which each envelope goes to a few cells by a public rule, where $\psi$ marks the cells that the wallet probes. We call such a table a *placement*. Hash tables with chaining, Bloom filters, invertible lookup tables, locality-sensitive hashing and public buckets are all placements.

A placement has a salt $\nu$ and a public efficient map $L(c,i,\nu)$, which sends every envelope $c$ and slot $i$ to a set of at most $\ell$ cells. The content of cell $x$ is any function of $(\sigma,\nu,x)$ and of the pairs $(i,c_i)$ on the board with $x\in L(c_i,i,\nu)$. The number of those pairs is the cell's *occupancy*. The salt must be of one of two kinds. Either it can be sampled, and is independent of the wallets and the board given $\sigma$. Or it is the hash of the board under a separate random oracle, which is not part of $\sigma$ and which no algorithm queries otherwise.

Why should a placement need many probes? Take a foreign board, and put the wallet's envelope in a random slot. The wallet can notice only if it probes a cell that the old envelope left, or one that the new envelope entered. With at most $\kappa$ envelopes to a cell, $t$ probes see at most $t\kappa$ of the $N$ slots, so the first has probability at most $t\kappa/N$. By Lemma 6, the new envelope is hardly more likely than a foreign one to enter a probed cell, so the second has about the same bound. The two together must be nearly certain.

**Theorem 7 (lookups and placements).**

(a) Let each envelope $c$ have a public set $\mathsf{Tag}(c)$ of at most $\ell$ strings. Let the wallet look up a set $Q$ of at most $q$ strings, which is any function of $(\sigma,k,a)$ and of data independent of the payer's randomness. Suppose that $\mathsf{Tag}(\mathsf{Send}(a))$ meets $Q$ with probability $1-\delta$, and that $\mathrm{E}|\mathsf{Tag}(c')\cap Q|\le p\le 1-\delta$ for a foreign envelope $c'$. Then, for the time of two sends and three evaluations of $\mathsf{Tag}$,

```math
\varepsilon_K\ge\frac{(1-\delta-p)^2}{2q\ell}.
```

(b) If also $\ell=1$, then $\varepsilon_K\ge 1-\frac{q}{J+1}-p-(J+1)\delta$ for the time of $J$ sends and $J+1$ evaluations of $\mathsf{Tag}$.

(c) In a placement, let $\mathsf{Find}(k,\nu)$ make at most $t$ adaptive probes and have error $\delta$. Call $(\sigma,\nu,B)$ *good* if every cell has occupancy at most $\kappa$ on the board $B$, and mean occupancy at most $\kappa$ over foreign boards given $(\sigma,\nu)$. Suppose that foreign boards are good with probability $1-\gamma$. Then, for the time of sampling $\nu$, two sends and three evaluations of $L$,

```math
\frac{2t\kappa}{N}\ge 1-2\delta-\gamma-\sqrt{2\varepsilon_Kt\ell}.
```

*Proof.* (a) Use Lemma 6(c) with $`f(c)=1_{\mathsf{Tag}(c)}/\sqrt{\ell}`$ and $\psi=1_Q/\sqrt{q}$. The inner product is $|\mathsf{Tag}(c)\cap Q|/\sqrt{q\ell}$, so the means differ by at least $(1-\delta-p)/\sqrt{q\ell}$.

(b) This is the attack with which we began. Draw $J$ envelopes to $a_0$, and output 0 if the challenge's tag is among their tags. Let $Q$ be the set of wallet $k_0$. If $\beta=0$, the $J+1$ envelopes are exchangeable given $(a_0,Q)$, and at most $q$ of them have a tag that lies in $Q$ and occurs only once. So the output is 0 except with probability $\delta+q/(J+1)$. If $\beta=1$, output 0 needs the challenge's tag to be in $Q$ or a drawn tag to be outside it, which has probability at most $p+J\delta$.

(c) First, we may treat the salt as drawn in advance. If it is the hash of the board, then the wallets, the board and all randomness are independent of the separate oracle, so the salt is uniform and independent of them. This holds on foreign boards and on own boards. Our hypotheses concern those two distributions separately, so we may couple them with one salt.

Draw $\nu$, $k$, $a$, the randomness of $\mathsf{Find}$, a foreign board $B$, a uniform slot $i$ and $c=\mathsf{Send}(a)$. Let $B'$ be the own board that results from putting $c$ in slot $i$, and let $R$ be the set of cells probed on $B$. With probability at least $1-2\delta-\gamma$, the triple $(\sigma,\nu,B)$ is good and the runs on $B$ and $B'$ give different outputs. The two runs agree until a probed cell differs, so in that event $R$ meets $L(c_i,i,\nu)$ or $L(c,i,\nu)$.

On a good board, at most $t\kappa$ slots are placed in $R$, and $i$ is independent of $(B,R)$. So the first case has probability at most $t\kappa/N$. For the second, take $\omega=(\sigma,\nu,i)$, $`f_{\omega}(c)=1_{L(c,i,\nu)}/\sqrt{\ell}`$ and $`\psi=1_{\mathrm{good}}1_R/\sqrt{t}`$. With a new foreign envelope $c'$, Lemma 6(c) bounds its probability by

```math
\mathrm{E}\big[1_{\mathrm{good}}|L(c',i,\nu)\cap R|\big]+\sqrt{2\varepsilon_Kt\ell}.
```

Given $(\sigma,\nu,B,R)$, the mean of $|L(c',i,\nu)\cap R|$ over $(i,c')$ is $`\frac{1}{N}\sum_{x\in R}\sum_i\Pr[x\in L(c',i,\nu)]`$. The inner sum is the mean occupancy of $x$, so the first term is at most $t\kappa/N$. ∎

When the errors and $\varepsilon_Kt\ell$ are small, part (c) says that $t\kappa$ is at least about $N/2$. The plain scan has $\ell=\kappa=1$ and $t=N$, so it is within about a factor of 2 of the best placement by this measure. [Madathil et al.](https://eprint.iacr.org/2021/853) discuss this linear cost in motivating private signaling. [Damgård and Østergaard](https://eprint.iacr.org/2006/234) prove a bound of the same flavor for private RFID tags with independent symmetric keys, whose reader must try nearly every key.

The theorem leaves room in several ways.

- *False hits give cover.* A large $p$ weakens (a) and (b). [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089) use false hits for a related purpose in fuzzy message detection, to hide payments from a server that tests every message with a detection key.
- *Someone else can do the work.* Part (c) counts envelopes in probed cells, not bits, and the probes of a server that holds a detection key count as probes of $\mathsf{Find}$. The wallet's own download can be small, as in [Liu and Tromer's](https://eprint.iacr.org/2021/1256) oblivious message retrieval.
- *Cells can be heavy.* Part (c) is vacuous for *heavy* cells, those with $\kappa\ge N/(2t)$. [Shuhan, Baldimtsi and Ateniese](https://eprint.iacr.org/2026/1975) give each registered wallet an encrypted inbox, which every send updates and one probe reads. Appendix D of Madathil et al. has a related idea.

Resampling works even when an envelope shows no tag. Suppose that a wallet's envelopes are marked by lying in a secret subspace. An attacker who makes enough of them spans nearly all of the subspace that is ever used, and can then recognize them nearly as well as the wallet can.

**Theorem 8 (exact linear tests).** Let $\varphi$ be a public map from envelopes to $F^s$, where $F$ is a field. Let wallet $k$ accept $c$ exactly when $\langle\psi_j(k),\varphi(c)\rangle=0$ for all $j$ in an index set that depends only on $k$. If own envelopes pass with probability $1-\delta$, and foreign ones with probability at most $p$, then $\varepsilon_K\ge 1-\frac{s}{J+1}-p-J\delta$ for the time of $J$ sends, $J+1$ evaluations of $\varphi$ and one Gaussian elimination.

*Proof.* Draw envelopes $x_1,\ldots,x_J$ to $a_0$, and output 0 if the challenge's $\varphi(c)$ is in the span of the $\varphi(x_i)$. In any list of vectors, those outside the span of all the others are linearly independent, so there are at most $s$ of them. If $\beta=0$ the $J+1$ vectors are exchangeable, so the output is 0 except with probability $s/(J+1)$. If $\beta=1$ and all the $x_i$ pass under $k_0$, then so does every vector in their span. So output 0 has probability at most $p+J\delta$. ∎

This proof needs the equations to be exact. Whether an index can be built on a noisy linear test is open.

Next we let the tables be anything at all, and instead fix where the wallet looks. Suppose that every wallet reads the same $b$ bits, a digest of the board. Then $N$ different wallets can each learn from that digest whether they were paid, so it has to hold about $N$ bits. If wallets read one of a few different sets of cells, we pick many wallets that happen to read the same set. Having been picked, they are no longer quite like new wallets, but Lemma 6(b) says that the tables can hardly tell.

**Theorem 9 (fixed probes, any tables).** Fix the setup, so that $\delta$ and $\varepsilon_K$ refer to it and circuits may depend on it, and assume no registration. Let the set of probed cells be a function $R(k)$ of the key alone. Let there be at most $2^{\alpha}$ such sets, each holding at most $b$ bits. Let $\varepsilon_K$ hold against circuits of the size of two sends and three runs of $\mathsf{Pre}$ and $\mathsf{Find}$. If $\mathsf{Find}$ has error $\delta$, then for every $m\le N$,

```math
b\ge m\big(1-\bar{h}(2\delta+m\sqrt{\varepsilon_K2^{\alpha}})\big).
```

If $\alpha=0$, then $b\ge N(1-\bar{h}(\delta))$, with no hypothesis on privacy.

*Proof.* We first find a set that is read often and reliably. Let $\mathrm{err}(k)$ be the mean of the two error probabilities given $k$, so that $`\mathrm{E}\,\mathrm{err}\le\delta`$. The sets of probability below $2^{-\alpha-1}$ have total mass below $1/2$, so the mean error given the remaining sets is at most $2\delta$. Hence some set $R$ has probability $p\ge 2^{-\alpha-1}$ and conditional error at most $2\delta$.

Now we write $m$ bits into a board. Draw $m$ distinct uniform slots $i_s$, independent keys $k_s$ conditioned on $R(k_s)=R$, and fair bits $\beta_s$. Slot $i_s$ holds $\mathsf{Send}(\mathsf{Addr}(k_s))$ if $\beta_s=1$, and a foreign envelope otherwise. All other slots are foreign. Reader $s$ runs $\mathsf{Find}(k_s)$, and succeeds if it reports a payment exactly when $\beta_s=1$.

Fix $s$. If the other chosen slots were foreign, reader $s$ would fail with probability at most $2\delta$. We switch them to their true distribution one at a time. For the step at slot $i_r$, let $\omega$ be everything except $k_r$ and the content of that slot, including the randomness of $\mathsf{Pre}$ and $\mathsf{Find}$. Let $`f_{\omega}(c)`$ indicate that the reader succeeds when the slot holds $c$. For each fixed $\omega$, taken as advice, apply Lemma 6(b) with $`\mathcal{K}=\{R(k)=R\}`$. The mean of $`f_{\omega}`$ moves by at most $\sqrt{\varepsilon_K/(2p)}\le\sqrt{\varepsilon_K2^{\alpha}}$ when $\beta_r=1$, and not at all when $\beta_r=0$. So reader $s$ fails with probability at most $u=2\delta+m\sqrt{\varepsilon_K2^{\alpha}}$.

Finally we read the bits back. Let $V$ be the content of $R$, and let $Z$ be the keys and the readers' randomness. The bits are fair and independent given $Z$, and each reader's output is a function of $(V,Z)$. By Fano's inequality,

```math
b\ge I(\beta;V\mid Z)\ge\sum_sI(\beta_s;V\mid Z)\ge m(1-\bar{h}(u)).
```

If $\alpha=0$ there is no conditioning, so every switched slot is still foreign for reader $s$, and we can take $u=\delta$ at $m=N$. ∎

A constant number of fixed probes into a table of polynomial size makes $2^{\alpha}$ polynomial. So with negligible $\varepsilon_K$ and $\delta$, the probed cells must hold $b\ge N(1-o(1))$ bits. At concrete sizes the factor $2^{\alpha}$ soon bites, and the theorem reaches only one to five probes (Section E).

If $\sigma$ holds a random oracle, the advice $\omega$ depends on it, and the usual proofs of key privacy in that model do not cover such advice. A distinguisher that is given only the $\alpha$ bits that name $R$ can draw $\omega$ itself. It makes a board, and finds the conditioned keys in at most $m2^{\alpha+1}$ runs of $\mathsf{Gen}$ on average, which is $2^{51}$ at $m=2^{20}$ and $\alpha=30$.

One more idea is to let the place where the wallet looks, its *locator*, depend on a whole batch of envelopes. The easy way to compute such a thing is to add up a contribution from each half of the batch, perhaps with a little noise. But suppose that a payer can compute the locator of any batch in which it made a half that pays the wallet. Then it can pair each real half with one of its own, and cancel its own contributions.

**Proposition 10 (additive locators).** Let a batch be a pair of halves $(x_0,x_1)$, and let $F(x_0,x_1)$ be a wallet's locator, in an abelian group with a norm. Suppose that $\Vert F(x_0,x_1)-g_0(x_0)-g_1(x_1)\Vert\le\beta$ for some functions $g_0,g_1$ and all halves. Suppose that whoever made a half that pays this wallet can compute $F$ on every batch that contains that half. Then every address holder can compute $F$ on every batch, to within $4\beta$.

*Proof.* It makes halves $y_0$ and $y_1$ that pay the wallet, and outputs $F(y_0,x_1)+F(x_0,y_1)-F(y_0,y_1)$. This is within $3\beta$ of $g_0(x_0)+g_1(x_1)$. ∎

### B.4 Unlinkable addresses

So far a payment has been one message. Senders might instead talk among themselves, or with helpers who hold secrets, and then the chain need not show anything that an address holder can resample. A second kind of privacy brings the bounds back. A wallet should be able to hand out many addresses that nobody can link. An attacker who holds some of them can play all the senders and helpers in its head, and a tag or a cell that payments to one wallet tend to share then links that wallet's addresses.

In the game of **address unlinkability**, with advantage $\varepsilon_A$, the distinguisher gets $\sigma$, the oracles $\mathsf{Addr}(k_0)$ and $\mathsf{Addr}(k_1)$, and one further address $`\mathsf{Addr}(k_{\beta})`$. All these addresses are drawn with the same chain and the same request, as clones would draw them. So the game is meant for addresses drawn at random. An address that is fixed by the key and an index, a label or a height would simply be issued again, which puts $\varepsilon_A$ near 1 and such a scheme outside Theorem 11. That says nothing about whether addresses with different indices can be linked.

We now allow any number of rounds among senders and helpers. The helpers are *ephemeral*: they hold fresh secrets for one period, independent of wallet keys and addresses. (Secrets that are correlated with addresses are outside all of statements 6 to 11.) There is still no registration, and the payee is *silent*, which means that the wallet sends nothing that affects what it reads.

Each slot has a fresh payer. In place of its envelope we consider its *item*, the pair $(a,r)$ of the address that it pays and its private randomness. Put $`\mathsf{Send}^{*}(k)=(\mathsf{Addr}(k),r)`$, and let $`\mathsf{Pre}^{*}`$ map $N$ items and the helpers' randomness to everything that is posted in the period. The whole interaction has become part of the preprocessing, and part (a) of the theorem carries the last section over.

Parts (b) and (c) treat something new, in which senders agree on where each payment goes. The wallet reads a few cells, one for each of $q$ *colors*, and the senders steer each payment into one of its payee's cells. With few colors, two payments to one wallet often get the same color, and so the same cell. Unless payments to different wallets share a cell about as often, an attacker who can compute the cells links the two addresses.

**Theorem 11 (interaction and ephemeral helpers).** Assume ephemeral helpers, no registration and a silent payee.

(a) Lemma 6 and Theorems 7, 8 and 9 hold with $\varepsilon_A$ for $\varepsilon_K$, items for envelopes, $`\mathsf{Send}^{*}(k)`$ for $\mathsf{Send}(a)$ and $`\mathsf{Pre}^{*}`$ for $\mathsf{Pre}$. Here $\psi$, $\mathcal{K}$ and $Q$ may depend on $k$, but not on the randomness of the address. The maps $f$, $\mathsf{Tag}$, $L$ and $\varphi$ may read the whole item, and also the helpers' randomness, which is part of $\omega$ or $\nu$.

For (b) and (c), let $\mathsf{Find}$ read a header $y$, and then the cell $T(k,y,x)$ for each color $`x<q`$. Take $g$ slots. Let each slot $i$, which pays wallet $k_i$, have a color $x_i$ and a cell $T_i$, the cell being efficiently computable from all the items and the helpers' randomness. Suppose that $T_i=T(k_i,y,x_i)$, except with probability $\delta$, whenever no wallet has more than two slots. For a uniform pair $i\ne j$, let $\chi=\Pr[T_i=T_j]$ when all the wallets are independent. Distinguishers run $`\mathsf{Pre}^{*}`$ once.

(b) If the colors are also efficiently computable and $g>q$, then $2\varepsilon_A\ge\frac{g/q-1}{g-1}-2\delta-\chi$.

(c) If a slot's color is a function of the wallet key and the randomness of the address, computable or not, then $\varepsilon_A\ge\frac{1}{q}-2\delta-\chi$.

*Proof.* (a) Every distinguisher in B.3 uses the two addresses only to draw envelopes. Here it draws an item by one call to an address oracle and an $r$ of its own, and it completes the challenge address to an item in the same way. By statelessness, the items of one wallet are independent and identically distributed given $(\sigma,k)$, which is all that those proofs use about envelopes given $a$. The helpers' randomness is independent of keys and addresses, so the distinguisher draws it or has it as advice. Since the payee is silent and unregistered, what $\mathsf{Find}$ reads is a function of the items and this randomness. Each proof now goes through with $k$ in place of $a$.

(b) The distinguisher puts an address from the oracle of $k_0$ in slot $i$, the challenge address in slot $j$, and addresses of its own new wallets elsewhere. It then runs the period. If $\beta=1$, all the wallets are independent, and the pair $(i,j)$ is independent of the run. A coloring with classes of sizes $n_x$ has $\sum_xn_x(n_x-1)\ge g^2/q-g$ ordered pairs of equal color, so $x_i=x_j$ has probability at least $\pi=\frac{g/q-1}{g-1}$.

This event can be tested, so for $\beta=0$ it has probability at least $\pi-\varepsilon_A$. Both slots then have the key $k_0$, so $T_i=T_j$ has probability at least $\pi-\varepsilon_A-2\delta$, against $\chi$ for $\beta=1$. Testing whether $T_i=T_j$ gives $\varepsilon_A\ge\pi-\varepsilon_A-2\delta-\chi$.

(c) For $\beta=0$, the two colors are independent and identically distributed on $q$ values, given $(\sigma,k_0)$. So they are equal with probability at least $1/q$. Test whether $T_i=T_j$, as before. ∎

In (a), the tags, placements and features read one item only. A placement that senders agree on is therefore covered only by Theorem 9 and by parts (b) and (c). Those two parts leave out colors that are fixed during the run and cannot be computed from its randomness. And all our scan bounds concern payments from others, not those that a wallet sends to itself.

## C. Status lookups under pruning

Spending a note publishes a *nullifier*, a value that marks the note as spent without showing which note it is. A nullifier is *static* if the note always has the same one, as in Zerocash. Tachyon's evolve from epoch to epoch, so that [validators can *prune* the old ones](../../05-sets.md). A stateless wallet does not know which of its notes a clone has spent, so it has to ask whoever still stores the nullifiers. It could download them all. How much less will do, if the server must not learn which one it is looking for?

### C.1 The model

We follow one note through one *period*, such as an epoch. The note has keys $K$. A spend of it publishes an *entry* $v$, such as a nullifier, which is drawn from $K$ and fresh randomness. Write $\nu$ for the distribution of $v$. The period publishes a list of entries $M=(M_1,\ldots,M_n)$, and there are $n+1$ worlds.

- In *world 0* the note is unspent. The entries are independent with distribution $\nu$, and independent of $(K,v)$.
- In *world $j$*, for $j\ge 1$, the note is spent at position $j$. So $M_j=v$, and the other entries are as before.

We write $\Pr_j$ and $`\mathrm{E}_j`$ for world $j$. The list $M$ has distribution $\nu^n$ in every world, so by itself it shows nothing.

A *session* runs between the wallet, as client, and a server. The client has $K$ and fresh randomness $\rho$. The server has $M$, and randomness $R$ that is independent of $(K,v,M)$. It stands for all servers, miners and payers, pooled together. The client reads the replies one bit at a time and decides when to stop, and any chain data that it reads counts as a reply. The *transcript* $\pi$ holds the client's messages and the bits that it read, and the number of those bits is its *download* $D$. At the end, the client privately either *clears* the note as unspent, or does not.

It can err in two ways. It raises a false alarm with probability $\Pr_0[\text{not cleared}]\le\varepsilon$, and it misses a spend with probability $\Pr_j[\text{cleared}]\le\eta$ for each $j\ge 1$. It also has two things to hide: which entry is its own, if the note is spent, and which entry would be, if it is not.

- **Hit privacy** $\vartheta$ asks that the server's view $(M,R,\pi)$ be $\vartheta$-close in worlds $j$ and $j'$, for all $j,j'\ge 1$. World 0 is left out, so the server may learn whether the note is spent, and an unspent note may cost less than a spent one. Hit privacy is *strict* if it still holds given the keys and randomness of all entries other than $j$ and $j'$.
- **Shown-key privacy** $\vartheta$ asks that a server that is shown $v$, the key of the lookup, cannot link it to the session. In world 0, $(M,R,\pi,v)$ must be $\vartheta$-close to $(M,R,\pi,x)$, for an independent $x$ with distribution $\nu$.

In the *statistical model*, closeness means total variation distance. Pseudorandom functions are then modeled as random tables inside $K$, and proofs are stripped from the entries. In the *computational model*, all honest algorithms are efficient, and closeness is against efficient tests.

A wallet that remembers need not ask about a note that it has spent, or about an entry that it has already shown. A stateless wallet cannot tell that it is doing so.

**Lemma 12 (stateless clients reach these worlds).** Let the client be stateless, and fix the chain before the period. Suppose that, given this chain, the other entries come from independent notes and all entries have distribution $\nu$. Then cloning produces world $j$ for any $j$, and a dropped spend followed by a restore produces both distributions of shown-key privacy.

*Proof.* Clone the host, let the clone spend, mine its entry at position $j$ among $n-1$ others, and run a session on the first copy. That copy's messages depend only on $K$, fresh randomness and the replies, so the joint distribution is world $j$.

For the second claim, let the host send out a spend with entry $v$, and drop that spend. Mine $n$ other entries, restore the host, and run a session. The attacker now holds $(M,R,\pi,v)$ of world 0. If the dropped spend came from an independent wallet, it holds $(M,R,\pi,x)$. ∎

So a stateless wallet whose reads are to leak only their times and block ranges needs both kinds of privacy. A static nullifier calls for shown-key privacy even if no spend is ever dropped, because the eventual spend shows it. This decides which of the bounds below applies to an unspent note. For a stateless client whose spends can be dropped, it is Theorem 13(d), and not the smaller bound of Theorem 13(b).

An entry is everything that one independent owner publishes. So if both inputs of a transaction have one owner, $n$ counts transactions rather than nullifiers, and our figures for status halve. The saving is real: one tag per transaction, derived from a real input, lets a wallet clear all its notes at once from a filter of half the size.

### C.2 The download

The simplest way to ask privately is not to ask at all. The server sends everyone the same *filter*, a summary of the list that passes every entry, and passes any other value with probability $\varepsilon$, its *rate*. The wallet clears its note if $v$ fails. A good filter takes about $\log_2(1/\varepsilon)$ bits per entry, so at a rate of $2^{-40}$, five bytes stand in for a 32-byte nullifier. [Carter et al.](https://doi.org/10.1145/800133.804332) (STOC 1978) showed that no filter for a large set of possible values can be much smaller.

Could a conversation do better? Without privacy it can, since the wallet can send $v$ and read one bit. But under hit privacy, the transcript for a spent note could just as well have come from the owner of any other entry, and that owner must not have cleared its note either. So we can test a value $x$ against the transcript, by asking whether a wallet with entry $x$ could have had this conversation and ended it without clearing. Entries on the list pass, and a fresh value passes no more often than a false alarm occurs. The transcript is itself a filter, and all that it says about the other entries came in the download.

An unspent note can be cheaper, because its client can stop as soon as it is satisfied. But $b$ bits make at best a filter of rate about $2^{-b/n}$, so the client must read on with about that probability or more. Summing over $b$ gives a mean of about $n\log_2e$, or $1.44n$ bits. Shown-key privacy takes this saving away, because the point at which such a client stops depends on $v$.

**Theorem 13 (statistical model).**

(a) Under hit privacy with $1-\eta-\vartheta>\varepsilon$, every $j\ge 1$ has

```math
\mathrm{E}_j[D]\ge(n-1)\,d(1-\eta-\vartheta\Vert\varepsilon).
```

(b) Under hit privacy, every integer $b\ge 0$ with $`\varepsilon+\Pr_0[D>b]<1-\eta-\vartheta`$ satisfies $`b\ge(n-1)\,d(1-\eta-\vartheta\Vert\varepsilon+\Pr_0[D>b])`$. If $\eta=\vartheta=0$, then

```math
\mathrm{E}_0[D]\ge(n-1)\Big(1-\varepsilon-\varepsilon\ln\frac{1}{\varepsilon}\Big)\log_2e.
```

(c) Let entries carry a public label, and condition $(K,v)$ and $n'$ of the entries on one label. If the hypotheses hold among these $n'$ positions, then all the bounds hold with $n'$ in place of $n$.

(d) Under shown-key privacy alone, with $1-\eta>\varepsilon+\vartheta$,

```math
\mathrm{E}_0[D]\ge n\,d(1-\eta\Vert\varepsilon+\vartheta).
```

*Proof.* A transcript $\pi$ occurs exactly when $(K,\rho)$ is consistent with its client messages and $(M,R)$ with its replies. So its probability factors as $`\Pr[\pi\mid K,M,R]=a(\pi,K)\,g(\pi,M,R)`$, and the probability $u(\pi,K)$ of not clearing, given $(\pi,K,M,R)$, depends only on $(\pi,K)$. For a fixed $\pi$, put

```math
A(x)=\mathrm{E}[a\mid v=x],\qquad r(x)=\frac{\mathrm{E}[a\,u\mid v=x]}{A(x)},\qquad\bar{A}=\mathrm{E}_xA(x),
```

with $r(x)=0$ if $A(x)=0$. Thus $A(x)$ says how well the transcript fits a client with entry $x$, and $r(x)$ how likely that client is not to clear. We have $`\Pr_j[\pi\mid M,R]=A(M_j)\,g`$, $`\Pr_0[\pi\mid M,R]=\bar{A}\,g`$ and $`\Pr_0[\pi\mid M,R,v]=A(v)\,g`$. The probability of not clearing is $`\mathrm{E}\sum_{\pi}g\,A(x)r(x)`$, with $x=M_j$ in world $j$ and an independent $x$ in world 0. Privacy enters through one fact: the pointwise minimum of two distributions falls short of either by a total of their distance, $\sum(P-\min(P,Q))=\mathrm{TV}(P,Q)$.

Given $(K,\rho)$, the transcript is a function of the string of reply bits, and these strings form a prefix-free set. So $H(\pi\mid K,\rho)\le\mathrm{E}[D]$ in every world.

(a) In world $j$, let the test pass $(\pi,M_j,x)$ with probability $`\min(1,A(x)/A(M_j))\,r(x)`$. Another entry $`x=M_{j'}`$ passes with probability

```math
\mathrm{E}\sum_{\pi}g\min(A(M_j),A(M_{j'}))\,r(M_{j'})\ge\mathrm{Pr}_{j'}[\text{not cleared}]-\vartheta\ge 1-\eta-\vartheta.
```

An independent $x$ passes with probability at most $`\mathrm{E}\sum g\,A(x)r(x)\le\varepsilon`$. Since $`M_{j'}`$ is independent of $M_j$, Lemma 1 gives $`I(\pi;M_{j'}\mid M_j)\ge d(1-\eta-\vartheta\Vert\varepsilon)`$. Put $Z=(M_j,K,\rho)$. The $n-1$ entries $`M_{j'}`$ with $j'\ne j$ are independent of each other and of $Z$. So $`I(\pi;M_{j'}\mid M_j)\le I(\pi;M_{j'}\mid Z)`$, and these terms sum to at most $`H(\pi\mid Z)\le\mathrm{E}_j[D]`$.

(b) Change the client so that, when it would read bit $b+1$, it stops and does not clear. The new transcript is a function of the old one, so $\vartheta$ does not grow, and nor does $\eta$. A false alarm now has probability at most $\varepsilon+\Pr_0[D>b]$, and the download is at most $b$, so (a) gives the first claim. At $\eta=\vartheta=0$ that claim reads $\Pr_0[D>b]\ge 2^{-b/(n-1)}-\varepsilon$, which is trivially true when the condition on $b$ fails. The right side decreases in $b$. So $`\mathrm{E}_0[D]=\sum_{b\ge 0}\Pr_0[D>b]`$ is at least its integral from 0 to $(n-1)\log_2\frac{1}{\varepsilon}$, which is the stated bound.

Small errors change this bound little. Put $\beta=1-\eta-\vartheta>0$ and $\mu=2^{-h(\beta)/\beta}\le\beta$. Since $d(\beta\Vert y)\ge\beta\log_2\frac{1}{y}-h(\beta)$, the first claim gives $`\Pr_0[D>b]\ge\mu\,2^{-b/(\beta(n-1))}-\varepsilon`$, again trivially when the condition on $b$ fails. For $`\varepsilon<\mu`$ the same sum then gives $`\mathrm{E}_0[D]\ge\beta(n-1)(\mu-\varepsilon-\varepsilon\ln\frac{\mu}{\varepsilon})\log_2e`$. At $\eta+\vartheta=2^{-40}$ and small $\varepsilon$, this agrees with the stated bound to ten digits.

(c) Use the conditioned distribution of $(K,v)$, and move the other entries into $R$.

(d) In world 0, let the test *fail* $(\pi,x)$ with probability $\min(1,A(x)/\bar{A})(1-r(x))$. An independent $x$ fails with probability

```math
\mathrm{E}\sum_{\pi}g\min(\bar{A},A(x))(1-r(x))\ge\mathrm{Pr}_0[\text{cleared}]-\vartheta\ge 1-\varepsilon-\vartheta.
```

An entry $x=M_j$ fails with probability at most $`\mathrm{E}\sum g\,A(M_j)(1-r(M_j))=\Pr_j[\text{cleared}]\le\eta`$. So Lemma 1 gives $I(\pi;M_j)\ge d(1-\eta\Vert\varepsilon+\vartheta)$. All $n$ entries are independent of each other and of $(K,\rho)$, and we sum as in (a). ∎

The tests in this proof are not efficient, so the theorem does not cover schemes whose privacy rests on a random oracle or a computational assumption. Nor does it cover servers that do not collude. And it is a bound per session: if several periods are read together, part (c) gives the bound for one of them, and not their sum. Theorem 2(b) of [the bounds on exposed nullifiers](../sets/healing-exposed-nullifiers.md) does add up over periods, given shown-key privacy in each. Part (d) is its analogue for one period and the mean download.

All three bounds can be approached, if we allow an enormous upload. The client sends a long list of random filters, and the server names the first one that happens to pass all of $M$. To stop early, the client asks for a series of very weak filters, and leaves when one of them rejects $v$.

**Proposition 14 (tightness).** Let $v$ be a function of $K$, let $\nu$ have collision probability $\chi$, and let $\lambda\ge 2$.

(a) For every $`0<s<1`$ there is a session with $\eta=0$, both privacies 0, $\varepsilon\le s+n\chi+e^{-\lambda}$ and $D\le n\log_2\frac{1}{s}+\log_2\lambda+2$.

(b) For every $`0<\alpha<1`$ and number of rounds $\tau$, there is a session with $\eta=0$, hit privacy 0, $\varepsilon\le(1-\alpha+e^{-\lambda})^{\tau}+n\chi$ and

```math
\mathrm{E}_0[D]\le\Big(\frac{1}{\alpha(1-e^{-\lambda})}+\tau n\chi\Big)\Big(n\log_2\frac{1}{1-\alpha}+\log_2\lambda+2\Big).
```

*Proof.* (a) Let $S=\lceil\lambda s^{-n}\rceil$. The client uploads independent bits $F_i(x)$, for $1\le i\le S$ and all $x$, each equal to 1 with probability $s$. The server returns the least $i$ with $F_i=1$ on all of $M$, in $\lceil\log_2(S+1)\rceil$ bits. If there is none it returns 0, which happens with probability at most $(1-s^n)^S\le e^{-\lambda}$. The client clears if $i\ne 0$ and $F_i(v)=0$, so it never misses a spend. In world 0 we have $v\notin M$ except with probability $n\chi$, and then $F_i(v)=1$ with probability $s$. The distribution of $\pi$ given $M$ does not depend on $K$.

(b) Repeat (a) with $s=1-\alpha$ and fresh bits until the note is cleared, at most $\tau$ times. In every world $j\ge 1$ all $\tau$ rounds run, with a distribution that depends only on $M$. In world 0 with $v\notin M$, each round clears independently with probability at least $\alpha(1-e^{-\lambda})$. ∎

Session (a) matches Theorem 13(a) and (d) when $n\chi$ and $e^{-\lambda}$ are small against $\varepsilon$, and $\log_2\lambda$ is small against $n\log_2\frac{1}{s}$. In session (b), the leading cost per entry is $\frac{1}{\alpha}\log_2\frac{1}{1-\alpha}$ bits. This is 2.00, 1.66 and 1.45 at $\alpha=1/2$, $1/4$ and $1/64$, against the bound's 1.44. The two meet only as $\alpha$, $e^{-\lambda}/\alpha$, $\varepsilon$ and $\tau n\chi$ tend to 0, with $\log_2\lambda$ small against $\alpha n$. Series of filters are also used for certificate revocation, where every possible value is known in advance, as in [Schanck's](https://eprint.iacr.org/2025/610) clubcards.

Both sessions have limits besides their upload. Session (b) does not serve a stateless wallet, since a dropped spend shows $v$, as does a later one if nullifiers are static. The server can then look for the session whose filters all pass $v$ except the last. Session (a) is shown safe only with an honest server. A malicious one can omit entry $j$, and the wallet then usually clears its note in world $j$ and never does in world $j'$. It can also add a value that it has been shown, and the wallet then never clears if that value is $v$. A server that sees whether the wallet cleared learns from both, by a selective failure like that of Proposition 18.

A practical filter, made of short hashes of the entries, has a further weakness if its hash is fixed before the entries are chosen. Whoever holds a dropped nullifier can then find an entry that gives it a false alarm, in about $n/s$ tries. [Naor and Yogev](https://eprint.iacr.org/2015/543) study filters in such adversarial settings. Would a digest of the list fixed by consensus, and a salt drawn after the entries, stop both the malicious server and this search?

### C.3 Computational privacy

If privacy need only hold against efficient servers, private information retrieval (PIR) can make the download short. The next four results are about this route.

First, a short download is at least as hard to achieve as *oblivious transfer*, in which Bob learns one of Alice's two bits, while she does not learn which and he does not learn the other. Bob gives Alice the entries of two notes, and she encodes her bits by putting each entry on the list or leaving it off. He runs a session for one of the notes. A download much shorter than $n$ bits says little about a random other position, so he learns little about the other note. And when both entries are on the list, hit privacy hides which one he asked about. The rest of the proof amplifies these two weak guarantees, the first as in Lemma 3 of [the bounds on private witness upkeep](private-witness-upkeep.md). A second reduction, which gives each position many candidate notes, reaches much longer downloads. The price is that Alice's advantage then grows with the errors $\varepsilon$ and $\eta$.

**Theorem 15 (short downloads give oblivious transfer).** In the computational model, let $n$ be polynomial, let hit privacy be strict, let $\varepsilon$, $\eta$ and $\vartheta$ be negligible, and let $D\le 0.72(n-1)/\lambda^2$ always. Then semi-honest oblivious transfer exists. It also exists under a larger cap, which bounds only the mean for a spent note: $`\mathrm{E}_j[D]=O(n\log\lambda)`$, uniformly in $j\ge 1$. This part needs $n\ge 3$, but not strictness.

*Proof.* For a bit $X$, let $`\mathrm{bias}(X\mid V)=\mathrm{E}_V|\Pr[X=0\mid V]-\Pr[X=1\mid V]|`$. This is the distance between $(X,V)$ and $(X\oplus 1,V)$. For a fair bit, it is also the distance between the distributions of $V$ given $X=0$ and given $X=1$.

*The base step.* Bob has a bit $c$. He draws $(K_0,v_0)$ and $(K_1,v_1)$, and sends $v_0$ and $v_1$. Alice draws fair bits $x_0,x_1$ and uniform positions $j_0\ne j_1$. She sets $`M_{j_i}=v_i`$ when $x_i=1$, and fills all other positions with entries of her own notes. Bob runs the client on $K_c$ against her, and outputs $y=1$ if the note is not cleared. For $K_c$ this is world $j_c$ if $x_c=1$ and world 0 otherwise, so $\Pr[y\ne x_c]\le\max(\varepsilon,\eta)$. Given $x_0=x_1=1$, Alice's views for $c=0$ and $c=1$ are those of strict hit privacy in worlds $j_0$ and $j_1$, so they are $\vartheta$-close.

To see what Bob learns, take $c=0$ by symmetry. Let $Z=(K_0,v_0,\rho,x_0,j_0,j_1)$, where $\rho$ includes the randomness of $v_0$. Given $x_1=1$, the triple $(Z,\pi,v_1)$ is distributed as $`(Z,\pi,M_{j_1})`$. Given $x_1=0$, the pair $(Z,\pi)$ has the same distribution and $v_1$ is independent of it. The rest of Bob's view, $K_1$ and its randomness, depends on $v_1$ in the same way in both cases. So the relative entropy of the two cases is $`I(\pi;M_{j_1}\mid Z)`$, which is the mean over $j'\ne j_0$ of $`I(\pi;M_{j'}\mid K_0,v_0,\rho,x_0,j_0)`$.

For either value of $x_0$, these $n-1$ entries are independent of each other and of the condition. As in Theorem 13(a), the terms sum to at most the cap on the download, and their mean is at most $0.72/\lambda^2$. By Pinsker's inequality, the bias of $`x_{1-c}`$ given Bob's view and $x_c$ is at most $\sqrt{0.36\ln 2}/\lambda\le 1/(2\lambda)$.

*Hiding the choice.* Run $\lambda$ base steps, with uniform bits $c_i$ whose exclusive-or is $c$. Alice draws a fair bit $\Delta$, sends $`m_i=x_{0,i}\oplus x_{1,i}\oplus\Delta`$, and outputs $`X_0=\bigoplus_ix_{0,i}`$ and $X_1=X_0\oplus\Delta$. Bob outputs $\bigoplus_i(y_i\oplus c_im_i)$. If all the $y_i$ are right, term $i$ is $`x_{0,i}\oplus c_i\Delta`$ and the output is $X_c$. So the error is at most $\lambda\max(\varepsilon,\eta)$.

Give Bob all the $`x_{c_i,i}`$. Then knowing $`X_{1-c}`$ is the same as knowing $\Delta$, which he sees only in the sums $`x_{1-c_i,i}\oplus\Delta`$. The steps are independent given the $c_i$, so his views for $\Delta=0$ and $\Delta=1$ are within $\lambda\cdot\frac{1}{2\lambda}=\frac{1}{2}$. As for Alice, some step has $x_0=x_1=1$ except with probability $(3/4)^{\lambda}$, independently of the $c_i$. A reduction draws all the bits $x$, embeds its challenge in the first such step, and runs the others with uniform $c_i$. Then $c$ flips with the challenge, so her advantage is at most $(3/4)^{\lambda}+\vartheta$.

*Hiding the other bit.* Run $\lambda$ copies of this protocol with the same $c$, and take exclusive-ors of the outputs. The errors add, and so do Alice's advantages, by a hybrid argument. For independent copies, $\mathrm{E}[(-1)^{\oplus X}\mid\text{views}]$ is a product, so Bob's bias is at most $2^{-\lambda}$. Finally Alice sends her inputs $s_0$ and $s_1$, each masked by her output bit of the same index. Bob learns $s_c$, while $`s_{1-c}`$ is hidden statistically and $c$ computationally.

*The larger cap.* We apply Theorem 8(a) of [the bounds on private witness upkeep](private-witness-upkeep.md), with the positions of the list as its slots and $k=2^{\kappa}$ alternatives for each. Bob draws $k$ notes for each position, and sends Alice all their entries. She picks one entry for each position uniformly, and these make up $M$. Bob draws a position $j$ and one of its notes, runs the client on that note's keys, and announces whether it cleared. This is world $j$ if Alice picked that note, and world 0 otherwise. So if "not cleared" counts as acceptance, the errors of completeness and soundness are $\eta$ and $\varepsilon$. Alice holds no keys, and the unused entries are independent draws that a distinguisher can make itself, so plain hit privacy gives privacy $\vartheta$.

The proof there uses the download only through its entropy in an accepted session, given Bob's randomness. As in the proof of Theorem 13, this is at most the mean of $D$ in such a session. Let $\bar{D}$ be a constant multiple of $n\lceil\log_2\lambda\rceil$ that bounds $`\mathrm{E}_j[D]`$ for all $j\ge 1$, and let $`D_{\max}`$ be a polynomial that bounds the client's download. A session accepts with probability at least $(1-\eta)/k$, so that mean is at most $`(\bar{D}+k\varepsilon D_{\max})/(1-\eta)`$, which is below $\bar{D}+1$ for polynomial $k$ and large $\lambda$. Take $\kappa=\lceil(\bar{D}+1+n)/(n-2)\rceil=O(\log\lambda)$. Then $\zeta\ge 1$ in that theorem. With up to $\lambda k$ sessions for each transfer, Lemma 3(b) there gives oblivious transfer. ∎

Damgård, Kilian and Salvail (Eurocrypt 1999) introduced such *weak* oblivious transfer. With no errors, they amplify it whenever the leaks $p$ to Alice and $q$ to Bob have $`p+q<1`$, as in the base step, where $p=3/4$ and $q\le 1/(2\lambda)$. [Wullschleger's thesis](https://arxiv.org/abs/cs/0608076) does so with $2\lambda^2/(1-p-q)^4$ copies, by alternating the two hiding steps, and treats computational guarantees.

The proof holds relative to any oracle, since the information bounds can be conditioned on it and the reductions add only the queries of honest runs. The mean in the larger cap may also run over a random oracle, so there we give each session, with the notes drawn for it, its own part of the oracle, which keeps the sessions independent. Oblivious transfer gives key agreement by a standard black-box step (Lemma 3(c) of [the bounds on private witness upkeep](private-witness-upkeep.md)). So by [Barak and Mahmoody's](https://eprint.iacr.org/2008/032) theorem, a random oracle alone cannot reach either cap against attackers limited only to polynomially many queries. Two gaps are open. For a spent note, can a random oracle bring the mean noticeably below the $\log_2\frac{1}{\varepsilon}$ bits per entry of Theorem 13(a), which can be far above the larger cap? For an unspent note, can it bring the mean below the 1.44 bits per entry of Theorem 13(b)?

[Di Crescenzo, Malkin and Ostrovsky](https://doi.org/10.1007/3-540-45539-6_10) (Eurocrypt 2000) derive oblivious transfer from any single-server PIR that sends fewer bits than the database holds. Theorem 15 needs a mean download of $O(\log\lambda)$ bits per entry, which with negligible errors is far less than an entry holds, but it starts from weaker privacy. More is known about the cost of PIR itself. [Haitner, Hoch and Segev](https://eprint.iacr.org/2007/351) bound its communication for black-box constructions from trapdoor permutations, and [Dujmovic and Hajiabadi](https://eprint.iacr.org/2024/694) bound its number of public-key operations. [Fisch, Liu, Tromer and Wang](https://eprint.iacr.org/2026/910) show that oblivious message retrieval with strongly unlinkable detection keys is at least as hard as PIR.

Second, the server has to work. If it reads nothing that depends on entry $i$, it knows that the client is not finding its spend there. So under hit privacy, the cells that it probes must between them depend on nearly every entry. We adapt this argument from [Beimel, Ishai and Malkin](https://doi.org/10.1007/3-540-44598-6_4) (Crypto 2000). In the statement, $\Delta$ measures how many entries one cell depends on, and $M[j:=z]$ is the list with $z$ at position $j$.

**Theorem 16 (server work).** Let the session depend on $M$ only through probes of cells $C_x(M)$, each an efficient public function of $M$. Let the probed set be efficiently computable from $(M,R,\pi)$. Call $M$ *good* if every cell $x$ has $\sum_j\Pr_z[C_x(M)\ne C_x(M[j:=z])]\le\Delta$, where $z$ has distribution $\nu$. If $M$ is good with probability $1-\gamma$, and hit privacy holds against the time of one session, one draw from $\nu$ and building the table twice, then for $j\ge 1$,

```math
\mathrm{E}_j[\text{probes}]\ge\frac{(n-1)(1-\varepsilon-\eta-\vartheta-\gamma)}{\Delta}.
```

*Proof.* Let $`\mathcal{E}_i`$ be the event that the session on $M$ probes a cell that differs on $M[i:=z]$, for a fresh $z$. In world $i$, the pair $(K,M[i:=z])$ is world 0. Run both with the same randomness. Their verdicts differ with probability at least $1-\varepsilon-\eta$, and they agree unless $`\mathcal{E}_i`$ occurs. The event can be tested from $(M,R,\pi)$, so $`\Pr_j[\mathcal{E}_i\text{ and good}]\ge 1-\varepsilon-\eta-\vartheta-\gamma`$ for $i\ne j$. Given a good $M$ and the probed set $S$, a union bound gives $`\sum_i\Pr[\mathcal{E}_i]\le|S|\Delta`$. Sum over $i\ne j$. ∎

This covers unsalted rows, bitmaps and the leaves of a trie, and counts the probes of a whole session or batch. It is vacuous when $\Delta$ is near $n$. That is the case for digests, authentication paths, salts hashed from $M$, and the doubly efficient PIR of [Lin, Mook and Wichs](https://eprint.iacr.org/2022/1703).

Third, it does not help to send the server a token from which it can compute the verdict without seeing which entry matched. The server can change one entry and compute the verdict again.

**Theorem 17 (public verdicts).** Let $n\ge 2$. Let the client send one request, which depends on $K$, fresh randomness and some other data. Let this data and $R$ be jointly independent of $M$, given $K$. Let the verdict be an efficient function of the request, $M$ and $R$. Then hit privacy against the time of one verdict and one draw from $\nu$ has $\vartheta\ge 1-\varepsilon-\eta$.

*Proof.* To separate worlds $j$ and $j'$, redraw entry $j$ and compute the verdict. World $j$ becomes world 0, where the note is cleared with probability at least $1-\varepsilon$. World $j'$ stays world $j'$, where it is cleared with probability at most $\eta$. ∎

A scheme escapes this if the request is bound to a digest of $M$, if the verdict is hidden from the server, or if some server's keys are outside the pooled view.

Fourth, hiding the query is not enough. A malicious server can corrupt part of its table and watch whether the wallet stumbles, which is known as *selective failure*.

**Proposition 18 (selective failure).** Let the server answer from a table of rows, of which it can *spoil* any set, and let the session need at most one row. Suppose that the attacker sees, then or later, a bit $o$ that says whether the needed row was spoiled, and is wrong with probability at most $\xi$ for every spoiled set. Then the following hold, however well the query is hidden.

(a) Let the needed row be a public function $\mathrm{row}(v)$, and let an independent $x$ have the same row with probability at most $\chi$. The attacker tells $v$ from $x$ with advantage at least $\frac{1}{2}-2\xi-\frac{\chi}{2}$ if it is shown the candidate after the session, and at least $1-2\xi-\chi$ if it knows the candidate before.

(b) Let the needed row in world $j$ be a public row $p_j$, such as the payload or the path of the matching entry. Then the attacker tells worlds $j$ and $j'$ with $`p_j\ne p_{j'}`$ apart with advantage at least $1-2\xi$.

*Proof.* (a) Draw a fair bit for each row, spoil the row if its bit is 1, and test whether $o$ equals the bit of the candidate's row. For $v$ this passes with probability at least $1-\xi$. The bits of the rows of $x$ and $v$ are equal with probability at most $\frac{1}{2}+\frac{\chi}{2}$, so $x$ passes with probability at most $\frac{1}{2}+\frac{\chi}{2}+\xi$. If the candidate is known, spoil only its row and output $o$. The two probabilities are then at least $1-\xi$ and at most $\chi+\xi$. (b) Spoil only $p_j$, and output $o$. ∎

A retry, a change of server, a visible warning or a later spend that depends on the reply can each supply the bit. The remedy is retrieval whose failure does not depend on the index, as in the authenticated PIR of [Colombo et al.](https://eprint.iacr.org/2023/297)

## D. Joint payments and shared accounts

### D.1 What a joint payment gives away

In a *joint payment*, parties $1,\ldots,m$ each contribute a part to one transaction, which anyone can verify. The *net* $v_i$ of party $i$ is the value of its inputs less that of its outputs, and the nets must sum to a public balance $\mathsf{pub}$. A *turn* is one activation of a party, in which it reads messages and then sends messages. Turns are ordered in time, with ties broken arbitrarily when neither reads the other's output.

Three costs arise whatever the cryptography. The verifier accepts only if the nets balance, so it will confirm a guess at the other parties' total. Nobody can approve a part that does not exist yet, so if everyone approves all parts, only the last party to contribute can finish in one turn. And a finished transaction becomes invalid when one of its notes is spent, so whoever withholds it can watch for that spend.

**Proposition 19 (joint payments).**

(a) Suppose that an honest run yields an accepted transaction with probability at least $1-\gamma$ if $\sum v_i=\mathsf{pub}$, and at most $\gamma$ otherwise. Then a coalition that picks its own nets and sees the result can test one guess at the sum of the honest nets per run, with error $\gamma$.

(b) Let the part of party $j$ have a digest $d_j$, which is first sent in a turn of $j$. Suppose that, for each ordered pair $i\ne j$, party $i$ holds a value equal to $d_j$ before that turn with probability at most $\xi$. Suppose that, except with probability $\xi'$, acceptance needs each party to have a turn in which it holds and approves the list $(d_1,\ldots,d_m)$ of the accepted transaction. Then an accepted transaction takes at least $2m-1$ turns, except with probability $m(m-1)\xi+\xi'$. This count is attained.

(c) Let $\mathsf{tx}$ be valid on the current state. Suppose that, until it expires, it is rejected after a transaction that spends one of its notes, except with probability $\xi_1$, and still accepted after an unrelated one, except with probability $\xi_2$. Then whoever first holds $\mathsf{tx}$ can drop it, and until it expires can tell these two cases apart with advantage at least $1-\xi_1-\xi_2$. With static nullifiers, this test never expires.

*Proof.* (a) Make the coalition's nets sum to $\mathsf{pub}$ minus the guess, follow the protocol, and run the verifier.

(b) Every party has a turn. If $i$ and $j$ have only one each, and that of $i$ is earlier, then $i$ holds $d_j$ before the turn that first sends it. By a union bound over ordered pairs, at most one party has only one turn, so there are at least $2(m-1)+1$. To attain this, the parties post their parts in order, and the last one also signs the list. The other $m-1$ then sign, each recognizing its own part by a keyed tag on it.

(c) Append the candidate to the state, and run the verifier on $\mathsf{tx}$. With static nullifiers, compare them, which is the familiar way in which Zerocash links two spends of one note. ∎

Part (b) needs approval of all parts. If each party approves only its own, $m$ turns suffice. That is how transactions merge without interaction in Mimblewimble, which [Fuchsbauer, Orrù and Seurin](https://eprint.iacr.org/2018/1039) analyze, and in [Engelmann, Kerber, Kohlweiss and Volkhov's](https://eprint.iacr.org/2022/1002) Zswap. Part (a) forces only one bit of leakage per run, and it is open whether a joint payment can show less than the whole sum of the honest nets.

### D.2 Hiding nets with pads

With curves, a party hides its net in a Pedersen commitment, and the verifier adds the commitments. Hash commitments do not add, but one-time pads do. Let each pair of parties share a random pad, which one adds to its net and the other subtracts. Three parties would publish

```math
z_1=v_1+r_{12}+r_{13},\qquad z_2=v_2-r_{12}+r_{23},\qquad z_3=v_3-r_{13}-r_{23}.
```

The $z_i$ have the same sum as the nets, and party 3 learns only $v_1+v_2$. [Bonawitz et al.](https://eprint.iacr.org/2017/281) use such pads for secure aggregation, and [Ruffing and Moreno-Sanchez](https://eprint.iacr.org/2017/238) use them for joint Bitcoin transactions.

Each party proves that its $z_i$ is well formed. But the proofs are separate, so something must *tie* the two ends of a pad, or a pair could create money by using different values. The simple tie is a *tag*, a commitment to the pad that both proofs open, and this takes $\binom{m}{2}$ commitments. A *check* looks cheaper. Give each pad $r$ a random mask $r'$, let each party make one commitment to all its pads and masks, and hash the $m$ commitments to get a challenge $\gamma$. Each party responds with the signed sum of $r'+\gamma r$ over its pairs, and proves that it did so. Over a large field, the responses are unlikely to cancel unless the pads do.

We would like [a replayed session to be harmless](../../goals.md#r47), and here we ask for this even if a party is rolled back and runs again with the same session memory and randomness. The check fails that test. Let party 3 commit last, then roll the other two back, and commit again with a new salt. The challenge changes, while $`r_{12}`$ and its mask stay the same. After subtracting what it knows, party 3 has $`r'_{12}+\gamma r_{12}`$ for two values of $\gamma$. It solves for $`r_{12}`$, and reads $v_1$ from $z_1$.

Could a cleverer order of commitments avoid this? We show that, of the pairs that one check covers, all but one still need a commitment of their own. The result is for the class of protocols defined by the following axioms. They are not derived from balance or hiding, and L2, L4 and L5 are real restrictions. Nets and pads lie in $\mathbb{Z}/2^{64}$ or in a finite field.

- **L0 (replay).** The values of a run are computed in a fixed total order. Each value of an honest party is a function of its keys, request, randomness and earlier values. The attacker can rerun honest parties with the same keys, requests and randomness, and obtain the approvals that each rerun needs.
- **L1 (pads).** Some pairs $e$, called *edges*, have a pad vector $r_e$, whose coordinates are values of the run that both ends know. Party $i$ publishes $`z_i=v_i+\sum_{e\ni i}\pm r_e^0`$, with public signs, where $r_e^0$ is the first coordinate. The vector $`r_{ab}`$ is uniform given the keys and pads of all parties other than $a$ and $b$ together, and the opening of every commitment whose whole opening one of them knows.
- **L2 (commitments).** Pads enter proofs only through salted commitments. A commitment of party $c$ is to linear forms in the pads of $c$. It *holds* a coordinate if some form has a nonzero coefficient on it, and it comes after the coordinates that it holds. It is *single* if it holds coordinates of exactly one edge.
- **L3 (ties).** Each edge is tagged, or lies in the edge set $U_E$ of a check $E$. It is *tagged* if one end has a commitment that holds a coordinate of its pad, and both ends know the whole opening. A *check* has a set $C_E$ of commitments, a challenge $\gamma_E$, public responses, and for each $e\in U_E$ a set of *used* coordinates that contains $r_e^0$. Each used coordinate is held, at each end of $e$, by a commitment in $C_E$. Checks are *$`k`$-leaky*: in $k$ completed runs with equal used coordinates of $`r_{ab}`$ and independent uniform challenges $\gamma_E$, the responses and the other pads of $a$ and $b$ give $`r_{ab}^0`$, except with probability $\xi$.
- **L4 (challenge).** $\gamma_E$ is the value of a random oracle on an input that contains every commitment of $C_E$.
- **L5 (testing).** A party tests another's commitment only by knowing its whole opening. So suppose that the owner of a commitment $D$ draws a new salt, that neither $a$ nor $b$ knows the whole opening of $D$, and that all others follow their code without testing $D$. Then $a$ and $b$ complete the run. Parties may authenticate their messages, but may not use proofs or secure computation among themselves.

In our example the pad vector is $(r,r')$, and over a field the check is 2-leaky.

Let $\xi'$ bound the probability that, in $k$ runs with new salts, the input of a challenge repeats or was queried before the new commitment was made. Parties $a$ and $b$ have *pair hiding* $\varepsilon_H$ if the coalition of all others, in $k$ runs that it may replay as in L0, has advantage at most $\varepsilon_H$ in telling apart two inputs $`(v_a,v_b)\ne(v'_a,v'_b)`$ with the same sum.

**Theorem 20 (pads under replay).** Assume L0 to L5, and let $`\varepsilon_H<1-2(\xi+\xi')`$.

(a) If pair hiding holds for every edge of $U_E$, then at most one edge of $U_E$ has no single commitment at either end.

(b) If pair hiding holds for all pairs, then the number of single commitments plus the number of checks is at least $\binom{m}{2}$.

(c) Suppose that there is one check, and that each end of an edge of $U_E$ has exactly one commitment in $C_E$, which holds only coordinates of $U_E$. Then under the hypothesis of (a), all edges of $U_E$ share a vertex.

*Proof.* The first two steps pull against each other: a commitment that another party can open must be narrow, and one that comes late must be open to the pair that it could attack.

*Step 1. If $b\ne c$ knows the whole opening of a commitment $D$ of $c$, then $D$ holds coordinates of $`r_{cb}`$ only.* Otherwise some form of $D$ has a nonzero part on $`r_{cx}`$, with $x\ne b$. The parties other than $c$ and $x$ include $b$, who knows the opening of $D$, and they know every other pad of $c$. So they know the value of this part. A nonzero linear form is not constant, so $`r_{cx}`$ is not uniform given what they know, against L1.

*Step 2. Let $ab\in U_E$, and let $D\in C_E$ be a commitment of some $`c\notin\{a,b\}`$ that comes after all used coordinates of $`r_{ab}`$. Then $a$ or $b$ knows the whole opening of $D$.* Suppose not, and corrupt everyone but $a$ and $b$. By L0, we can make $k$ runs that repeat every value before $D$, draw a new salt for $D$, and then follow the code. By L5 the runs complete. The used coordinates of $`r_{ab}`$ are equal in all of them, and by L4 the challenges are independent and uniform except with probability $\xi'$. The coalition knows all other pads of $a$ and $b$. So by L3 it gets $`r_{ab}^0`$, and then $v_a$ from $z_a$, except with probability $\xi+\xi'$. Comparing this with the first input gives advantage at least $1-2(\xi+\xi')>\varepsilon_H$.

(a) Let $ab$ be the edge of $U_E$ whose last used coordinate is earliest. Any other edge of $U_E$ can be written $cd$ with $`c\notin\{a,b\}`$. Let $D\in C_E$ be a commitment of $c$ that holds the last used coordinate of $`r_{cd}`$. It comes after that coordinate, and hence after all used coordinates of $`r_{ab}`$. By Steps 2 and 1 it holds coordinates of only one edge, which must be $cd$.

(b) Every pair $ab$ is an edge, since otherwise the others read $v_a$ from $z_a$. A tag is single by Step 1. So an edge with no single commitment lies in some $U_E$, and by (a) no two such edges share a check. A single commitment belongs to only one edge.

(c) Among the commitments in $C_E$ that belong to ends of edges of $U_E$, let $a$ own the earliest. It holds all used coordinates at $a$, so these come before the other commitments. By Steps 2 and 1, for each neighbor $b$ of $a$ in $U_E$, every other vertex of $U_E$ has just one neighbor, which is $a$ or $b$. If $b$ is the only neighbor of $a$, then all edges meet $b$. If $a$ has two neighbors $b$ and $b'$, the rule for $b'$ shows that $a$ is the only neighbor of $b$, and then the rule for $b$ shows that all edges meet $a$. ∎

The theorem counts commitments and checks, not bytes. Pads that are never replayed escape it. And against fewer colluders a sparse graph of pads suffices, as [Bell et al.](https://eprint.iacr.org/2020/704) show for secure aggregation.

### D.3 Forgotten approvals, and envelopes made by the host

A restored wallet does not know what was approved before the restore. A transaction may have been signed and then withheld. The wallet can wait for every such approval to expire, and if approvals leave no trace on the chain, it cannot safely stop waiting sooner. Or it can *cancel* blindly, by posting something that invalidates every transaction that might exist. Spending all its notes would do that, and we might hope that one value could do it for the whole account. But if validators find conflicts by comparing values, a value that kills two transactions has to appear in both, and then it links them.

**Theorem 21 (waiting and canceling).**

(a) Suppose that a host with an approval can get a spend of the account's notes accepted at any height up to $X$, with no further help from the device. Suppose that the chain up to height $`h<X`$ is $\xi$-close, for a holder of all the account's keys, whether or not such an approval was given and withheld. Let an algorithm on the keys and that chain declare the notes free of approvals with probability $p$ when none was given. Then it does so with probability at least $p-\xi$ when the host can still spend them.

(b) Let conflicts be equalities: a transaction *shows* at most $\sigma$ values, it *inserts* at most $s$ values when mined, and a valid transaction becomes invalid only when a value that it shows is inserted. Let an account hold $k$ notes, and let $`\mathsf{tx}_i`$ be a valid transaction that spends only note $i$. Suppose that $c$ canceling transactions, with $`cs<k`$, make all the $`\mathsf{tx}_i`$ invalid with probability $p$.

Let strangers' transactions be independent draws from a distribution that a tester can sample. Let one such draw $`\mathsf{tx}^{*}`$ show a value inserted by the cancels with probability at most $\xi$, so that cancels rarely block strangers. Let $\varepsilon_L$ bound the advantage, with $N$ samples, in telling $`(\mathsf{tx}_i,\mathsf{tx}_j)`$ from $`(\mathsf{tx}_i,\mathsf{tx}^{*})`$, for any $i\ne j$. Then

```math
p\le\binom{k}{2}\Big(\varepsilon_L+N\xi+\frac{\sigma}{N+1}\Big).
```

*Proof.* (a) The algorithm is a distinguisher.

(b) When all the $`\mathsf{tx}_i`$ are invalid, each shows one of at most $`cs<k`$ inserted values, so two show the same one. Some fixed pair $(i,j)$ does so with probability at least $p/\binom{k}{2}$. Let the tester pass a pair of transactions if they show a common value that none of $N$ samples shows. It need not see the cancels. The samples show no inserted value except with probability $N\xi$, so the pair $(i,j)$ passes with probability at least $p/\binom{k}{2}-N\xi$. For a stranger, fix $`\mathsf{tx}_i`$ and a value that it shows. The $N+1$ draws are exchangeable, so $`\mathsf{tx}^{*}`$ is the only one to show that value with probability at most $1/(N+1)$. Sum over the $\sigma$ values. ∎

So if transactions are to be unlinkable whether or not they are mined, a blind cancel costs one inserted value per note, though not necessarily a whole input. Against an observer who sees only the chain, one value can be enough. Let the account's key define a pseudorandom sequence, and let every transaction show and insert the first value in that sequence that is not yet on chain. The account's pending transactions then share that value, so one cancel kills them all. Whoever sees two of them can link them, but they conflict with each other, and the chain never holds both.

Part (b) does not cover conflicts that are proved absent in zero knowledge under an expiring anchor, since those are not equalities. Part (a) does not cover approvals that are valid only through an earlier record on the chain, which the account can read.

The next question is how much an approval can leave to the host. A device has less to do if it never sees the envelopes. But rules that see an envelope only through its hash cannot tell a good one from noise. A host that is free to choose an envelope can put a random string in its place, and so *strand* the output, whose payee never learns its secrets.

**Lemma 22 (envelopes made by the host).** Let the verifier, the proved relation and all identifiers read an envelope $w$ of $L$ bits only as $B(w)$, where $B$ is a random oracle used for nothing else. Let a host make $q$ queries to $B$, and let the honest parties and the verifier make $q_h$ classical ones. Suppose that, with probability $p$, the host outputs an accepted transaction and names an envelope $w$ in it that no honest party queried, and at which the verifier queries $B$ only to read that envelope. Then a host with at most $q+1$ queries gets the transaction accepted with a uniform string in place of that envelope, with probability at least

```math
\text{(a)}\quad\frac{p-(q+1+q_h)2^{-L}}{q+1}\qquad\text{or}\qquad\text{(b)}\quad\frac{p}{(2q+1)^2}-q_h2^{-L},
```

where (a) is for hosts with classical queries, and (b) for hosts with quantum ones.

*Proof.* (a) Let the host query distinct points, and query $w$ at the end if it has not, so that $w$ is among at most $q+1$ points. The new host draws a uniform $`J\in\{0,1\}^L`$ and a uniform index $i\le q+1$. It runs the old host, answers point number $i$ with $B(J)$, and at the end writes $J$ wherever $w$ stands.

In the original experiment, draw $(J,i)$ independently. Call a run *nice* if it wins, no queried point is $J$, and point number $i$ is $w$. Nice runs have total probability at least the stated bound. Fix one, as a list of random choices, points and answers. The same list occurs in the new experiment with the same probability, because each new point gets a fresh uniform answer. This holds at $w$ too, since $B(J)$ is asked nowhere else and honest parties never ask for $w$. The verifier then reads $B(J)$, which is the digest that it read in the nice run. It queries $w$ nowhere else, so it accepts.

(b) This is the measure-and-reprogram technique, in the form of [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282). The new host draws $J$, queries $\Theta=B(J)$, and lets $H$ be $B$ with a fresh uniform value at $J$. So $H$, $J$ and $\Theta$ are independent and uniform, and a query to $H$, or to $H$ changed at one more point, takes one query to $B$. Number the old host's queries from 0. Draw $(i,b)$ uniformly from the $2q$ pairs with $`i<q`$ and $`b\in\{0,1\}`$, and the pair $(q,0)$. The new host runs the old one on $H$, and measures the input of query $i$, or the named envelope if $i=q$, with outcome $x$. From query $i+b$ on it answers $\Theta$ at $x$, and at the end it writes $J$ wherever $x$ stands.

First let the honest parties and the verifier use $H$, except that the verifier reads $\Theta$ for $x$. Fix $H$, $\Theta$ and $x$, and let $H'$ be $H$ with $\Theta$ at $x$. Let the honest parties, and the verifier except where it reads the named envelope, stop the run if they are about to query $x$, so that they act alike under $H$ and $H'$. Write $\phi_i$ for the state before query $i$ in the run on $H$, $X$ for the projector on the input $x$, and $`U_{i\to j}`$ and $`U'_{i\to j}`$ for the evolution from query $i$ to query $j$ under $H$ and $H'$. The two oracles agree off $x$, so

```math
U'_{i\to q}\phi_i=U'_{i+1\to q}\phi_{i+1}+U'_{i\to q}X\phi_i-U'_{i+1\to q}U_{i\to i+1}X\phi_i.
```

Let $\Pi$ project on the runs that are not stopped, name $x$ and are accepted under $H'$. Summing over $`i<q`$ writes $`\Pi U'_{0\to q}\phi_0`$ as a signed sum of $2q+1$ vectors, one for each pair $(i,b)$. The squared norm of each is the probability that the new host, given that pair, measures $x$ and ends in $\Pi$. By Cauchy–Schwarz, their mean is at least $`\Vert\Pi U'_{0\to q}\phi_0\Vert^2/(2q+1)^2`$. Since $H'$ is uniform, averaging over $(H,\Theta)$ and summing over $x$ turns this into $p/(2q+1)^2$.

In the real experiment the honest parties and the verifier use $B$, and the verifier reads $B(J)=\Theta$ where $x$ stood. The two experiments differ only if one of their other queries is $J$. In the first experiment these are independent of $J$, so this has probability at most $q_h2^{-L}$. ∎

So in this abstract model, an approval that must not strand an output can cover only envelopes that an honest party has hashed. It may still cover many versions of the rest of the transaction. A design that proves its ciphertexts well formed is outside the model.

### D.4 Shared accounts from seeds and the chain

Let any $t$ of the $n$ members of a shared account be able to spend. If the members chose their seeds independently, can they recover the account from those alone? Fix $t-1$ of them. Each of the other $n-t+1$ seeds completes a quorum, and a fresh seed does not. So something must recognize $n-t+1$ independent secrets, which by Lemma 1 takes about $\lambda$ bits for each. Those bits have to be in public data or in backups. The bottom-up secret sharing of [Kate et al.](https://eprint.iacr.org/2025/551), which [Hajra, Kar, Mukherjee and Pal](https://eprint.iacr.org/2025/2089) extend, makes the first choice: members derive their shares from their own keys, and a public string ties the shares together.

**Theorem 23 (data beside the seeds).** Let the seeds $s_1,\ldots,s_n$ be independent. Let $w$, which holds the oracles, the public data that does not depend on the account, and the spender's randomness, be independent of them. Let $h_0$, of $L_0$ bits, be all the public data that does depend on the account, including the note's own output. Let $b_i$, of $\beta_i$ bits, be the backup of member $i$.

Suppose that every set $S$ of $t$ members can withdraw the note from $(s_S,b_S,h_0,w)$ with probability at least $1-\gamma$, and that acceptance reads only the withdrawal, $h_0$ and $w$. Suppose that any $t-1$ members who run that algorithm once, with a fresh seed and a uniform backup in place of a member $i$, succeed with probability at most $\varepsilon$. Then

```math
L_0+\sum_i\beta_i\ge(n-t+1)\Big((1-\gamma)\log_2\frac{1}{\varepsilon}-1\Big).
```

*Proof.* If $1-\gamma\le\varepsilon$ the right side is negative, as $`\varepsilon\log_2\frac{1}{\varepsilon}<1`$. Otherwise fix a set $T$ of $t-1$ members and a member $i\notin T$, and put $g=(w,s_T)$ and $Y=(h_0,b_T)$. Acceptance is a function of $(g,Y,s_i,b_i)$. Let $P$ be the real distribution of this tuple. Let $Q$ draw $(g,Y)$ and $s_i$ independently, with a uniform string of $\beta_i$ bits for $b_i$. Lemma 1 gives $\mathrm{KL}(P\Vert Q)\ge(1-\gamma)\log_2\frac{1}{\varepsilon}-1$. Since $s_i$ is independent of $g$, the chain rule gives

```math
\mathrm{KL}(P\Vert Q)=I(s_i;g,Y)+\beta_i-H(b_i\mid g,Y,s_i)\le I(s_i;Y\mid g)+\beta_i.
```

The seeds outside $T$ are independent given $g$, so $`\sum_{i\notin T}I(s_i;Y\mid g)\le L_0+\sum_{j\in T}\beta_j`$. Add the $n-t+1$ inequalities. ∎

For $1-\gamma>\varepsilon$, the first inequality of Lemma 1 gives the sharper $d(1-\gamma\Vert\varepsilon)$ bits for each of the $n-t+1$ seeds, which is $\log_2\frac{1}{\varepsilon}$ at $\gamma=0$. If one run costs $2^u$ steps, searches included, then $\lambda$ bits of security mean $\varepsilon=2^{u-\lambda}$. Quantum members can do better, because acceptance can be tested offline. If a run succeeds with about the same probability $p$ for all accounts, amplitude amplification finds an accepted withdrawal in about $p^{-1/2}$ runs. Resisting $2^{\lambda-u}$ such runs needs $p$ of about $2^{2(u-\lambda)}$ or less, and taking $\varepsilon=p$ about doubles the bound.

With no backups and no record of the account on the chain, the address has to carry all these bits. This is because $h_0$ is then a function of the address and the payer's randomness. We can move that randomness into $w$ and take the address as $h_0$, without changing either probability.

## E. The bounds in numbers

We compute these figures with [floors.py](../../code/wallets/memoryless-wallet-barriers/floors.py), at privacy errors chosen for illustration. The loads are 100 or 50,000 transactions per second, each with one envelope and two nullifiers. So a day has $N=8.64\cdot 10^6$ or $4.32\cdot 10^9$ envelopes, and the factor $N$ in Theorem 2 costs 23 or 32 bits for a day's history. An epoch, which is 4,096 blocks of 75 seconds, has $n=6.144\cdot 10^7$ or $3.072\cdot 10^{10}$ nullifiers. We count these as independent entries.

**Scans.** Take a placement with $\ell=4$ and $\kappa=16$, at $\varepsilon_K=2^{-80}$ and $\delta=\gamma=2^{-40}$. Theorem 7(c) forces about $2.7\cdot 10^5$ or $1.35\cdot 10^8$ probes per day, so that $t\kappa$ is $N/2$ to seven digits. Or let each envelope have one tag, and let the wallet look up $q=2^{20}$, with $p=2^{-20}$ and $\delta=2^{-64}$. By Theorem 7(a) and (b), an address holder then has advantage about $2^{-21}$ with two sends, and 0.999 with $2^{30}$.

Theorem 9 reaches much less far. At $\delta=2^{-40}$ it forces $b\ge 2^{20}$ for $\alpha\le 31$ if $\varepsilon_K=2^{-80}$, and for $\alpha\le 159$ if $\varepsilon_K=2^{-208}$. These are the advantages of a distinguisher with time $2^{48}$, against 128 and 256 bits of security, if the advantage is linear in the time. In a table of $2^{30}$ cells, the first case covers one probe and the second five. Each doubling of the time takes one from $\alpha$, so the one probe lasts up to time $2^{49}$, and the five, which need $\alpha=143.1$, up to $2^{64}$. Three readings of a day's board of 1,616-byte envelopes come to $2^{38.3}$ or $2^{47.3}$ bits, so at the higher load a time of $2^{48}$ leaves $\mathsf{Pre}$ under two steps per bit.

**Status.** At $\eta=0$ and $\varepsilon+\vartheta=2^{-40}$, Theorem 13(d) gives 40 bits per entry, which is 0.307 or 153.6 GB per epoch. At $\eta=\vartheta=0$ and small $\varepsilon$, the 1.4427 bits per entry of Theorem 13(b) come to 11.1 MB or 5.54 GB. It takes shown-key privacy, and not only a low rate of false alarms, to force 40 bits on an unspent note. A client could read a filter of rate $s$, and go on to one of rate $2^{-40}$ only if $v$ passes. This costs $\log_2\frac{1}{s}+40s$ bits per entry on average, which is 10.04 at $s=2^{-10}$, but its shown-key privacy is only of order $s$.

The first cap in Theorem 15 is far below these figures, at 337.5 bytes or 169 kB for $\lambda=128$. The transfer runs $\lambda^2$ sessions, each on a new list of $n$ entries. Alice's advantage is at most $\lambda(3/4)^{\lambda}+\lambda\vartheta$, with $\vartheta$ for her time and that of all the sessions. The first term is $2^{-46}$ at $\lambda=128$. Taking $\lambda=308$ brings it to $2^{-119.6}$, and the cap to 58.3 bytes or 29 kB. With $\varepsilon$ and $\eta$ at most $2^{-40}$, the error $\lambda^2\max(\varepsilon,\eta)$ is at most $2^{-26}$ for $\lambda=128$ and $2^{-23.4}$ for 308.

For the larger cap, take a mean of 4 bits per entry for a spent note, which is 30.7 MB or 15.4 GB. Let $\varepsilon$ and $\eta$ be at most $2^{-40}$, and let no session download more than 256 bits per entry. With $k=64$ notes for each position and $\lambda=128$, the transfer combines 4,097 accepted sessions, and runs about $2^{18}$ sessions on average and at most about $2^{25}$, each on $kn$ new notes. Its error is at most about $2^{-22}$, and Alice's advantage at most about $2^{-21}+4097\vartheta$. Each further bit per entry doubles $k$, and more than doubles the sessions, the error and the first term of the advantage. The reduction needs $\log_2k$ above the bits per entry and $`k\varepsilon<1`$, so at $\varepsilon=2^{-40}$ it gives out before the 40 bits of Theorem 13(a).

**Joint payments and cancels.** Three parties need 5 turns and 3 commitments or checks, while 16 parties need 31 and 120. For a blind cancel of $k=100$ notes, take $\sigma=4$, $N=2^{40}$, $\varepsilon_L=2^{-80}$ and $\xi=2^{-128}$. If it inserts fewer than 100 values, it succeeds with probability at most $2^{-25.7}$.

**Shared accounts.** At $\gamma=0$ and $\varepsilon=2^{-128}$, the sharper form of Theorem 23 asks for 128 bits for each seed, which is 256 bits for a 2-of-3 account, and 384 for 3-of-5. So a 32-byte address alone has room only for $n-t+1\le 2$. The bound is slack for the opening table's 1,667-byte address, which has room for $n-t+1\le 104$. At $\varepsilon=2^{-256}$ the bits double, and the two addresses have room for 1 and 52.

**The cell design.** Its count of $3m-2$ turns is a sketch, which starts once the parties have agreed on the layout and the nets. They then exchange nonces, digests and proofs (B.7 of [the design](../systems/cell-design.md)), in three flows of $m$ sends each. The last sender in each of the first two flows can open the next in the same turn, which saves two.

The design's default KEM has unlinkable addresses. With ML-KEM-1024 they fall into eight classes, so $\varepsilon_A$ is $1/8$ against a holder of one address and near 1 against a holder of many, and Theorem 11 says little. The opening table counts only what a scan must read. [The scanning wallet's](scan-stateless-wallet.md) guarantees about lost or stale state are for clients that read whole transaction bodies, which take 2,378 bytes with a 512-byte memo, against the scan's 1,784 (Section G there). [The comparison of daily reads](../systems/daily-reads.md) sets such scans beside wallets that keep state.

## F. Ways around the bounds, and open cases

Several published schemes search faster by relaxing one of our hypotheses. [Bellare, Boldyreva and O'Neill](https://eprint.iacr.org/2006/186) trade privacy for search time with deterministic tags, and [Pu, Thyagarajan, Döttling and Hanzlik](https://eprint.iacr.org/2023/1148) give post-quantum detection with false hits. [Emura, Ohigashi and Sugio](https://eprint.iacr.org/2026/703) let a sender that keeps state link its ciphertexts in a hidden structure. The anonymous routers of [Bünz, Hu, Matsuo and Shi](https://eprint.iacr.org/2021/1242) and of [Fernando et al.](https://eprint.iacr.org/2022/1395) fix their routes in a setup. [Corrigan-Gibbs and Kogan](https://eprint.iacr.org/2019/1075) answer private lookups in sublinear online time, and [apply this to blocklists](https://eprint.iacr.org/2021/345), using hints that a wallet would have to keep.

Here are four more routes, each only a sketch.

- *One ciphertext for several payees.* A transaction carries one ciphertext, and pays its repeat payees under keys that the payer rebuilds from its own key and the chain. This keeps shape-only privacy and key privacy. It gives up payer anonymity, and a payee can no longer judge each output on its own.
- *Helpers with secrets.* In each period, helpers certified by a permanent signing key build lookup tables by secure computation. [Benhamouda, Jain, Komargodski and Lin](https://eprint.iacr.org/2021/378) give a related tool from LWE. Privacy needs one signed list of helpers per period across all forks, so the signer must keep state or be deterministic. It also needs decryption in fixed time, a fixed time for crediting payments, and no exception for a wallet that is restoring.
- *Status from replicated servers.* The wallet retrieves privately from several servers, of which one is honest, with a request bound to a digest of the period's entries. [Döttling et al.](https://eprint.iacr.org/2023/404) build the related laconic encryption from LWE. Randomness must not be replayed on two forks, and lookups must be chosen before the table's salt is known. We do not know whether this beats the scan.
- *One tag per pair.* With a CCA-secure KEM to share the pads, tags meet both $\binom{m}{2}$ commitments and $2m-1$ turns, much like the committed pads in Proposition 6 of [balance by masked sums](../commitments/masked-sum-balance.md). At 32 bytes for each tag, shared by its two ends, and 8 for each $z_i$, they cost $16(m-1)+8$ bytes per party. In the cell design, the proof of every cell (its unit of a transaction) would also make a number of hash calls linear in a cap on the number of parties, and that cap must be large enough. The parties' encryption must be misuse-resistant, each party's range of cells must be bound to the list of parties, and every verifier must check the public sum. Some key agreement is unavoidable if the parties share no secret and talk over public channels that identify the sender, by Theorem 1 of [the barriers for value commitments](../commitments/value-commitment-barriers.md).

We conjecture that, with ideal obfuscation and honestly made envelopes, $U$ wallets can find their payments with total work asymptotically below the $NU$ of the plain scan, where $U$ grows with $N$. The evidence is [keyless message detection](../delivery/keyless-message-detection.md), which on its own assumptions has near-linear preprocessing, even against malicious payers. If the conjecture holds, a general bound on scanning cannot rest on such envelopes alone, as ours do.

These cases are open, besides those raised above.

- *Scans.* What can be proved for many fixed probes, for features that depend on keys, or for placements that are not defined on every envelope? What about payees who register or respond, and a wallet's own records? For adaptive readers of heavy cells that show a rounded count of their receipts, keyless message detection rules out a bound of $N^{\Omega(1)}$ probes, under its assumptions. And does Theorem 7(c) need its condition on the salt?
- *Sizes.* Are there lower bounds on the size of a ciphertext or an address, for linear lattice schemes or for black-box constructions?
- *Status.* Does Theorem 13 extend to many notes, or to several periods read together under hit privacy alone? Does Theorem 16 extend to tables with digests?
- *Joint payments.* Does Theorem 20 hold without L4 and L5? Does one tag per pair hide nets from full collusion, with neither session memory nor commitments that add? What must joint proving cost, or a threshold that does not show on chain?
- *Quantum attackers.* Which statements carry over, beyond those named in Section A?

**Lean and code.** [The Lean files](../../lean/wallets/memoryless-wallet-barriers/README.md) prove the two steps of Theorem 20 that are about graphs: `one_bad` is the last step of (a), and `star` is the last step of (c). Both take the outcome of the replay argument as a hypothesis. [The scripts](../../code/wallets/memoryless-wallet-barriers/README.md) evaluate the bounds, and check Theorem 13 and steps of Lemma 6 and Theorems 8, 11 and 20 on small cases.
