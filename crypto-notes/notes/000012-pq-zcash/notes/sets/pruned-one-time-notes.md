# Lower bounds on storage and reads in a pruned ledger

In Zcash a *note* is a hidden coin. Spending it publishes a *nullifier*, which validators remember so that the note cannot be spent again. [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, lets them forget. A note's nullifier changes with each *epoch*, a fixed run of blocks, and validators *prune* the old ones. A spend must then prove that its note was not spent in the pruned epochs, and a *sync service* extends that proof for each note, one epoch at a time ([Chapter 5](../../05-sets.md)).

How much more could a cleverer design save? Perhaps everyone, archives included, could forget spent notes. Perhaps a service could share its hashing among many notes, or a spend could read less by taking several messages. We give each of these hopes a model and prove a lower bound in it. The wallet that we have in mind is *stateless*: its files are only a cache, and may be lost or copied.

The bounds tell us how costs must grow. At realistic sizes they lie far below what designs really pay, and none of them counts the cost of proving or verifying.

## The three bounds

### Somebody stores bits for every output

Suppose that a wallet must recover its past payments from its seed and from whatever the ledger has kept. Then the ledger's store must tell paid keys from unpaid ones, as a Bloom filter tells members from non-members.

Say that $N$ random keys have been paid, and that every state of the store accepts at most one key in a thousand. One state can then serve at most a fraction $1000^{-N}$ of the possible lists of paid keys. So there must be at least $1000^N$ states, which takes about 10 bits per key. In general, if unpaid keys are accepted at rate $\eta$, each output paid to a new key costs about $\log_2(1/\eta)$ bits, and the entropy of the values and memos comes on top (Theorem 1). This needs no computational assumption, and it does not help to hand the data to a trusted party, since we count that party's storage too.

So far we have nearly restated what recovery from a seed means. Why not recover only the unspent notes? The more interesting finding is that privacy can forbid this. Suppose that a viewing key shows incoming payments, and is not meant to show whether they have been spent. If the ledger dropped a spent note, the key's holder would see it vanish. So if notes can stay unspent forever, spent ones must stay findable too (Theorem 2). If an observer can see the store's size, then hidden dummy inputs have a similar effect (Theorem 3). So does a simulator for spends, when tokens have no value (Theorem 4).

Take a thirty-year history that pays random values to new keys, and wallets that scan it and can prove their payments at 128-bit security. Under the assumptions of Section E, we compute 10.4 bytes per output at 100 transactions per second, and 8.7 at 50,000. If wallets must also name each output's position, the figures are 15.1 and 14.5. So such a payment, with two outputs, must leave 17 to 30 bytes behind. [By our count](../../code/shared/tachyon-sizes), a Tachyon payment with two inputs and two new notes leaves 775 bytes on chain, once its proof has been merged with those of a full block.

These bounds count *inclusion data*, which shows that a note was created. For *exclusion data*, which shows whether it was spent, we prove here only about one bit per use of a valueless token. None of this forbids pruning nullifiers.

### Batching leaves the hashing linear in a note's age

The other two bounds apply only to schemes that *heal*: if a transaction is dropped after its nullifier has been seen, a retry shows nullifiers that cannot be linked to it. A note then has many *versions*, the values that spends at different times would have published. They look unrelated, and any one of them might have been mined, so a later spend must rule out each. The [bounds on healing](healing-exposed-nullifiers.md) work out what that costs in reads, and show that a batch of notes can share them.

Can a batch share its hashing too? Let a helper receive a short state from each of many wallets. It must decide, for each note, whether any of its versions was mined, and it may read the ledger for free. Suppose that versions do not depend on the chain, and that a random oracle is the only cryptography apart from proofs, which we treat as ideal. Then on a busy ledger the bits that the helper needs per note, from the wallet's state and the oracle's answers together, still grow linearly with the number of versions (Theorem 5). The proof routes each of the helper's queries to at most three notes, which turns the batch into one conversation with each note.

This bound is tiny: 0.02 to 0.03 queries per note per epoch, for a ten-year-old note, a 256-bit state and 512-bit answers. Those figures also need very strong healing. If $q$ queries can link versions with advantage $q/2^{128}$, the bound is vacuous for a block's worth of notes at 50,000 transactions per second.

### More messages reduce the reads only to a root

Now let a spend take up to $r$ messages, and let a censor defeat $T$ attempts by dropping one message of each. With $r=1$, every attempt exposes a version. With more messages the wallet can hide the real one among decoys, and the censor has to guess. But it still has a good choice. Some message is much likelier to be the real one than all the earlier ones together, without being too unlikely itself, and the censor drops that one.

Treat commitments and proofs as ideal, and let healing be statistical. If errors are small, and each stage of each attempt has very many look-alikes on the ledger, then a later spend needs $\Omega(T^{1/r})$ reads of short cells, in any data structure of size polynomial in the ledger's (Theorem 6). Here $T$ counts attempts rather than the note's age. We meet that exponent with a scheme that we call the *ladder* (Proposition 7), but only in a game that does not require the spend ever to complete. One dropped message can strand a ladder's note for good. The ladder also adds fees and waiting, and it does not suit a stateless wallet.

Take two messages, thirty years of attempts and a healing distance of $2^{-21}$. The ladder then makes 360 lookups. If double spends are impossible, a proof must open 5 cells at 100 transactions per second and 10 at 50,000, or 0 and 1 if it may also rely on a 5 MB table. If they have probability $2^{-128}$, the bound is 2 and 7 reads, proved or not. Section E gives the conditions.

## Related work

The storage bounds extend the bound on filters by [Carter et al.](https://doi.org/10.1145/800133.804332) (STOC 1978), which [Naor and Yogev](https://eprint.iacr.org/2015/543) recount in their study of Bloom filters under attack. Closest in purpose are [Christ and Bonneau](https://eprint.iacr.org/2022/1478), who show that a stateless blockchain needs either linear global state or a near-linear rate of updates to its users' proofs. Their Corollary 2 asks for about one bit of state for each statement whose proof stays valid without updates. Theorem 4(b) also asks that old caches stay valid. It counts about one bit per use, even on a schedule that leaves a single token unused, and for that it needs privacy.

The batch bound has a relative in RFID. [Damgård and Østergaard](https://eprint.iacr.org/2006/234) show that, with strong privacy, independent keys and only symmetric cryptography, a reader must try virtually every tag's key. We remove the random oracle by learning its likely queries, as [Barak and Mahmoody](https://eprint.iacr.org/2008/032) do for key agreement. [Haitner, Omri and Zarosim](https://eprint.iacr.org/2012/573) remove oracles from other two-party tasks, and [Lin, Mook and Wichs](https://eprint.iacr.org/2025/552) from private information retrieval. Hiding which round is the real one is a technique from fair computation. [Gordon, Hazay, Katz and Lindell](https://eprint.iacr.org/2008/303) draw that round from a geometric distribution, and [Gordon and Katz](https://eprint.iacr.org/2008/206) draw it uniformly. [Asharov](https://eprint.iacr.org/2014/098) builds on the first protocol, and [Bailey, Miller and Sattath](https://eprint.iacr.org/2022/1318) on the second.

This page extends our bounds on healing, [private witness upkeep](../wallets/private-witness-upkeep.md), [the bytes a ledger keeps](../wallets/kept-bytes-short-names.md) and [stateless wallets](../wallets/memoryless-wallet-barriers.md).

## A. Notation and tools

All spaces are finite. Honest parties are classical, and so are the tests that our proofs use against privacy. A scheme with classical honest parties that is private against quantum tests of the same resources is private against ours, so the bounds apply to it too. Two distributions are $\delta$-*close* for a class of tests if no test in the class accepts them with probabilities more than $\delta$ apart.

We write $H$, $I$ and $\mathrm{KL}$ for entropy, mutual information and relative entropy, all in bits. The binary entropy and the binary divergence are

```math
h(x)=-x\log_2x-(1-x)\log_2(1-x),\qquad d(x\Vert y)=x\log_2\frac{x}{y}+(1-x)\log_2\frac{1-x}{1-y}.
```

The quantity $d(1-\varepsilon\Vert\eta)$ recurs. It is the information needed by a test that misses a true case with probability $\varepsilon$ and accepts a false one with probability $\eta$, and at $\varepsilon=0$ it is $\log_2(1/\eta)$.

Put $\varphi(x)=x\ln x-x+1$ with $\varphi(0)=1$, and $`c=c_{\tau}=\varphi(\tau)/\ln 2`$ for $`0<\tau<1`$. For example, $`c_{1/2}\approx 0.22`$. Other letters are local to their section. Euler's number is the upright $\mathrm{e}$, since Section C uses $e$ as an index.

We use the chain rule, data processing, the joint convexity of $d$, and the log-sum inequality $\mathrm{E}[w\log_2(w/\beta)]\ge\mathrm{E}[w]\log_2(\mathrm{E}[w]/\mathrm{E}[\beta])$. We also use Fano's inequality: if an $m$-bit variable $X$ can be guessed from $V$ with error $p$, then $H(X\mid V)\le h(p)+pm$, and for a single bit $H(X\mid V)\le h(p)$. The remaining tools are collected in one lemma. Its part (d) says that it costs information to make many outcomes much less likely than they were.

**Lemma 1 (information inequalities).**

- (a) $d(x\Vert y)\ge x\log_2\frac{1}{y}-h(x)$. On $x\ge y$ the function $d$ is non-decreasing in $x$ and non-increasing in $y$.
- (b) If $X_1,\ldots,X_n$ are independent given $Z$, then $\sum_iI(X_i;Y\mid Z)\le I(X_1\ldots X_n;Y\mid Z)$.
- (c) If $X$ and $X'$ are independent given $Z$, then $I(X;Y\mid Z)\le I(X;Y\mid X',Z)$.
- (d) If $g$ is a probability density with respect to $\nu$, then $`\mathrm{KL}(g\nu\Vert\nu)\ge c_{\tau}\,\nu\{g<\tau\}`$.
- (e) If $P$ is a distribution on a product space with marginals $P_i$, and $\mu=\prod_i\mu_i$, then $\sum_i\mathrm{KL}(P_i\Vert\mu_i)\le\mathrm{KL}(P\Vert\mu)$.

*Proof.* (a) We have $d(x\Vert y)=-h(x)+x\log_2\frac{1}{y}+(1-x)\log_2\frac{1}{1-y}$. On $x\ge y$ its partial derivatives are $\log_2\frac{x(1-y)}{y(1-x)}\ge 0$ and $\frac{(y-x)\log_2\mathrm{e}}{y(1-y)}\le 0$.

(b) For $X=X_1\ldots X_n$, subtract $H(X\mid Y,Z)\le\sum_iH(X_i\mid Y,Z)$ from $H(X\mid Z)=\sum_iH(X_i\mid Z)$.

(c) $I(X;Y\mid Z)\le I(X;Y,X'\mid Z)=I(X;Y\mid X',Z)$.

(d) Since $`\mathrm{E}_{\nu}[1-g]=0`$, the divergence is $`\mathrm{E}_{\nu}\varphi(g)/\ln 2`$. Also $\varphi'(x)=\ln x$ and $\varphi(1)=0$, so $\varphi\ge 0$ and $\varphi$ decreases on $[0,1]$.

(e) $\mathrm{KL}(P\Vert\mu)-\sum_i\mathrm{KL}(P_i\Vert\mu_i)=\sum_iH(P_i)-H(P)\ge 0$. ∎

## B. Storage

### B.1 The model and the counting lemma

A *setup* $\sigma$ is drawn before any payment, and is not counted as storage. It may hold public parameters and a random oracle. It may also hold the secrets of *helpers*, the services that assist wallets, and the randomness that they use to answer reads. An algorithm $\mathsf{Gen}$ draws a key $k$ without seeing the ledger. Keys are independent and identically distributed given $\sigma$, and a key includes the randomness that its wallet uses to read.

A *history* is an honest run of the ledger on a fixed schedule of transactions. Each output has a *position* in the schedule and a *content*, which is its value and memo. Contents may be drawn at random. An output is *fresh* if its key is a new draw of $\mathsf{Gen}$ that receives nothing else. A note is *live* until it is spent, and *idle* if it is never spent. Notes may stay idle forever.

The *store* $\mathsf{St}$ is the bit string of everything beyond $\sigma$ that validators, archives and helpers hold at the end. Their secrets are included, so it does not matter how far they are trusted. The store's size is *visible* if tests may read $|\mathsf{St}|$.

The wallet has its seed and nothing else. We model it by a *reader* $\mathsf{Rd}(k,\mathsf{St})$, a fixed function of $(\sigma,k,\mathsf{St})$ that returns a content or $\bot$. Output $i$, with key $k_i$ and content $x_i$, is *found* if $\mathsf{Rd}(k_i,\mathsf{St})=x_i$, so a reader that adds a false item to the true one has missed. The output is *found within* $S$ if also $|\mathsf{St}|\le S$.

Finally, let $`k^{*}`$ be one more draw of $\mathsf{Gen}$, independent of the run given $\sigma$. The run's *false-accept rate* $\eta$ is a bound on the probability that $`\mathsf{Rd}(k^{*},\mathsf{St})\ne\bot`$.

The storage bounds rest on one count. The store must hold enough information about each key to recognize it, and enough about each content to return it.

**Lemma 2 (counting).** Let $k_1,\ldots,k_N$ be keys, and let $x=(x_1,\ldots,x_N)$ be $m$-bit contents independent of $(\sigma,k_1,\ldots,k_N)$. Let $\mathsf{St}$ be any string with false-accept rate $\eta$. Suppose that the mean over $i$ of $\Pr[i\text{ is found within }S]$ is at least $1-p$, where $1-p\ge\eta$.

- (a) $`S+1\ge N\,d(1-p\Vert\eta)`$. If also $p\le 1/2$, then $`S+1\ge N\,d(1-p\Vert\eta)+H(x)-N(h(p)+pm)`$.
- (b) If the $x_i$ are independent and take no value with probability above $2^{-\theta}$, then $`S+1\ge N\,d(1-p\Vert\eta 2^{-\theta})\ge N((1-p)(\log_2\frac{1}{\eta}+\theta)-1)`$.
- (c) Let the reader return one pair of a position and a content, or $\bot$, and let output $i$ count as found only if that position is $i$. Then (a) and (b) hold with $\eta/N$ in place of $\eta$.

*Proof.* Let $Y=\mathsf{St}$ if $|\mathsf{St}|\le S$ and $Y=\bot$ otherwise, and let the reader return $\bot$ on $Y=\bot$. There are $2^{S+1}-1$ strings of length at most $S$, so $H(Y)\le S+1$.

(a) With $k=(k_1,\ldots,k_N)$, the chain rule splits the store's information into a part about the keys and a part about the contents:

```math
S+1\ge I(Y;k\mid\sigma)+I(Y;x\mid k,\sigma).
```

By Lemma 1(b), the first term is at least $\sum_iI(Y;k_i\mid\sigma)$. Each summand is the divergence of the distribution of $(\sigma,k_i,Y)$ from that of $`(\sigma,k^{*},Y)`$. The test $\mathsf{Rd}\ne\bot$ tells these apart. It passes with probability at most $\eta$ under the second, and with probability at least $1-p$, on average over $i$, under the first. So data processing, convexity and Lemma 1(a) bound the sum below by $`N\,d(1-p\Vert\eta)`$.

The second term is non-negative, and equals $H(x)-H(x\mid Y,k,\sigma)$. Let $p_i$ be the reader's error on output $i$. Fano's inequality gives $H(x\mid Y,k,\sigma)\le\sum_i(h(p_i)+p_im)$. For $p\le 1/2$ this is at most $N(h(p)+pm)$, since $h$ is concave and increases on $[0,1/2]$.

(b) Now the pairs $(k_i,x_i)$ are independent given $\sigma$. Argue as for the first term, with the test that the reader returns the pair's content on the pair's key. A pair drawn independently of $Y$ passes with probability at most $\eta 2^{-\theta}$.

(c) In summand $i$, let the test also require that the reader names position $i$. For $`k^{*}`$ these $N$ events are disjoint, so their probabilities have mean at most $\eta/N$. Joint convexity of $d$ and Lemma 1(a) finish as before. ∎

If the reader returns a list of at most $\zeta\le 2^{\theta}$ contents, the same proof gives (b) with $\theta-\log_2\zeta$ in place of $\theta$.

The count is largest for a history that pays many different keys, and a real history may reuse its keys. But suppose that the store's size is visible. Then a history that took much less room than another would give itself away, so privacy carries a bound from one history to the other.

For reused keys we need *joint spends*, meaning that one transaction may spend notes of several keys. We also need a measure of key privacy. Take any two honest histories that differ only in the key that receives one output, and spends it if it is spent. Let $\delta_K$ be such that they are $\delta_K$-close for the *size test* $|\mathsf{St}|\le S$.

**Lemma 3 (transfer).** Let histories $X$ and $Y$ be $\gamma$-close for the size test, and let $Y$ pass it with probability $1-g$. If an output of $X$ is found with probability $1-\varepsilon$, then it is found within $S$ with probability at least $1-\varepsilon-g-\gamma$. Further, with joint spends, every history $Y$ with $N$ outputs is $N\delta_K$-close, for the size test, to a history $X$ with the same transactions, contents and spends in which every output is fresh.

*Proof.* The first claim is a union bound. For the second, give the outputs new keys one at a time. Joint spends keep every intermediate history honest, and the $N$ distances add. ∎

We call $N\delta_K$ the *transfer loss*. After a transfer, $\varepsilon$ and $\eta$ are the true rates of the honest run $X$. A small $\delta_K$ is akin to the ledger indistinguishability of [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) in Zerocash, against an observer that holds no key and sees the size. A visible registry of keys makes $\delta_K$ large, and a store of hidden size is outside the lemma.

How small must $\eta$ be? If a false accept comes with evidence that convinces others, then it is a forgery, and must be as rare as one.

**Lemma 4 (from forgery to $\eta$).** Suppose that whenever $\mathsf{Rd}\ne\bot$, the reader also returns evidence that a public verifier accepts. Let adversaries have access to all of $\sigma$ and $\mathsf{St}$ that the reader uses. Suppose that one can draw a key and run the reader in $w$ steps, and that $w$-step adversaries produce accepted evidence for a key that was never paid with probability at most $w/2^{\lambda}$. Then we may take $\eta=w/2^{\lambda}+\pi_0$, where $`\pi_0\le N\Pr[k^{*}=k]`$ is the probability that $`k^{*}`$ is one of the $N$ paid keys.

*Proof.* Drawing $`k^{*}`$ and running the reader is such an adversary, unless $`k^{*}`$ was paid. ∎

We take $\pi_0$ to be negligible, which gives $\log_2\frac{1}{\eta}\ge\lambda-\log_2w$. For example, scanning $2^{37.5}$ outputs at $2^{16}$ steps each leaves 74.5 bits at $\lambda=128$. A longer scan leaves fewer, which is one reason why the bound per output is lower on a busier ledger. The cost $w$ also includes any search over contents.

For a live note, the evidence is a spend of non-zero value. For a spent one it is a proof that discloses the payment, so the lemma needs sound disclosure from the seed and the chain. This is the natural target when reads are public or helpers are malicious. If reads pass through an honest key holder who limits requests, a design may accept a larger $\eta$.

### B.2 History and viewing keys

Counting and transfer together give the bound for a seed that recovers everything it was ever paid. Part (a) shows how much entropy the values can have, given that they must add up. Part (b) is what remains for reused keys when the transfer loss is large.

**Theorem 1 (history).** Let $X$ be a history with $N$ fresh outputs, spent or not, whose $m$-bit contents $x$ are independent of keys and setup. Let its outputs be found with probability $1-\varepsilon$ on average, and let $\eta$ be its false-accept rate. Let a history $Y$ be $\gamma$-close to $X$ for the size test, and have $|\mathsf{St}|\le S$ with probability $1-g$. If $p=\varepsilon+g+\gamma\le\min(1/2,1-\eta)$, then

```math
S+1\ge N\,d(1-p\Vert\eta)+H(x)-N(h(p)+pm).
```

For $Y=X$ we have $\gamma=0$, and the size need not be visible. If the reader names the output's position, $\eta$ may be replaced by $\eta/N$. Further:

- (a) Let there be $U$ live notes of total value $V$, where $U\le N$ are even and $2V/U$ is an integer. Let transactions have two inputs and two outputs, and take no fee from the notes. With joint spends, there is such an $X$ with $H(x)\ge\frac{N}{2}\log_2(2V/U+1)$. Without them, there is a history with $N$ outputs for which the display holds with $N/2$ in place of $N$ and $H(x)=\frac{N}{2}\log_2(\lfloor V/U\rfloor+1)$. In that history each key has two outputs, and counts as found if its reader returns either.
- (b) Let $Y$ pay its $N$ outputs to $A$ distinct keys, with joint spends and $\delta_K$ as in Lemma 3. In every honest history, let the reader of a paid key return $\bot$ with probability at most $\varepsilon$, and let the false-accept rate be at most $\eta$. Then for every $\delta_K$,

```math
S+1\ge\min\Big(N,A+\Big\lfloor\frac{1}{4\delta_K}\Big\rfloor\Big)\Big(\big(\tfrac{3}{4}-\varepsilon-g\big)\log_2\frac{1}{\eta}-1\Big).
```

*Proof.* The first display follows from Lemmas 3 and 2(a), with Lemma 2(c) for named positions.

(a) Run $U/2$ sequences of transactions, each funded by issuance. Each later transaction spends both outputs of the one before it. Every transaction pays $(v,2V/U-v)$, with $v$ uniform in $`\{0,\ldots,2V/U\}`$, and the $N/2$ values $v$ are independent. Without joint spends, pay both outputs of a transaction to one new key, and draw $v$ from $`\{0,\ldots,\lfloor V/U\rfloor\}`$ so that either value determines it. Then apply Lemma 2(a) to the $N/2$ keys, with content $v$.

(b) Of the $N-A$ outputs that go to a key paid earlier, give fresh keys to $\min(N-A,\lfloor 1/(4\delta_K)\rfloor)$. The new history is $\frac{1}{4}$-close to $Y$ for the size test, and pays the stated number of independent keys. Apply Lemma 2(a) with $m=0$, and then Lemma 1(a). If $`\frac{3}{4}-\varepsilon-g<\eta`$ the claim is trivial, since $`\eta\log_2\frac{1}{\eta}<1`$. ∎

Lemma 4 needs non-zero values. To use it with joint spends in (a), draw $v$ from $`\{1,\ldots,2V/U-1\}`$. That turns $2V/U+1$ into $2V/U-1$, and changes no figure in Section E.

The bound with $\eta/N$ is the natural one under Lemma 4, because a disclosure proof opens one particular output. Its term for the keys is also tight to within a bit per output. Store an ordered array of $j$-bit tags, each an independent uniform function of the key and the position. This has $S=Nj$, and both $\eta$ and $\varepsilon$ are at most $N2^{-j}$, which we take to be small. The array is not a payment scheme, since a payer cannot compute the tag.

For reused keys the full bound needs $N\delta_K\ll 1$. Here is a sketch of a store that escapes it otherwise: a trusted party keeps one tag per key, and pads their number with noise of width $1/\delta_K$. Similarly, a memo adds only its entropy to the bound. Its full length counts only through Lemma 3, when the use of memos is hidden.

**Viewing keys.** Suppose now that a design gives up on history, and promises only that live notes are found. Let $k$ be an *incoming viewing key*, which shows the payments that an address receives. Let $\mathsf{Rd}$ be its reader, and $\eta$ the rate at which it credits an unpaid key.

Say that Alice and Bob each hold a note of value 5, and that only one of the two is spent. If it is Bob's, then Alice's is live, and her viewing key must find it. If that key cannot tell which note was spent, it must find hers in the other case too.

To make this precise, let notes carry a public *class*, such as their age, which a spend need not hide. Let $A$ be a history, and $\mathcal{P}$ a set of $P$ fresh outputs that are spent in $A$. Suppose that for each class met by $\mathcal{P}$ and each possible value there is an idle note, created before the spends of that class. For $j\in\mathcal{P}$, let $B_j$ be $A$ with one swap: the idle note with the class and value of $j$ is spent in its place, and $j$ stays idle. We make two hypotheses.

- *Live notes are found.* Output $j$ is found in $B_j$ with probability $1-\varepsilon$.
- *Blindness.* $A$ and $B_j$ are $\delta$-close for a test that holds $(k_j,x_j)$ and runs the reader once, at the end.

**Theorem 2 (viewing key).** Under these hypotheses, let $A$ have $|\mathsf{St}|\le S$ with probability $1-g$, and let the contents of $\mathcal{P}$ be independent of keys and setup. If $p=\varepsilon+\delta+g\le 1-\eta$, then Lemma 2 applies to the $P$ outputs with this $p$. In particular, for independent values uniform in a set of size $2^{\theta}$,

```math
S+1\ge P\Big((1-p)\Big(\log_2\frac{1}{\eta}+\theta\Big)-1\Big).
```

*Proof.* The history $B_j$ is honest, since the two notes have equal value and class. Checking whether $j$ is found is a test of the allowed kind, so $j$ is found in $A$ with probability at least $1-\varepsilon-\delta$. The run $A$ is the same for all $j$. Add $g$, and apply Lemma 2 in $A$. ∎

Each output needs just one swap, so no factor $N$ multiplies $\delta$. The size need not be visible, and age need not be hidden. One idle note for each value in $`\{0,\ldots,2^{\theta}-1\}`$ ties up a total value of less than $2^{2\theta-1}$ per class.

Take the sequences of Theorem 1(a) with a single class, and first issue one idle note of each value up to $2V/U$. Then every spent output may be a payment, and Lemma 2(a) applies with $P=N-U$. If one output of each transaction is change, which the viewing key does not see, then $P=(N-U)/2$.

In effect, a blind viewing key recovers its incoming history, which brings us back to Theorem 1. As there, a reused key needs Lemma 3 and its hypotheses. A viewer that keeps a cache, notes that expire and classes that hold no idle notes are all outside the theorem.

### B.3 One shape with free dummies

A common way to make transactions look alike is to give them all two inputs and two outputs. A payer with only one real input adds a *dummy*, which anyone can make at no cost. But a transaction with two real inputs leaves the number of live notes unchanged, while one with a dummy raises it by one. If the store's size is visible and must not betray which happened, the store has to grow in both cases. We show this for a reader that finds only live notes.

Let $v_0>0$ be the least value that the scheme must keep spendable. Let each transaction take a fee $\phi\ge 0$ out of the notes, and allow joint spends. We build histories from *relays*. A relay holds two fresh notes of value at least $v_0$: a *baton*, of value $\alpha$, and a *pile*, of value $\beta$. Each *step* takes a preset amount $y\ge v_0$ from the baton, where $\alpha-y-\phi\ge v_0$, and pays two fresh outputs. It comes in two forms.

| Step | Inputs | New baton | New pile | Live notes |
| --- | --- | --- | --- | --- |
| *Merge* | Baton and pile | $\alpha-y-\phi$ | $\beta+y$ | As many as before |
| *Split* | Baton and a dummy | $\alpha-y-\phi$ | $y$ | One more, as the old pile stays idle |

The new baton has the same value in both rows. So a test can be handed the baton and carry on splitting, without learning from its value which form came before. Several relays run side by side, so that every input has time to become final before it is spent.

Let $Y$ be a history whose last $k$ transactions are merge steps. Let it end with $U$ live fresh notes of value at least $v_0$, the relays' notes among them. For $0\le t\le k$, let $Y_t$ be $Y$ with its last $t$ steps turned into splits.

Our hypothesis is that *dummies are hidden*: after any prefix of $Y$, the two forms of the next step are $\delta$-close for the following tests. A test holds the keys of the new baton and of the other relays' current batons, posts further transactions, and then reads $|\mathsf{St}|$. It lacks the keys of the old baton and of both piles.

**Theorem 3 (one shape).** Let dummies be hidden. Let live notes of value at least $v_0$ be found in $Y_k$ with probability $1-\varepsilon$ on average, with false-accept rate $\eta$. Let $Y$ have $|\mathsf{St}|\le S$ with probability $1-g$.

- (a) If $p=\varepsilon+g+k\delta\le 1-\eta$, then $`S+1\ge(U+k)\,d(1-p\Vert\eta)`$. If moreover the amounts are independent and uniform in $`\{v_0,\ldots,v_0+2^{\theta}-1\}`$, then also $S+1\ge k((1-p)(\log_2\frac{1}{\eta}+\theta)-1)$, with $\varepsilon$ averaged over the $k$ new piles.
- (b) For every $\delta$, put $k'=\min(k,\lfloor 1/(4\delta)\rfloor)$ and take $\varepsilon$ and $\eta$ to be the rates of $`Y_{k'}`$. Then $S+1\ge(U+k')((\frac{3}{4}-\varepsilon-g)\log_2\frac{1}{\eta}-1)$.
- (c) Let $\ell$ relays be funded with total value $V$, where $V/\ell$ and $k/\ell$ are integers. If $k(v_0+2^{\theta}-1+\phi)+2\ell v_0\le V$, then there is such a $Y$ with $U=2\ell$, in which all transactions but the first $\ell$ are merge steps.
- (d) In any history, let transaction $t$ have at most $j_t$ inputs and at most $j_t$ outputs, where $j_t\ge 1$, and let $V_t$ be the total value of the live notes after it. Let $\chi_t=1$ if it carries issuance, meaning any value paid out beyond its inputs, collected fees included, and $\chi_t=0$ otherwise. Put $`N_0^{*}=0`$ and $`N_t^{*}=\min(N_{t-1}^{*}+j_t-1+\chi_t,\lfloor V_t/v_0\rfloor)`$. Then after transaction $t$, at most $`N_t^{*}`$ live notes have value at least $v_0$.

*Proof.* (a) $Y_t$ and $`Y_{t+1}`$ share a prefix of $Y$, differ in the form of one step, and continue with splits only. A split spends only a baton and a dummy, and the batons' values are the same in both histories. So a test of the allowed kind can play all the later steps, with keys that it draws itself, and the two histories are $\delta$-close for the size test. Hence $Y_k$ is $k\delta$-close to $Y_0=Y$.

Each split adds a live note, so $Y_k$ is an honest history with $U+k$ live fresh notes of value at least $v_0$. Lemmas 3 and 2(a) give the first bound. The $k$ new piles are never spent and their values are the amounts, so Lemma 2(b) gives the second.

(b) Apply (a) to the last $k'$ steps, and finish as in Theorem 1(b).

(c) Fund each relay by issuance, with a pile of $v_0$ and a baton of $V/\ell-v_0$. After $k/\ell$ steps the baton still has at least $v_0$.

(d) The count is at most $\lfloor V_t/v_0\rfloor$ because the live values sum to $V_t$. Transaction $t$ raises it by at most $j_t$, which settles the case $\chi_t=1$. Let $\chi_t=0$. If some input has value at least $v_0$, the rise is at most $j_t-1$. Otherwise the inputs sum to less than $j_tv_0$, so at most $j_t-1$ outputs reach $v_0$. ∎

So while $k\delta$ is small, a history with $N$ outputs and only $2\ell$ live notes can need storage for $N/2$ notes. This lasts until the batons run out, after about $V/(v_0+\phi)$ steps of the least amount. By (d), no argument that counts live notes of value at least $v_0$ can go beyond $V/v_0$.

It matters that dummies are free. If a dummy must be a real note of value zero, then $Y_k$ is not an honest history, and the theorem does not apply.

### B.4 Simulatable uses

Privacy is often defined by simulation: a spend must look like a message that a simulator makes without any note's key. The simulator's message uses up nothing. So if the store's size is visible, a ledger on which many notes have been spent needs about as much room as one on which none has. We prove this for *tokens*, which have no value or content and can each be used once. The reader simply accepts or rejects a key.

The schedule issues $N$ tokens to fresh keys, and has $M$ *use slots*. We ask three things of every valid run.

- Except with probability $\varepsilon$, an unused token is accepted and $|\mathsf{St}|\le S$.
- A key that was used, or never issued, is accepted with probability at most $\eta$.
- $|\mathsf{St}|>S$ has probability at most $g\le\varepsilon$.

Uses are $\delta$-*simulatable* if there is an algorithm $\mathsf{Sim}$, reading only $\sigma$ and the ledger, with this property: after any valid prefix and for any live token $j$, a use of $j$ and a message of $\mathsf{Sim}$ are $\delta$-close. The test holds all keys but $k_j$. It continues the schedule with issues, uses and calls to $\mathsf{Sim}$, runs one reader, and reads $|\mathsf{St}|$.

A free dummy that is $\delta$-close to a use is one such simulator. $\mathsf{Sim}$ outputs a string and has no later influence, which excludes a simulator that programs an oracle after its call. If $\mathsf{Sim}$ needs a setup with a trapdoor, the rates are those under that setup.

Part (a) below is the bound just described. Part (b) lets each owner keep a cache, such as a witness that the token was issued. The store then need not recognize the token, but it must still tell whether the token was used.

**Theorem 4 (simulatable uses).** Let uses be $\delta$-simulatable.

- (a) If some token is live after every use, and $1-\varepsilon-M\delta\ge\eta+M\delta$, then $`S+1\ge N\,d(1-\varepsilon-M\delta\Vert\eta+M\delta)`$.
- (b) Let the reader also hold a cache: a function, which the test may compute, of the reader's key and of the public ledger up to some slot. Let the same rates hold for a cache from any time after the token's issue. Let each slot $t$ have its own token $j_t$, issued earlier, and let one more token $j_0$ be issued before all slots. If $p=\max(\varepsilon,\eta+g)+M\delta\le 1/2$, then $S+1\ge M(1-h(p))$.

*Proof.* (a) Let $X$ be the run in which $\mathsf{Sim}$ fills every use slot. We show that each of the $N$ tokens is likely to be accepted in $X$. Fix a token $i$. At least two tokens are live before each use, whichever were used earlier, so there is a valid run that never uses $i$. Replace its uses by $\mathsf{Sim}$, from last to first. At each replacement the prefix is valid, and the test plays the rest with issues and $\mathsf{Sim}$.

So in $X$ the key $k_i$ is accepted within $S$ except with probability $\varepsilon+M\delta$, and a key $`k^{*}`$ is accepted with probability at most $\eta+M\delta$. The run $X$ does not depend on $i$. Apply Lemma 2(a) with $m=0$.

(b) We write $M$ uniform bits $c_1,\ldots,c_M$ into the store and read them back. In the run $Z$, slot $t$ holds a use of $j_t$ if $c_t=1$, and a message of $\mathsf{Sim}$ if $c_t=0$.

Fix $t$ and the bits. Let $G$ be the event that $|\mathsf{St}|\le S$ and that the reader of $j_t$, with its cache from before slot $t$, accepts exactly if $c_t=0$. Start from the valid run in which each slot $t'$ uses $`j_{t'}`$, except that slot $t$ uses $j_0$ if $c_t=0$. There $G$ fails with probability at most $\max(\varepsilon,\eta+g)$. Now replace the slots whose bit is 0 by $\mathsf{Sim}$, from last to first. Each prefix is valid, and the replaced key is not $`k_{j_t}`$ and is used nowhere else, so the test can play the rest and evaluate $G$. Thus $G$ fails in $Z$ with probability at most $p$.

Let $F_t$ hold $\sigma$, all keys, $c_1,\ldots,c_t$ and the run up to just before slot $t+1$, and let $Y$ be as in the proof of Lemma 2. Then

```math
S+1\ge\sum_tI(Y;F_t\mid F_{t-1})\ge\sum_tI(Y;c_t\mid F_{t-1}).
```

The bit $c_t$ is uniform given $`F_{t-1}`$, and can be guessed from $`(Y,F_{t-1})`$ with error at most $p$. Fano's inequality ends the proof. ∎

Theorems 1 to 3 and 4(a) count inclusion data, which serves to reject keys that were never paid. Theorem 4(b) counts exclusion data, which serves to reject a spent note whose owner still holds a witness. For statistical privacy, or schemes that use only a random oracle, Theorems 5 and 6(b) of the bounds on [private witness upkeep](../wallets/private-witness-upkeep.md) ask for more: as much as a filter of the spends.

## C. Hashing for a batch of notes

We turn from what the ledger stores to what a spend must check. An *entry* is what a spend publishes, leaving out proofs, signatures, value commitments and ciphertexts. Take $T$ past epochs, called *slots*, that lie far enough apart for a note to heal between them, and let each hold $n$ entries. The note's version $v_e$ is the entry that a spend in slot $e$ would have published. A later spend must establish that none of the $T$ versions is among the $nT$ entries.

This is a problem of communication, since the wallet knows the versions and the ledger knows the entries. Lemma 5 bounds what they must say to each other. Theorem 5 then turns a helper's hash queries into such a conversation.

### C.1 The planted-version inequality, averaged

Here is a natural protocol. The wallet sends the first $s$ bits of each version, $a=sT$ bits in all. The ledger returns that slot's entries with the same prefix, about $nT/2^s$ entries in all. To halve the answer, the wallet must send $T$ more bits. The lemma says that every protocol with small errors faces a trade of this shape: for an answer of $b$ bits, the wallet must send roughly $T\log_2(nT/b)$.

This is a case of Theorem 1 of the [bounds on healing](healing-exposed-nullifiers.md). We restate it for several games at once, one for each note of a batch, because Theorem 5 controls only their average.

A *game* has a public context $\Gamma$ and a secret $K$. The versions $v_1,\ldots,v_T$ are functions of $(\Gamma,K)$. They are independent given $\Gamma$, which is how healing enters, and $v_e$ has distribution $\nu_e$. The ledger has entries $`M_{e,i}`$ for $e\le T$ and $i\le n$, and randomness $R$. A deterministic protocol runs between the *key side*, which holds $(\Gamma,K)$, and the *data side*, which holds $(\Gamma,M,R)$. Its transcript $\Pi$ contains a verdict.

In *world 0* the note is unspent, and the verdict should be to accept. Given $\Gamma$, the variables $K$, $R$ and all $`M_{e,i}`$ are independent, and $`M_{e,i}`$ has distribution $\nu_e$. *World* $(e,i)$ *plants* a version by setting $`M_{e,i}=v_e`$, and there the verdict should be to reject. The density of this world with respect to world 0 is $`\Lambda=\mathbf{1}[M_{e,i}=v_e]/\nu_e(v_e)`$.

We measure what each side says by the entropy of the transcript given the other side's input. So $a$ below counts the key side's bits, and $b$ the data side's.

**Lemma 5 (planted versions).** Take games $j=1,\ldots,u$ with the same $T$ and $n$. In world 0, let the means over $j$ of $H(\Pi\mid\Gamma,M,R)$, of $H(\Pi\mid\Gamma,K)$ and of the rejection probability be at most $a$, $b>0$ and $\varepsilon$. Let the mean over $(j,e,i)$ of the acceptance probability in world $(e,i)$ of game $j$ be at most $\eta$. If $`0<\tau<1`$ and $\rho=1-\varepsilon-\eta/\tau>0$, then

```math
a\ge T\Big(\rho\log_2\frac{c\rho nT}{b}-1\Big).
```

The reason is that a short answer says little about a typical entry, and so rules out only a small set of values for it. To accept safely, the transcript must show that the version lies in that small set. Only the key side can show this, and it has to do so for each of the $T$ versions.

*Proof.* Assume that $c\rho nT/b>1$, since otherwise the right side is negative. Fix $(j,e,i)$, write $\nu=\nu_e$, and work in world 0.

The event $\Pi=\pi$ is a *rectangle*: the intersection of an event on $(\Gamma,K)$ and one on $(\Gamma,M,R)$. So $K$ and $(M,R)$ stay independent given $(\Gamma,\pi)$. Let $f$ and $g$ be the densities of $v_e$ and $`M_{e,i}`$ given $(\Gamma,\pi)$, with respect to $\nu$. Planting multiplies the transcript's probability by

```math
\mathrm{E}[\Lambda\mid\Gamma,\pi]=\sum_yf(y)g(y)\nu(y)=:\langle f,g\rangle.
```

Put $F=f\nu$. The transcript reveals $\alpha=\mathrm{KL}(F\Vert\nu)$ bits about the version and $\beta=\mathrm{KL}(g\nu\Vert\nu)$ about the entry. By Lemma 1(b) and (c),

```math
\sum_e\mathrm{E}\alpha\le I(K;\Pi\mid\Gamma)\le H(\Pi\mid\Gamma,M,R),\qquad\sum_{e,i}\mathrm{E}\beta\le I(M;\Pi\mid\Gamma)\le H(\Pi\mid\Gamma,K).
```

Write a bar for the mean over $(j,e,i)$ and $(\Gamma,\pi)$. Then $\bar{\alpha}\le a/T$ and $\bar{\beta}\le b/(nT)$.

Let $`Z=\{g<\tau\}`$ be the set of values that the transcript makes unlikely for the entry. Lemma 1(d) gives $\nu(Z)\le\beta/c$. Also $\langle f,g\rangle\ge\tau(1-F(Z))$, so $F(Z)\ge w$, where $w=\max(0,1-\langle f,g\rangle/\tau)$ if $\pi$ accepts and $w=0$ otherwise. The two error bounds give $\bar{w}\ge 1-\varepsilon-\eta/\tau=\rho$.

Now data processing and Lemma 1(a) give

```math
\alpha\ge F(Z)\log_2\frac{1}{\nu(Z)}-1\ge w\log_2\frac{c}{\beta}-1\ge w\log_2\frac{cw}{\beta}-1.
```

Here $w>0$ forces $\beta>0$, and a product with the factor $w=0$ is read as 0. The log-sum inequality gives $\bar{\alpha}\ge\bar{w}\log_2(c\bar{w}nT/b)-1$. Finally, $x\mapsto x\log_2(xA)$ increases where $xA\ge 1$, so we may replace $\bar{w}$ by $\rho$. ∎

### C.2 The oracle game

A wallet that derives its versions from a seed seems to escape Lemma 5, since it can hand the helper 32 bytes and say nothing more. But the helper must then hash, and we can read each hash as an exchange: the query is a message from the data side, and the answer is a message from the key side. For one note, that gives Theorem 5(b) of the bounds on healing.

A batch raises a new difficulty. Say that a helper serves a million notes with twenty queries each. If we put all twenty million queries to every note, each conversation is too long for the lemma to say anything. We need to tell whose secret a query touches without asking everyone.

Independence lets us do so. If a query were fairly likely to belong to each of two notes, it would be noticeably likely to belong to both, and two notes' private queries almost never coincide. So a query nearly always has at most one plausible owner, given what the helper has seen. We route it to three candidates, the extra two being there to cover a planted note.

All parties share a random oracle $O$ with $\omega$-bit answers. An algorithm $\mathsf{Samp}^O(e)$ draws the entry of somebody else's spend in slot $e$.

- A *wallet run* makes one note. Its *view* $W$ consists of its randomness, its set of queries $Q_W$ and their answers. It outputs a state $\sigma(W)$ of $\kappa$ bits, and $\mu=(C,v_1,\ldots,v_T)$. Here $C$ is the note's public data, its commitment included, and the versions $v_e$ do not depend on the ledger.
- An *ideal run*, with view $W^{\circ}$, makes $C$ by a wallet run but draws each $v_e\gets\mathsf{Samp}^O(e)$ with fresh randomness. It too outputs $\mu=(C,v_1,\ldots,v_T)$. Either run makes at most $q_1$ queries.
- *Healing* means that the outputs $\mu$ of the two runs are $\delta(q)$-close for tests with $q$ queries and unlimited computation.
- The batch consists of $u$ wallet runs with fresh randomness. A *builder* draws randomness $R$ and the entries $`M_{e,i}\gets\mathsf{Samp}^O(e)`$, for $i\le n$. In world $(j,e,i)$ it overwrites $`M_{e,i}`$ with $`v_{j,e}`$, version $e$ of note $j$, and in world 0 it overwrites nothing. It then computes any data $\mathcal{D}$ from $(C_1,\ldots,C_u,M,R)$. It makes at most $q_B$ queries in all.
- The *helper* gets every $C_j$, every state $\sigma_j$, fresh randomness, and free access to $\mathcal{D}$. It makes at most $Q=ux$ distinct queries, whatever the oracle, and outputs $u$ verdicts. On average over $j$, verdict $j$ rejects in world 0 with probability at most $\varepsilon$. On average over $(j,e,i)$, it accepts in world $(j,e,i)$ with probability at most $\eta$.

The helper stands for every wallet, server and consensus check that acts once the states are in use. Proofs enter only as ideal verdicts, and a query is a hash evaluated outside any circuit, which need not be proved. The builder also samples other people's commitments and the entries of the epochs between slots. Passing from a valid chain to this game adds to both errors the advantage in linking the other owners' spends (Lemma 2(a) of the bounds on healing).

The theorem bounds $x$, the number of queries per note. In it $f$ is the length of a query's fingerprint, $t_0$ and $t$ are thresholds for calling a query likely, and $\xi$ is what the proof adds to the errors.

**Theorem 5 (batches).** Fix $t,t_0>0$, $`0<\tau<1`$ and integers $r,f\ge 1$. Put $q_0=2r\lceil 2q_1/t_0\rceil$, $q_2=4r\lceil q_1/t\rceil$, $\delta=\delta(q_0+q_2)$,

```math
\xi=u\big(2u(q_1+q_2)t_0+(2q_B+Q)t+2^{1-r}+2\delta\big)+2^{-r}+(u+1)\sqrt{Qq_1t}+3Qq_12^{-f},
```

and $\rho=1-\varepsilon-\xi-(\eta+\xi)/\tau$. If $\rho>0$, then

```math
\kappa+x(\omega+3)\ge T\Big(\rho\log_2\frac{c\rho nT}{3x(f+1)+2}-1\Big).
```

Call the oracle's points *key-separated* if there is a fixed set of $`q'_0`$ points such that, given any answers on it, every other point lies in $Q_W$ with probability below $t_0$, and likewise for $`Q_{W^{\circ}}`$. In that case $q_0$ may be replaced by $`q'_0`$.

So with small errors and large $n$, the helper needs roughly $\log_2n$ bits for each version of each note. The batch size $u$ enters only through $\xi$, so a larger batch needs slightly longer fingerprints, and stronger healing against more queries. The bound on reads per note, by contrast, falls as $u$ grows (Corollary 1(b) of the bounds on healing).

*Proof.* Steps 1 and 2 make the versions truly independent, as Lemma 5 requires. They leave each note with a *patch*, a short private list of oracle answers that reconciles its state with its versions. Step 3 finds the right patch for each query, and Step 4 counts the bits exchanged.

For a partial function $P$ and an oracle $U$, let $P\triangleright U$ be the oracle that answers from $P$ where it is defined and from $U$ elsewhere. We read a view as a partial function on its queries.

*Step 1: learn the likely queries.* Following Barak and Mahmoody, we query every point that a run is likely to have queried, so that the rest are hard to hit by accident.

The first learner has no input, so all notes share its table $L_0$. While some point outside $L_0$ lies in $Q_W$, or in $`Q_{W^{\circ}}`$, with probability at least $t_0$ given $L_0$, it queries the first such point. It gives up after $q_0$ queries, an event that we call $`\mathsf{Cap}_0`$. Make one wallet run and one ideal run on $O$. Given any intermediate table, each later query is a new point that lies in $`Q_W\cup Q_{W^{\circ}}`$ with probability at least $t_0$, so their expected number is at most $2q_1/t_0$. Markov's inequality, applied $r$ times, gives $`\Pr[\mathsf{Cap}_0]\le 2^{-r}`$. For key-separated points, take the fixed set as $L_0$.

The second learner has input $\mu$, and starts from $L=L_0$. A point outside $L$ is *heavy* for the wallet run if in that run, given $(\mu,L)$, it lies in $Q_W$ with probability at least $t$. Heavy points for the ideal run are defined in the same way, and no point is heavy for a run in which $(\mu,L)$ is impossible. While there is a heavy point, the learner queries the first, up to $q_2$ times. Let $\mathsf{Fail}$ be the event that it makes $q_2$ queries, or that the final $(\mu,L)$ is impossible in the wallet run.

Let $N_1$ and $N_2$ count its queries that are heavy for the wallet run and for the ideal run. As before, $N_1\ge q_2/2$ has probability at most $2^{-r}$ in the wallet run, and so does $N_2\ge q_2/2$ in the ideal run. Checking whether $N_1\ge q_2/2$ or $(\mu,L)$ is impossible in the wallet run is a test with $q_0+q_2$ queries. So by healing, $\mathsf{Fail}$ has probability at most $2^{1-r}+\delta$ in the ideal run.

Two facts hold for either run, with view $V$.

- (F1) Given $(\mu,L,V)$, the oracle is $V\triangleright U$, where $U$ agrees with $L$, is uniform elsewhere, and is independent of $V$ given $(\mu,L)$. This is because the event that the view and the tables take given values depends only on the randomness, and on $O$ at $Q_V$ and the tables. The same holds with $L_0$ in place of $(\mu,L)$, for an oracle $U_0$.
- (F2) Let an algorithm with fresh randomness and no input but $L_0$ make $q$ queries to $O$ outside $L_0$. The probability that it queries $Q_V\setminus L_0$, without $`\mathsf{Cap}_0`$, is at most $qt_0$. Indeed its runs on $O=V\triangleright U_0$ and on $U_0$ agree until such a query, and the second is independent of $V$ given $L_0$.

*Step 2: replace the notes.* We make a *replaced* note backward, versions first. An ideal run gives $\mu$, the learner gives $L$, and then we draw $W'$ afresh from the distribution of $W$ given $(\mu,L)$ in the wallet run. The note's state is $\sigma(W')$, and its patch $P$ is $W'$ restricted to $`Q_{W'}\setminus L`$. On $\mathsf{Fail}$, the patch is empty and the state is a constant.

In hybrid $H_k$, notes $1,\ldots,k$ are replaced and the others are wallet runs. The builder uses $O$ and plants from $\mu_j$, while the helper uses $P_1\triangleright\ldots\triangleright P_k\triangleright O$. So $H_0$ is the real game. Fix a world and an index $j$, and let $B$ be the event that verdict $j$ is wrong and $`\mathsf{Cap}_0`$ does not occur.

We pass from $`H_{k-1}`$ to $H_k$ in four games. Call the algorithm that makes all notes but $k$ the *background*. It satisfies (F2) with $q=u(q_1+q_2)$. Given $(\mu,L)$ for note $k$, draw $U$, $W'$, $W^{\circ}$ and all randomness independently, with $W^{\circ}$ from its conditional distribution in the ideal run. The helper always gets $\sigma(W')$, and puts the background's patches in front of the oracle named below.

- In $G_0$, $(\mu,L)$ comes from the wallet run, and background, builder and helper use $W'\triangleright U$. By (F1), this is $`H_{k-1}`$.
- In $G_1$, background and builder use $U$. The games agree unless one of them queries $`Q_{W'}\setminus L`$. For the background this is the same event in both games, and costs $qt_0$ by (F2) in $G_0$. The builder's queries in $G_1$ are independent of $W'$ given $(\mu,L)$, so without $\mathsf{Fail}$ they cost $q_Bt$. Hence $\Pr_1[B,\neg\mathsf{Fail}]\le\Pr_0[B]+qt_0+q_Bt$.
- In $G_2$, $(\mu,L)$ comes from the ideal run. The rest is a randomized function of $(\mu,L)$ that needs no query, so the change costs $\delta$.
- In $G_3$, $O=W^{\circ}\triangleright U$ replaces $U$ everywhere. The games agree unless someone queries $`Q_{W^{\circ}}\setminus L`$. For the background this costs $qt_0$, by (F1) and (F2) in $G_3$. For builder and helper it costs $(q_B+Q)t$ in $G_2$, whose run is independent of $W^{\circ}$ given $(\mu,L)$.

Without $\mathsf{Fail}$, $W'$ and $O$ agree on $L$, so $W'\triangleright O=P_k\triangleright O$ and $G_3$ is $H_k$. Counting $\mathsf{Fail}$, each of the $u$ replacements raises $\Pr[B]$ by at most the bracket in $\xi$. So both mean errors of $H_u$ exceed the real ones by at most the first two terms of $\xi$.

In $H_u$, let $K_j$ consist of $`W'_j`$ and the versions of note $j$. In world 0, given $(O,C_1,\ldots,C_u)$, the $K_j$, the entries and all other randomness are independent. The versions are independent too, and those of slot $e$ share with its entries the distribution $\nu_e$ of $\mathsf{Samp}^O(e)$. World $(j,e,i)$ has density $`\Lambda_{jei}=\mathbf{1}[M_{e,i}=v_{j,e}]/\nu_e(M_{e,i})`$ with respect to world 0. From here on $P_j$ also denotes the patch's domain, and a third fact says that patches rarely overlap.

- (F3) Let $j\ne j'$. Under any distribution whose density with respect to world 0 does not depend on $`W'_j`$, we have $`\mathrm{E}|P_j\cap P_{j'}|\le q_1t`$. Indeed, given everything else, $`W'_j`$ keeps the distribution from which we drew it, so each of the at most $q_1$ points of $`P_{j'}`$ lies in $P_j$ with probability below $t$.

*Step 3: route the queries.* A *router* runs the helper. It knows $O$, every $C_j$ and $\sigma_j$, $M$, $R$ and the helper's randomness, but it must ask the notes about their patches. It answers a repeated query as before, so only the $Q$ distinct queries count as steps. For fingerprints it uses independent uniform functions $`g_{j,l}`$ from points to $f$ bits. Its view $B_s$ at step $s$ holds what it knew at the start, the functions used so far and the replies so far, and this fixes the next query $y$. With probabilities taken in world 0, for the routed run up to step $s$, put

```math
w_j=\Pr[y\in P_j\mid B_s],\qquad w'_j=\frac{1}{nT}\sum_{e,i}\mathrm{E}[\Lambda_{jei}\mathbf{1}[y\in P_j]\mid B_s].
```

The first weighs note $j$ as the query's owner if it is not planted, and the second if it is. Let $\mathcal{S}$ hold two indices with largest $w_j$, and one index $`j^{*}`$ with largest $`w'_j`$. The router asks the notes of $\mathcal{S}$ in increasing order, and its $l$-th question to note $j$ is $`g_{j,l}(y)`$. The note replies 0 if no point of $P_j$ has this fingerprint. Otherwise it replies 1, with the value of $P_j$ at the first such point. The router stops at the first 1 and gives that value to the helper, or gives $O(y)$ if all replies are 0. This program is the same in every world.

The routed run equals $H_u$ until a collision or a miss. In a *collision*, a patch that is asked has a point other than $y$ with the fingerprint of $y$. Each question uses a fresh function, so this has probability at most $3Qq_12^{-f}$ in every world. In a *miss*, $y\in P_j$ for some $j\notin\mathcal{S}$.

We bound misses by overlaps. Take numbers $p_j\ge 0$ for $j\in J$, of which $`p_{j_1}`$ is the largest and the others sum to $p'$. They satisfy the *routing inequality*

```math
\sum_{j\ne j'}p_jp_{j'}=(p')^2+2p_{j_1}p'-\sum_{j\ne j_1}p_j^2\ge(p')^2.
```

Consider first the set $J$ of unplanted notes, which is all of them in world 0, and all but $k$ in world $(k,e,i)$. The event that $B_s$ takes a given value is an intersection of events that each involve one $K_j$, so in world 0 the $K_j$ are independent given $B_s$. The density of world $(k,e,i)$ depends only on $(K_k,B_s)$, so there too the $K_j$ with $j\in J$ are independent given $B_s$, with the same distributions. At most one note is planted, so $\mathcal{S}$ contains an index with largest $w_j$ on $J$. A miss in $J$ at step $s$ therefore has conditional probability at most $\sqrt{\Sigma_s}$, where $`\Sigma_s=\sum_{j\ne j'\in J}\Pr[y\in P_j\cap P_{j'}\mid B_s]`$ in that world. The queries are distinct, so (F3) gives $\sum_s\mathrm{E}\Sigma_s\le u^2q_1t$, and Cauchy–Schwarz gives $\sum_s\mathrm{E}\sqrt{\Sigma_s}\le u\sqrt{Qq_1t}$.

Now consider the planted note, and write $`\mathrm{E}_0`$ for expectation in world 0. On average over $(k,e,i)$, a miss on $P_k$ in world $(k,e,i)$ has probability at most

```math
\frac{1}{u}\sum_s\mathrm{E}_0\sum_{k\ne j^{*}}w'_k\le\frac{1}{u}\sqrt{Q\sum_s\mathrm{E}_0\sum_{j\ne j'}w'_jw'_{j'}}.
```

Since $B_s$ holds $M$, independence bounds $`\sum_s\mathrm{E}_0w'_jw'_{j'}`$ by the mean over $(e,i,e',i')$ of $`\mathrm{E}_0[\Lambda_{jei}\Lambda_{j'e'i'}|P_j\cap P_{j'}|]`$. The product of the two densities has mean 1: by independence if the two entries are distinct, and because $\sum_v\nu_e(v)^3/\nu_e(v)^2=1$ if they are the same. It does not depend on $`W'_j`$, so (F3) applies, and this miss costs $\sqrt{Qq_1t}$. In all, the routed run has mean errors at most $\varepsilon+\xi$ and $\eta+\xi$.

*Step 4: count the bits.* Game $j$ has context $(O,C_1,\ldots,C_u,g)$ and secret $K_j$. The data side's randomness consists of $R$, the helper's randomness and the other $`K_{j'}`$. The key side sends $\sigma_j$ and its replies. The data side runs the router, sends each question for note $j$ after a flag 1, and ends with a flag 0 and verdict $j$.

Let $x_j$ count the questions to note $j$, and $`x'_j`$ those that it answers with 1. Then $\sum_jx_j\le 3Q$ and $`\sum_jx'_j\le Q`$. For a fixed input of one side, the other side's bits form a prefix-free code for $\Pi$, so the two entropies in Lemma 5 are at most $`\kappa+\mathrm{E}[x_j+\omega x'_j]`$ and $(f+1)\mathrm{E}x_j+2$. Average over $j$, and apply the lemma with $a=\kappa+x(\omega+3)$ and $b=3x(f+1)+2$. ∎

## D. Reads for a spend of several messages

When a spend is one message, a censor sees a version each time that it drops one, and a later spend must rule them all out. Can a wallet do better by hiding which of several messages spends the note?

Try two messages, the second sent only once the first is mined. In each attempt the wallet secretly makes the first one real with probability $p$, and otherwise the second. The other is a *decoy*. Give the censor $T=10^4$ attempts. If $p\ge 1/100$, it drops every first message, and on average sees at least 100 real ones. If $p$ is smaller, it mines every first message and drops every second. Each attempt then shows it a real message, until by bad luck it mines one, and on average that takes at least 100 attempts.

Either way the censor can expect to see about $\sqrt{T}$ real messages or more. The lower bound extends this argument to $r$ messages and to any wallet, and the ladder is the wallet that chooses $p$ well.

### D.1 The model

**Attempts.** Let $K$ be the secret of one note, with all the wallet's randomness. Commitments are ideal, so the note's own is a public constant, and proofs are ideal verdicts. There are $T$ *attempts*. Each has at most $r$ messages, and a message is handed out once the one before it is final. The censor follows a *schedule* $`(j_1,\ldots,j_T)\in\{1,\ldots,r\}^T`$: in attempt $t$ it mines the first $j_t-1$ messages, then sees and drops message $j_t$.

Attempt $t$ has a length $\ell_t\le r$, and for $j\le\ell_t$ its *prefix* $u_t^j$ lists the entries of its first $j$ messages. These are functions of $`(K,j_1,\ldots,j_{t-1})`$. So the wallet learns the fates of its own messages for free, and nothing else on the chain affects its entries. If $j_t>\ell_t$, the attempt is *complete* and the wallet stops. The *seen sequence* lists $u_t^{j_t}$ for every $t$ before the first complete attempt.

The model has no clock, and the wallet makes every attempt until it stops. So for a real wallet, $T$ is the least number of attempts that it makes in the note's lifetime, over the schedules that let none complete. If it waits between attempts, that may be far less than the note's age divided by $r$.

**The ledger.** Other wallets' attempts break off too, and their mined prefixes are the look-alikes among which ours would hide. The ledger $M$ has a *class* $(t,j)$ for each $t\le T$ and $j\le r$. Each of the class's $n$ positions holds another wallet's abandoned prefix of length $j$, with distribution $`\nu_{t,j}`$. One more coordinate of $M$ holds the data side's randomness. In world 0, $M$ has the product distribution $\mu$ and is independent of $K$.

Draw one uniform position $`i_{t,j}`$ in each class. To *plant* $y$ in class $(t,j)$ is to overwrite that position with $y$. A prefix of length 0 plants nothing.

**The reader.** Here the *reader* is the check that the note is unspent, as run by a wallet that assumes that none of its messages was mined. A dishonest owner can always run it so. It is a deterministic protocol between a key side holding $K$ and a data side holding $M$. A transcript $\pi$ contains the verdict, and occurs on a rectangle $`A_{\pi}\times B_{\pi}`$ with $`A_{\pi}`$ non-empty.

Each $M$ lies in at most $2^a$ sets $`B_{\pi}`$, and each $K$ in at most $2^b$ sets $`A_{\pi}`$. This holds if the key side sends at most $a$ bits, the verdict included, and the data side at most $b$. All reads count, whether or not the spend proves them. We ask three things of the scheme.

- *Completeness.* In world 0, the reader accepts with probability at least $1-\varepsilon$.
- *No double spend.* Take any schedule and any $t$. Plant the mined prefix $`u_{t'}^{j_{t'}-1}`$ in class $`(t',j_{t'}-1)`$ for each $`t'<t`$, and the whole attempt $u_t^{\ell_t}$ in class $(t,\ell_t)$. The probability that no attempt before $t$ is complete and the reader accepts is at most $\eta$.
- *Healing.* Take any schedule, and independent $`y_t\sim\nu_{t,j_t}`$. The seen sequence is within total variation $\delta$ of an initial segment of $y_1,\ldots,y_T$, of any random length.

**The certificate form.** When $\eta=0$ we can also let the wallet read for free, and charge only for the memory cells that its proof opens. In this form there is a family of at most $2^{a+b}$ rectangles $`A_{\pi}\times B_{\pi}`$, with each $M$ in at most $2^a$ sets $`B_{\pi}`$. Here $a$ counts the bits of those cells' addresses, and $b$ of their contents. A pair $(K,M)$ is accepted if it lies in one of the rectangles, and $\pi(K,M)$ is the first such.

A wallet that uses its seeds only as keys of a pseudorandom function reaches this model by Lemma 2(c) of the [bounds on healing](healing-exposed-nullifiers.md), which adds the distinguishing advantage, once per seed, to the real scheme's $\varepsilon$ and $\eta$. So $\delta$, and statements at $\eta=0$, are about the scheme with truly random functions. That scheme has to heal statistically, as it does if the strings shown are outputs at distinct points.

### D.2 The lower bound

A general scheme need not have anything that it calls the real message, so we let the reader point one out. Fix a transcript that accepts. To be safe it must rule out a finished attempt, but it does not rule out an empty one. Somewhere in between lies a first prefix whose presence on the ledger would have made the transcript less likely, by more than a set factor. We treat that prefix's last message as real.

Precisely, for $`\mu(B_{\pi})>0`$ put $`\beta=\beta(\pi)=-\log_2\mu(B_{\pi})`$, the number of bits that the transcript reveals about the ledger. For a list of plantings, let $\Lambda$ be the probability that $M\sim\mu$ lies in $`B_{\pi}`$ after planting, divided by $`\mu(B_{\pi})`$. Fix $`0<\tau<1`$. Given a list with $\Lambda>0$, a value $y$ is *dirty* in an unplanted class if planting it too multiplies $\Lambda$ by less than $\tau$, and *clean* otherwise. A short transcript can make only a few values dirty.

**Lemma 6 (dirty values are rare).**

- (a) In world 0, $\Pr[\beta>b+s]\le 2^{-s}$. In the certificate form, $\Pr[\text{accept},\beta>a+b+s]\le 2^{-s}$.
- (b) Take a protocol, and plantings that depend on $K$ and the positions. The probability of $(K,\text{positions},\pi)$ after planting is $\Lambda$ times its probability in world 0.
- (c) If $\beta+\log_2\frac{1}{\Lambda}\le\beta_0$, then $`y\sim\nu_{t,j}`$ is dirty at a uniform position of an unplanted class $(t,j)$ with probability at most $\beta_0/(cn)$.

*Proof.* (a) For fixed $K$ there are at most $2^b$ sets $`B_{\pi}`$, and those of measure below $2^{-b-s}$ have total measure at most $2^{-s}$. In the certificate form, put $a+b$ for $b$.

(b) For $`K\in A_{\pi}`$, the transcript is $\pi$ exactly when the planted ledger lies in $`B_{\pi}`$.

(c) Let $S$ be the set of values of the unplanted coordinates for which the planted ledger lies in $`B_{\pi}`$. Its measure is $`\Lambda\mu(B_{\pi})\ge 2^{-\beta_0}`$, so the distribution conditioned on $S$ has divergence at most $\beta_0$. By Bayes' rule, planting $y$ at position $i$ multiplies $\Lambda$ by $g_i(y)$, the density of that distribution's marginal. Lemma 1(d) and (e) give $`c\sum_i\nu_{t,j}\{g_i<\tau\}\le\beta_0`$. ∎

Which message should the censor drop? It gains if that message is real, and it loses everything if an earlier one was. So it wants a *pivot*: a message at least $D$ times as likely to be real as all earlier ones together, and not too unlikely itself. Without a pivot, the running total of these probabilities could grow only by a factor of $1+D$ per message. This is where the $r$-th root comes from.

**Lemma 7 (pivot).** Let $p_1,\ldots,p_r,D,\theta\ge 0$ and $p_1+\ldots+p_r>\theta(1+D)^r$. Then some $j$ has $`p_j\ge D\max(p_1+\ldots+p_{j-1},\theta)`$.

*Proof.* Put $m_j=\max(p_1+\ldots+p_j,\theta)$, so that $m_0=\theta$. If there is no such $j$, then $`m_j\le m_{j-1}+p_j\le(1+D)m_{j-1}`$ for all $j$, and so $m_r\le\theta(1+D)^r$. ∎

By dropping pivots, the censor collects $k$ prefixes that are all dirty for one transcript. Independent prefixes would rarely do that, unless the ledger has so many transcripts that one fits by accident. In the theorem, $z$ bounds the probability that an independent prefix is dirty, and $E$ that of such an accident. Healing forces $E$ to be large, and with it $a$.

In part (a) the censor succeeds with constant probability, if the errors are small. Part (b) lets it succeed rarely, which can allow a larger $k$, and after the proof we extend it to a small $\eta$. Part (d) solves (a) for the number of bits sent.

**Theorem 6 (several messages).** Let $k\ge 1$ be an integer, and let $s>0$. Put

```math
p_0=1-\varepsilon-2^{-s},\qquad z=\frac{b+s+T\log_2(1/\tau)}{cn},\qquad E=2^a\Big(\frac{\mathrm{e}Tz}{k}\Big)^k.
```

- (a) If $`(4k+1)^r<T`$, then $E+\delta\ge p_0-\frac{1}{2}-T\tau^{-T}\eta$.
- (b) Let $\eta=0$ and $p_0>0$. Let $D,\theta>0$ and $\Gamma>1+1/D$ satisfy $`\theta(1+D)^r<1`$ and $(1+(D\Gamma-D-1)\theta/2)^T>\Gamma^k$. Then $E+\delta\ge p_0\Gamma^{-k}/2$.
- (c) Both hold in the certificate form, with $a+b$ in place of $b$ in $z$.
- (d) In (a), take $\tau=2^{-s_1/T}$ with $`0<s_1\le T/10`$. If $\varepsilon+\delta+2^{-s}+T2^{s_1}\eta\le\frac{1}{4}$, then

```math
a\ge k\log_2\frac{ks_1^2n}{9T^3(b+s+s_1)}-2.
```

So with errors as small as (d) asks, $a=\Omega(T^{1/r}\log_2n)$ once $n$ exceeds a suitable power of $T^3b$. If addresses have $O(\log_2n)$ bits, that is $\Omega(T^{1/r})$ reads. This holds for any data structure and for adaptive readers, even though the censor fixes its schedule in advance.

*Proof.* Draw $K$, $M$, $\pi$ and the positions in world 0. We build the schedule one attempt at a time, from probabilities alone, so that it is a constant. Alongside it we define events $A_t$, which say that the censor is still playing at attempt $t$. The event $A_1$ is that $\pi$ accepts and $\beta\le b+s$, so $\Pr[A_1]\ge p_0$ by Lemma 6(a).

Given $`j_1,\ldots,j_{t-1}`$ and $A_t$, plant the mined prefixes of the attempts before $t$. Let $J_t$ be the least $j\le\ell_t$ for which $u_t^j$ is dirty in class $(t,j)$, or $\infty$ if there is none. Attempt $t$ is an *exposure* if $J_t=j_t$, and a *win* if it is the $k$-th exposure. Let $`A_{t+1}`$ be the event that $A_t$ holds, $J_t\ge j_t$, $\ell_t\ge j_t$, and attempts $1,\ldots,t$ have fewer than $k$ exposures. So a run leaves $A_t$ by a win, by $`J_t<j_t`$, or by $J_t\ge j_t>\ell_t$, which forces $J_t=\infty$.

On $`A_{t+1}`$, the mined prefix of attempt $t$ is shorter than $J_t$, and so is clean. Hence $\Lambda\ge\tau^{t-1}$ on $A_t$. If $A_t$ holds with $J_t=\infty$, the whole attempt is clean, and $\Lambda\ge\tau^T$ after planting it. Acceptance would then be a double spend, so by Lemma 6(b) this event has probability at most $\eta_1=\tau^{-T}\eta$.

*The censor wins, in (a).* Put $p_t(j)=\Pr[A_t,J_t=j]$ and $D=4k$, and pick $\theta$ with $`\frac{1}{4T}<\theta<\frac{1}{4}(1+D)^{-r}`$. While $\Pr[A_t]\ge\frac{1}{4}+\eta_1$ we have $\sum_jp_t(j)\ge\frac{1}{4}$, and we take $j_t$ to be the pivot of Lemma 7. Let $`t^{*}`$ be the first $t$ at which this condition fails, and put $j_t=1$ from then on.

The sum $X$ of $p_t(j_t)$ over $`t<t^{*}`$ is an expected number of exposures, so $X\le k$. If the condition held for all $t\le T$, we would have $X\ge TD\theta>k$. So $`t^{*}\le T`$. Before $`t^{*}`$, runs leave by $`J_t<j_t`$ with total probability at most $X/D\le\frac{1}{4}$. Hence a win has probability at least $p_0-(\frac{1}{4}+\eta_1)-\frac{1}{4}-(T-1)\eta_1$.

*The censor wins, in (b).* Now we favor the runs that already have many exposures. Let $X_t$ count the exposures before $t$, and put

```math
p_t(j)=\mathrm{E}\big[\Gamma^{X_t}\mathbf{1}[A_t,J_t=j]\big],\qquad\alpha_t=\mathrm{E}\big[\Gamma^{X_t}\mathbf{1}[A_t]\big],\qquad\omega_t=\Gamma^k\Pr[\text{win before }t].
```

Since $\eta_1=0$, we have $\alpha_t=\sum_jp_t(j)$ for $t\le T$. The potential $\Phi_t=\alpha_t+\omega_t$ starts at $\Phi_1=\Pr[A_1]$ and never exceeds $\Gamma^k\Phi_1$. If $\alpha_t>0$, take $j_t$ from Lemma 7 with $\theta\alpha_t$ in place of $\theta$, and otherwise put $j_t=1$. Then

```math
\Phi_{t+1}-\Phi_t=(\Gamma-1)p_t(j_t)-\sum_{j<j_t}p_t(j)\ge\Big(\Gamma-1-\frac{1}{D}\Big)p_t(j_t)\ge(D\Gamma-D-1)\theta\alpha_t\ge 0.
```

If $\alpha_t\ge\Phi_t/2$ for all $t\le T$, then $`\Phi_{T+1}>\Gamma^k\Phi_1`$, which is impossible. So some $t$ has $\omega_t>\Phi_t/2\ge p_0/2$, and a win has probability at least $p_0\Gamma^{-k}/2$.

*A win shows in the seen sequence.* Given a sequence $w_1,\ldots,w_m$, our test draws $M\sim\mu$ and the positions. It accepts if, for some $m'\le m$ and some $\pi$ with $`M\in B_{\pi}`$ and $\beta(\pi)\le b+s$, both of these hold.

- The first $j_t-1$ messages of $w_t$, planted in turn for $`t<m'`$, are clean.
- For at least $k$ values $t\le m'$, the prefix $w_t$ is dirty in class $(t,j_t)$, given the plantings before $t$.

The seen sequence is a function of $K$, and $K$ with the test's $M$ is a draw from world 0. So the test accepts the seen sequence at least as often as the censor wins.

Now run it on independent $y_1,\ldots,y_T$. If it accepts an initial segment, it accepts the whole sequence. Fix $M$, one of its at most $2^a$ transcripts, and a set of $k$ attempts. Condition on the prefixes and positions of the attempts before $t$. If their plantings were clean, then $\Lambda\ge\tau^T$, while $y_t$ and $`i_{t,j_t}`$ are fresh. So by Lemma 6(c), $y_t$ is dirty with probability at most $z$. The test therefore accepts with probability at most $2^a\binom{T}{k}z^k\le E$, and healing gives (a) and (b).

(c) Use $\pi(K,M)$ as the transcript, and $a+b+s$ in place of $b+s$. We used Lemma 6(b) only to bound the probability of $A_t$ with $J_t=\infty$. If that were positive, some $`K\in A_{\pi}`$ and positions would have $\Lambda>0$ after planting the whole attempt. The planted ledger would then be accepted with positive probability, although $\eta=0$.

(d) With $x=s_1\ln 2/T\le 0.07$, we have $\varphi(\tau)=1-\mathrm{e}^{-x}(1+x)\ge x^2/2-x^3/3\ge 0.476x^2$, and so $`\mathrm{e}/c<9(T/s_1)^2`$. Part (a) gives $E\ge\frac{1}{4}$. Take logarithms. ∎

**Part (b) with errors.** For a protocol, (b) needs only a small $\eta$. Let $p_0,D,\theta>0$ and $\Gamma>1+1/D$, and put $g=(D\Gamma-D-1)\theta/2$ and $\zeta=(2+1/g)\Gamma^k\tau^{-T}\eta$. If $`\theta(1+D)^r<1`$ and $(1+g)^T(1-\zeta/p_0)>\Gamma^k$, then $E+\delta\ge p_0\Gamma^{-k}/2$ as before.

To see this, let $\alpha'_t=\sum_jp_t(j)$, and take $j_t$ from Lemma 7 with $\theta\alpha'_t$ in place of $\theta$, or $j_t=1$ if $\alpha'_t=0$. The runs with $J_t=\infty$ have weight at most $\zeta_1=\Gamma^k\eta_1$, so $\alpha'_t\ge\alpha_t-\zeta_1$ and $`\Phi_{t+1}-\Phi_t\ge 2g\alpha'_t-\zeta_1`$. While $\alpha_t\ge\Phi_t/2$, this gives $`\Phi_{t+1}-\zeta\ge(1+g)(\Phi_t-\zeta)`$. If that condition held for all $t\le T$, we would have $`\Phi_{T+1}>\Gamma^k\Phi_1`$, which is impossible. So it fails at a first $t\le T$. There $\Phi_t\ge\Phi_1\ge p_0$, since the hypothesis forces $`\zeta<p_0`$, and $\omega_t>\Phi_t/2$. The rest of the proof is unchanged.

### D.3 The ladder

A pivot with ratio $D$ can earn the censor about $D$ real messages, so a wallet should keep the best ratio on offer small. The ladder gives every message after the first the same one: each is exactly $D$ times as likely to be real as all earlier ones together. A real message shows a *name*, taken from a short list that the reader looks up. Healing holds as long as no name is shown twice.

The difficulty is to know which names have been shown, since a dropped message leaves no trace. So we keep two lists. When the first message is due to be real, the wallet moves along the first list whether or not it sends anything, which is rare enough to afford. When a later message is real and is dropped, the chain holds just the messages before it. The wallet can see that, and moves along the second list. A censor that goes after this list sees on average at most $D$ names before it mines one.

Fix $r\ge 2$, $D>0$ and integers $k_1,k_2,L\ge 1$, and put $P_j=(1+D)^{j-r}$. Every attempt has $\ell_t=r$, every message shows one $L$-bit string, and the distributions $`\nu_{t,j}`$ are uniform.

- The secret $K$ holds independent uniform names $`a_1,\ldots,a_{k_1}`$ and $`b_1,\ldots,b_{k_2}`$, a uniform decoy for each $(t,j)$, and independent indices $I_t$ with $\Pr[I_t\le j]=P_j$.
- The note is *spent* at $t$ if message $I_t$ of that attempt is mined. While it is unspent, message $I_t$ shows a name and the others show decoys. Afterward, all show decoys.
- If $I_t=1$, the name is $`a_{\min(c_1,k_1)}`$, where $c_1$ counts the $t'\le t$ with $`I_{t'}=1`$.
- If $I_t\ge 2$, the name is $`b_{\min(c_2,k_2)}`$, where $c_2-1$ counts the burns before $t$. A *burn* is an attempt $t'$ with $`I_{t'}\ge 2`$ and exactly $`I_{t'}-1`$ mined messages.
- The reader sends all the names, learns whether each occurs in the ledger, and accepts if none does.

On a ledger, consensus divides time into *steps*. An attempt's $t$ is the step in which it starts, and $T$ counts steps. At most one attempt starts in a step, and only once the one before has ended. Numbering the attempts instead would need a counter in the wallet, because an attempt with $j_t=1$ leaves nothing on chain. A step in which no attempt starts shows nothing and is not a burn, but it still counts in $c_1$.

The parameters $(r,D,T,k_1,k_2,L)$ are fixed in the note's commitment, with one consensus set for each epoch of creation, and they enter every derivation from a seed. Otherwise one seed under two sets could show a name twice, mine a name that the smaller set's reader does not look up, or spend once per set.

**Proposition 7 (ladder).** With $N_0$ other strings in the ledger, the ladder has $\eta=0$, $\varepsilon\le(k_1+k_2)N_02^{-L}$, $a=(k_1+k_2)L$, $b=k_1+k_2$ and

```math
\delta\le\Pr[\mathrm{Bin}(T,P_1)>k_1]+(1+1/D)^{-k_2},
```

even against censors that choose $j_t$ from the strings that they have seen. For these, $\delta$ is the distance from the view in which every string is fresh and uniform. Its messages are functions of $K$, $t$ and the note's mined messages. For $T>\lambda\ge 1$, take $1+D=(T/\lambda)^{1/r}$, $m=\lambda^{1-1/r}T^{1/r}$, $k_1=\lceil 2\mathrm{e}m\rceil$ and $k_2=\lceil m\ln 2\rceil$. Then $\delta\le 2^{1-\lambda}$ and $k_1+k_2\le 6.2m+2$.

*Proof.* If all $r$ messages of attempt $t$ are mined, then a name was mined earlier or is mined as message $I_t$, so the reader rejects. The bound on $\varepsilon$ is a union bound. The verdict is a function of the answers, and costs no extra bit. Both counters depend only on $K$, $t$ and the numbers of mined messages.

For healing, consider a ladder with unlimited names. It shows $a_c$ only in the $c$-th attempt with $I_t=1$. If it shows $b_c$ at $t$, then either the note is spent or $t$ is a burn, so it never shows $b_c$ again. Hence the strings seen are distinct coordinates of $K$, and are uniform and independent of each other and of the $I_t$. So $I_t$ is independent of $j_t$ and of the past.

The two ladders agree unless $c_1>k_1$, or $k_2$ burns occur while the note is unspent. The first event gives the binomial tail. For the second, let $Z_t=(1+1/D)^{\text{burns}}\mathbf{1}[\text{unspent}]$ after attempt $t$. If $j_t=j\ge 2$, a burn has probability $`P_j-P_{j-1}=DP_{j-1}`$ and spending has probability $`P_{j-1}`$, so the expected factor is $`1+P_{j-1}-P_{j-1}=1`$. If $j_t=1$ nothing changes, and if nothing is dropped then $Z_t=0$. Stop $Z$ at the $k_2$-th burn, and apply Markov's inequality.

For the stated parameters, $TP_1=m=\lambda(1+D)\ge\lambda$. The binomial tail is at most $(\mathrm{e}m/k_1)^{k_1}\le 2^{-\lambda}$, and $\ln(1+1/D)\ge 1/(1+D)$ gives $(1+1/D)^{-k_2}\le 2^{-\lambda}$. Finally, $`2\mathrm{e}+\ln 2<6.2`$. ∎

So the exponent $1/r$ is exact in this game. Apart from constants, the two bounds differ by the factor $\lambda^{1-1/r}$, and by the ratio of $L$ to the logarithm in Theorem 6.

But the game asks for completeness only in world 0, and so it allows funds to be lost. Dropping message $r$ just once leaves a name mined with probability $`P_{r-1}=1/(1+D)`$, which is about one in twelve for the two-message ladder of Section E. The note is then *stranded*: the reader rejects it forever, even after the censor stops. To let such a note complete, once and only once, we would need a marker, and that is itself a real message that can be dropped. A censor can also prevent completion altogether by dropping one message in every $r$.

Nor does the ladder suit a stateless wallet. Two copies that start in the same step show equal strings, and copies with overlapping attempts are outside the game. Learning the fates of past messages takes a full scan, or $T$ unproved reads.

A real ledger would add fees and authorization for decoys, the payment's contents, authenticated tables, and proofs of all the lookups in every message. It would need rules for reorganizations and for notes older than $T$ steps. It would also need private lookups, since looking up fixed names in a global table identifies a mined spend.

## E. The bounds in figures

The script [bounds.py](../../code/sets/pruned-one-time-notes/bounds.py) evaluates the bounds at 100 and at 50,000 transactions per second, with two outputs and two entries per transaction. We take an epoch to be 4,096 blocks of 75 seconds, so that a year has 102.7 epochs and thirty years about 3,080. An epoch then has $n=6.14\cdot 10^7$ outputs at the lower rate and $n=3.07\cdot 10^{10}$ at the higher, and as many entries.

### E.1 Storage

We assume a thirty-year history of $N=3080n$ outputs, which is $2^{37.5}$ at the lower rate and $2^{46.4}$ at the higher. Of these, $U=30n$ are live, with a total value of $V=2^{50}$ base units, about half of Zcash's maximum supply. Making an output, or trying a key on one, takes $2^{16}$ steps. A classical attacker with $w$ steps has advantage $w/2^{128}$, and $\varepsilon$ and $g$ are negligible.

Lemma 4 then gives $\log_2\frac{1}{\eta}\ge 112-\log_2N$ for a reader that scans all outputs, and 112 for one that makes a single lookup. We use $\log_2\frac{1}{\eta}-1$ for $d$. The values of Theorem 1(a) add $\log_2(2V/U+1)$ bits per transaction, which is 20.2 at the lower rate and 11.2 at the higher, or half as much per output. So the table's first figure is $74.5-1+10.1$, rounded down like the rest.

| Bits per output | 100 per second | 50,000 per second |
| --- | --- | --- |
| Theorem 1, scan | 83 (10.4 bytes) | 70 (8.7 bytes) |
| Theorem 1, scan with the position named, or one lookup | 121 (15.1 bytes) | 116 (14.5 bytes) |
| Theorem 1, scan, no joint spends | 46 | 37 |
| Theorem 1, $\eta$ from $2^{-40}$ to $2^{-64}$ | 49 to 73 | 44 to 68 |
| Theorem 2, $\eta=2^{-40}$, every output a payment | 49 | 44 |
| Theorem 2, $\eta=2^{-40}$, half of them change | 29 | 25 |
| Theorem 3(a), $\theta=0$, scan | 36 | vacuous |
| Theorem 3(a), $\theta=0$, one lookup | 55 | vacuous |
| Theorem 4(a), scan | 35 | 17 |

The first two rows come to 65 and 95 GB per year at the lower rate, and 27 and 45 TB at the higher. Each further bit of unforgeability adds one bit to both. For a stateless wallet with key privacy, the second row rests on naming the position, since a single lookup conflicts with key privacy in the schemes covered by Section B.3 of the [bounds for stateless wallets](../wallets/memoryless-wallet-barriers.md). The rows for Theorem 2 are per spent output, and 99% of the outputs are spent. They take a single class, whose idle notes hold a value of at most $2^{40}$.

The values' share assumes that no fee is taken from the notes. Without that share, the first row is 73 and 64 bits, the second is 111 at both rates, and Theorem 2 gives 39 per spent payment.

The table also assumes that the reader learns a value without searching for it. Trying all $2V/U+1$ values on each output that it reads multiplies $w$ by that number, which lowers $\log_2\frac{1}{\eta}$ in Lemma 4 by twice an output's share. The first row is then 63 and 58 bits, and the second is 100 and 105.

Like Lemma 4, the table gives the forger the store for free. A reduction that must play out the history adds $2^{16}N$ steps to $w$. A scan then loses one bit of $\log_2\frac{1}{\eta}$, and a single lookup falls to $112-\log_2N$.

To reach reused keys we pay the transfer loss. For a test that plays out the whole history, $N\delta_K$ is $2^{-37}$ at the lower rate and $2^{-19}$ at the higher. This margin depends on how privacy is measured. With a statistical $\delta_K=2^{-40}$, the loss is $2^{-2.5}$ at the lower rate and above 1 at the higher. It is above 1 at both if $w$ steps give advantage $\sqrt{w/2^{128}}$, which [Micciancio and Walter](https://eprint.iacr.org/2018/077)'s definition of bit security allows for decision problems.

When the loss is above 1, reused keys have only Theorem 1(b). Likewise, Theorems 3(a) and 4 are vacuous once $k\delta$ or $M\delta$ reaches 1. The last row is low mainly because $M\delta$, which we take to be twice the transfer loss, is far larger than $\eta$.

For Theorem 3 we assume $V/v_0\approx 10^{11}$, so that $v_0$ is about $10^4$ base units. At the lower rate the relays last for 32 years with no fee, but for only 10.6 with a fee of $2v_0$. At the higher rate $Uv_0>V$, so there is too little value to give each live note $v_0$.

### E.2 Batches

We assume that a note heals in two epochs, and take every second epoch as a slot. A ten-year-old note then has $T=514$, and the helper makes $x/(2T)$ queries per note per epoch. Let $\kappa=256$ and $\omega=512$, with $\varepsilon$ and $\eta$ negligible. We take $q_1$ to be $16T$ rounded up to a power of two, and give the builder a round allowance of $2^{11}$ queries per entry plus $2^{47}$ per year. We set $\xi=2^{-10}$, with $\xi/4$ for each of its terms in $\delta$, $\sqrt{t}$ and $f$, and $\xi/16$ for each of the others.

| Transactions per second | Notes in the batch | Queries per note per epoch | $\delta$ | $q_2$ | $q_0$ |
| --- | --- | --- | --- | --- | --- |
| 100 | A block's worth | 0.0209 | $2^{-27}$ | $2^{105}$ | $2^{169}$ |
| 100 | An epoch's worth | 0.0206 | $2^{-39}$ | $2^{142}$ | $2^{230}$ |
| 50,000 | A block's worth | 0.0288 | $2^{-36}$ | $2^{133}$ | $2^{215}$ |
| 50,000 | An epoch's worth | 0.0285 | $2^{-48}$ | $2^{170}$ | $2^{276}$ |

A batch 4,096 times as large barely changes the bound. The bound is small because it asks for only 22 to 30 bits per version, and one answer brings 512. It comes to one hash per note in 35 to 50 epochs, where a sync service makes a step of a recursive proof in each. For a young note the state supplies much of what is needed. At one year, with $\xi=2^{-7}$ and an epoch's worth of notes, the bound is 0.015 at the lower rate and 0.023 at the higher, and a 1,024-bit state lowers these to 0.003 and 0.009.

The last three columns give the healing that each row needs: advantage at most $\delta$, against about $q_2$ queries if points are key-separated and about $q_0$ otherwise. Since $t_0$ is above $2^{-254}$ in every row, points are key-separated if each private query contains a 256-bit key and its slot.

If $q$ queries give advantage $q/2^{256}$, then all four rows hold with key separation, and the two for a block hold without it. If they give $q/2^{128}$, no row holds, and nor do the one-year figures. At the lower rate we can rescue a block's worth of notes by relaxing $\xi$ to $2^{-7}$, which gives 0.0197 with key separation. At the higher rate no choice of $t$ and $r$ brings $\xi$ below $1/2$ at ten years, even for a block, and so the bound is vacuous.

### E.3 Messages

Thirty years hold 1,540 steps of two epochs. We assume that the wallet sends a message in every step, so that $T=\lfloor 1540/r\rfloor$. We treat all traffic as abandoned prefixes of equally frequent lengths, which favors the bound and gives each class $2n/\binom{r+1}{2}$ positions. A read fetches a 96-byte cell, whose address has 36 bits at the lower rate and 45 at the higher. That is room for one 32-byte copy of every entry, and a larger memory lowers the figures.

The reads below are the cells that the proof opens. They come from Theorem 6(b) in the certificate form, with $\tau=1/2$, $s=21$, $\varepsilon\le 1/5$, $\Gamma^k=2^{19}$ and $\delta\le 2^{-21}$. The ladder must serve $T=1540$, since dropping first messages shortens attempts. We size it by exact tails for the same $\delta$, with half for each term.

| Messages $r$ | Exposures $k$ | Least reads, 100 per second | Least reads, 50,000 per second | Names in the ladder |
| --- | --- | --- | --- | --- |
| 2 | 35 | 5 | 10 | 360 |
| 3 | 16 | 2 | 5 | 162 |
| 5 | 9 | 1 | 2 | 75 |

If the proof may also rely on a fixed 5 MB table, which adds to $b$, the 5 and 10 reads fall to 0 and 1.

The certificate form needs $\eta=0$. Now take a protocol with $\eta=2^{-128}$, where unproved reads count too. Part (b) with errors keeps the table's $k$ and its other parameters, apart from $\tau$. It gives 2 and 7 reads at $r=2$ ($\tau=0.92$), 1 and 3 at $r=3$ ($\tau=0.88$), and 1 and 2 at $r=5$ ($\tau=0.81$). Part (a) allows a larger $\delta$ but a smaller $k$. Take $T\tau^{-T}\eta=1/16$, $s=4$ and $\varepsilon+\delta\le 1/8$. At $r=2$ it allows $k=6$, and gives 1 and 2 reads with $\tau\approx 0.902$. At $r=3$ it allows $k=1$, for 0 and 1 reads. At $r=5$ it does not apply, since $5^5>T$.

For a wallet with seeds, $\varepsilon$ and $\eta$ include the term of Section D.1: one advantage per seed, for a test that runs the whole history. Take $N$ seeds and $2^{16}N$ steps, as in Section E.1. If $w$ steps give advantage $w/2^{256}$, the term is $2^{-165}$ at the lower rate and $2^{-147}$ at the higher, and the figures for $\eta=2^{-128}$ stand. At $w/2^{128}$ it equals the transfer loss of Section E.1, and at $r=2$ part (a) forces only one read. So does part (b), at the best parameters of the script's search.

## F. Beyond these models

**Ways around the bounds.** Each hypothesis marks a place where a design might do better. We offer the following as sketches.

Several ideas each escape a part of the storage bounds. A store can hide its size or add noise to it, and a scheme can require real dummies with a limit on their uses. A ledger can keep a registry of keys: in Bonsai, [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) have validators store one commitment per visible account, and leave the nullifiers in wallets. Or a class of notes can drain completely, so that none is idle. [Cachin and Wicht](https://eprint.iacr.org/2025/1124) sort outputs into bins that are pruned once they are used up, and [Cachin, Lehnherr, Villacis and Wicht](https://eprint.iacr.org/2026/1503) show that pruning exhausted sets needs no stronger synchronization.

Theorem 6 counts attempts, so a wallet can make fewer. If it doubles its wait with each of its own mined messages, then $T$ is only logarithmic in the note's age. A scheme can also accept small classes of look-alikes, which lowers $n$. And a reader can run a sumcheck over the whole table, with one proved read, many unproved ones and $\eta>0$. That falls between the theorem's two forms, since one charges for unproved reads and the other needs $\eta=0$. For comparison, [Campanelli et al.](https://eprint.iacr.org/2025/238) preprocess a table so that lookups can be proved in sublinear time. Finally, entries with public-key structure are outside both Sections C and D.

**Open problems.** Four questions remain.

- Does Theorem 4 extend to notes with values, and how much exclusion data do they need if privacy may rest on any assumption?
- Does the batch bound hold when versions depend on the chain?
- Does Theorem 6 have a random-oracle form, as Lemma 5 does?
- If a note may be stranded only with small probability, do about $T^{1/r}$ lookups still suffice, or do the reads become linear in $T$?

**Lean.** The [Lean files](../../lean/sets/pruned-one-time-notes) prove Theorem 3(d) (`cap_chain`) and Lemma 7 (`pivot`), and check counting arguments and real inequalities from the other proofs. For storage they count in place of using entropy. With uniform keys, few tuples of keys can be mostly accepted by a state of $S$ bits that accepts few keys (`filter_bits`, after the term for the keys in Lemma 2). The same count follows from the hypotheses of Theorem 2 with the false-accept rate $\eta$, without contents, where the swapped histories enter only through liveness and blindness (`swap_count_rate`). If $g$ and $P(\varepsilon+\delta)$ are at most $1/8$ and $1/\eta$ is a power of two that divides the number of keys, it gives $S+3\ge P(\log_2\frac{1}{\eta}-1)$, matching the 39 bits of Section E.1 at $\eta=2^{-40}$ (`swap_count_bits`). For larger $\varepsilon+\delta$ it loses $j\approx 8P(\varepsilon+\delta)$ of the keys and $\log_2\binom{P}{j}$ bits, which leaves it weaker than Theorem 2 when $g$ is negligible. For batches and messages, they check the routing inequality (`route`) and two inequalities in the proof of Theorem 6(a), given the censor's expected exposures (`pivot_exposure`, `quarters`). The steps that involve entropy, oracles or reductions are not formalized. [Two further scripts](../../code/sets/pruned-one-time-notes/README.md) try Lemmas 2 and 5, Theorem 3(d), the censor of Theorem 6 and two of the ways around on small cases.
