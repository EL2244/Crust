# Three barriers to private witness upkeep, and a private path refresh

To spend a note, a wallet needs a *witness* of two facts. One is *inclusion*: the note was created in the history that a published digest, the *anchor*, commits to. The other is *exclusion*: its nullifier, the value that marks it as spent, has not appeared. Both go stale as the chain grows.

Tachyon, Zcash's proposed next protocol, gives a note a new nullifier in each *epoch*, a fixed run of blocks ([Chapter 5](../../05-sets.md)). A wallet can [hand off the upkeep](../../goals.md#r23) to a *sync service*, which holds no key and extends the proof of exclusion epoch by epoch. A service that is given the nullifiers for a range of epochs [may recognize a spend inside that range](../../goals.md#r15).

Could hashes alone give more than that? We would like a *blind* service, which cannot recognize the spend even inside its range. And if a hash-based ledger shows inclusion by a path in a Merkle tree, we would like a short, hidden *first fetch*: a way to download an old note's path for the first time without telling the server where the note lies.

Both turn out to be private information retrieval in disguise. A scheme that does either with a small enough state or download already contains public-key cryptography, and for schemes that use only a random oracle we get lower bounds in bits. A similar argument limits how much of its history a private ledger can forget. After these three barriers we look at what hashes can do, which is to keep a Merkle path current in private once the wallet holds it. That reaches neither aim.

## The idea

Suppose that a service watches one of Bob's 1,000 notes, and is so blind that it cannot tell which, even when shown a spend of each. Suppose also that whatever the service and the ledger keep about which spends were mined fits in 100 bits, and that Bob can tell from those bits whether the watched note has been spent.

Now let Alice hold a database of 1,000 random bits, and let her play ledger and service in her head. Bob sends her the 1,000 spends and a request to watch note $j$. She mines spend $a$ exactly when her bit $a$ is 1, and sends back the 100 bits. Bob learns bit $j$, and Alice does not learn $j$. That is *private information retrieval*: reading an entry of a database without showing which, and without downloading it all.

A hundred bits cannot describe the other 999, so Bob remains unsure of most of them. That doubt can be amplified into *oblivious transfer*, in which Bob learns one of Alice's two bits and nothing about the other, while Alice does not learn which he chose. [Di Crescenzo, Malkin and Ostrovsky](https://doi.org/10.1007/3-540-45539-6_10) (Eurocrypt 2000) showed that private retrieval from a single server gives oblivious transfer. That in turn gives key agreement, which a random oracle alone cannot provide against an eavesdropper with unlimited computation and polynomially many queries ([Impagliazzo and Rudich](https://doi.org/10.1145/73007.73012), STOC 1989; [Barak and Mahmoody](https://eprint.iacr.org/2008/032)).

Lattices do give oblivious transfer. So a conclusion of this kind is a barrier for hashes, and leaves room for lattice schemes, such as [oblivious sync with logarithmic reads](../sets/oblivious-sync-reads.md) and [hidden non-membership by trial decryption](../sets/hidden-non-membership-lookup.md).

## The three barriers

Here $\lambda$ is the security parameter, and the asymptotic claims take all errors to be negligible.

1. **Pruning** (Section B). While a wallet is offline, $k$ spends are mined, any of which could have been its own. When it returns, the ledger must refuse its note if it was spent, and may wrongly refuse an unspent note with probability $\varepsilon$. Under perfect privacy, validators and archives together must then keep $\log_2(1/\varepsilon)$ bits per spend, whatever cryptography they use. The bound extends to statistical privacy and, if spends can be simulated from public data, to schemes that use only a random oracle. With such simulation, a state of $O(\log\lambda)$ bits per spend yields key agreement, though that is informative only for notes that a wallet made for itself.

2. **Blind exclusion** (Sections C and D). Let the wallet send a single request, which hides the watched note among $A$ candidates even from a server that is shown a spend of each. If each spend is mined independently with probability 1/2, a state noticeably shorter than $A-1$ bits yields oblivious transfer. A server might instead keep a full archive and answer a blind query when the wallet returns. With half of the shown spends mined, the same then holds for a download noticeably shorter than one bit per mined spend.

3. **Hidden inclusion** (Section D). A first fetch also settles whether the note is in the ledger: it should *accept* a note that is there, and accept an absent one only with small probability. Let the server collude with the senders, so that it knows who was paid with each note. A fetch that hides among $A$ independent notes and downloads $O(\log\lambda)$ bits per note yields oblivious transfer, even if it is the server that decides whether to accept the note. If acceptance depends only on the note and on a download that is the same for all notes, a lower bound in bits holds whatever cryptography is used.

For schemes that use only a random oracle, we compute the following. "256-bit privacy" means that a distinguisher with unlimited computation and $Q$ classical queries has advantage at most $Q/2^{256}$. In the first two rows, the error is the probability of taking an unspent note for spent, or the reverse. In the last, it is the probability of accepting an absent note, and a note that is present is always accepted. The figures also depend on how many queries the honest parties make, and Section H lists the counts that we assume.

| Lower bound, in bits | Error | 256-bit privacy | 128-bit privacy |
| --- | --- | --- | --- |
| State per spend (Theorem 6(b)) | $2^{-40}$ | 40.0 | 28.6 |
| State for a blind service, per candidate other than the watched one (Theorem 7(c)) | $2^{-40}$ | 1.000 | 0.998 |
| First fetch, per note of the set in which it hides (Theorem 8(b)) | $2^{-108}$ | 50.4 | 9.6 |

Forty bits is 5 bytes, against the [64 bytes](../../conventions.md#tachyons-sizes) that each of Tachyon's *actions* (a spend or an output) publishes to prevent double spends. The plain way to hide a first fetch is to download every 32-byte note commitment, which takes 256 bits per note. For a download that is the same for all notes and alone decides their acceptance, Theorem 8(c) raises the last row to 108 bits. The gap between 50.4 and 108 is open.

## What hashes can do

Once a wallet holds a Merkle path, keeping it current in private is cheap. Suppose that each block hashes its notes to a *block root*, and that consensus takes as the anchor the root of a tree over all of these. With $2^{24}$ blocks and 256-bit digests, 800 bytes update every path that the wallet holds, and the request shows only when it last visited. A *skyline* hides that too. It is a list of tree nodes that covers the whole chain, finely for recent blocks and coarsely for old ones, and every wallet downloads the same list, of at most 139 kB. It refreshes a path after an absence of up to 255 times the age that the note had at the last visit, and it gives a first path to any of the last 511 blocks (10.6 hours). Both methods rest on a collision-resistant hash and authentic headers of final blocks. They refresh a witness before proving, and the path inside the note's block must be fetched separately (Section F).

We also record a side result in Section G: the *fold lookup*, in which a spend swaps the top of its hidden Merkle path for a lookup in a public table. In an ideal commit-and-prove system it is perfectly hiding, and has soundness error $1/|F|$ per round over a field $F$. Under recursion we estimate that it costs more than it saves. With two inputs and 14 levels it removes three to nine *hash calls* (compressions) from the recursive verifier and adds 16.

Parts of the first and third barriers, of path refresh and of the lookup are proved in Lean (Section I).

## Related work

[Ostrovsky and Skeith](https://eprint.iacr.org/2007/059) survey single-server private retrieval and its ties to oblivious transfer, and their [private searching on streams](https://eprint.iacr.org/2005/242) is a close relative of a blind service. [Haitner, Hoch and Segev](https://eprint.iacr.org/2007/351) bound the communication of retrieval built from black-box trapdoor permutations, and [Dujmovic and Hajiabadi](https://eprint.iacr.org/2024/694) bound the public-key operations that retrieval needs. The latter also record, as folklore (their Lemma 3), that a hidden test of membership in any set of up to $n$ elements gives private retrieval, if the set's holder sends fewer than $n$ bits. Our Theorem 8 lets the scheme make the elements, asks for privacy only on average, and for inclusion reaches $O(\log\lambda)$ bits per element. In the same spirit as our reductions, [Fisch, Liu, Tromer and Wang](https://eprint.iacr.org/2026/910) show that oblivious message retrieval with strongly unlinkable detection keys is at least as hard as private retrieval.

[Christ and Bonneau](https://eprint.iacr.org/2022/1478) show that a cryptocurrency needs either a linear state or a near-linear rate of witness updates, and [Bonneau, Chen, Christ and Karantaidou](https://eprint.iacr.org/2025/234) bound the updates in append-only accumulators. Other models of upkeep include the anonymous updates of [Jaques, Lodder and Montgomery](https://eprint.iacr.org/2022/1362), the privately delegated ones of [Soóki-Tóth, Glasz, Kavousi and Seres](https://eprint.iacr.org/2026/832), the outsourced state of [Dachman-Soled et al.](https://eprint.iacr.org/2024/1139) and the mutator sets of [Szepieniec and Værge](https://eprint.iacr.org/2023/1208).

Path refresh is folklore, and draws on transparency logs ([Dowling, Günther, Herath and Stebila](https://eprint.iacr.org/2016/452); [Hu et al.](https://eprint.iacr.org/2021/453)) and the asynchronous accumulators of [Reyzin and Yakoubov](https://eprint.iacr.org/2015/718). The fold lookup is a variant of the membership proofs of [Groth and Kohlweiss](https://eprint.iacr.org/2014/764) and [Bootle and Groth](https://eprint.iacr.org/2018/045), with one public claim for all inputs, and masks that do not depend on the table. It also draws on [Goel, Green, Hall-Andersen and Kaptchuk](https://eprint.iacr.org/2021/1656), [Feneuil and Rivain](https://eprint.iacr.org/2023/1573), [Hazay et al.](https://eprint.iacr.org/2024/1427) and [Frigo and shelat](https://eprint.iacr.org/2024/2010).

## A. Notation and tools

Logarithms are base 2, all probability spaces are finite, and most letters are local to their section. $H$, $I$ and $\mathrm{KL}$ are entropy, mutual information and relative entropy in bits, $\mathrm{TV}$ is total variation distance, and $\lambda$ is the security parameter. The binary entropy and the binary divergence are

```math
h(x)=-x\log x-(1-x)\log(1-x),\qquad d(a\Vert b)=a\log\frac{a}{b}+(1-a)\log\frac{1-a}{1-b}.
```

Put $\bar{h}(x)=h(\min(x,1/2))$, which is concave and non-decreasing, and let $h^{-1}$ be the inverse of $h$ on $[0,1/2]$. A variable *has $S$ bits* if it takes values in a set of size $2^S$. For a bit $X$ and a variable $V$, put $`\mathrm{bias}(X\mid V)=\mathrm{E}_V|\Pr[X=0\mid V]-\Pr[X=1\mid V]|`$, so that the best guess of $X$ from $V$ succeeds with probability $(1+\mathrm{bias})/2$.

We use the chain rule, data processing and subadditivity of entropy freely. Fano's inequality says that a guess of $`X\in\{0,1\}^{\kappa}`$ from $V$ with error $s$ gives $H(X\mid V)\le h(s)+s\kappa$, and $H(X\mid V)\le\bar{h}(s)$ for a bit. If $b_1,\ldots,b_A$ are independent given $Z$, then what a variable $Y$ knows about them adds up: $\sum_aI(b_a;Y\mid Z)\le I(b;Y\mid Z)$.

### Three models

Privacy always says that two distributions are *$`\delta`$-close*, and the model decides what that means.

- In the *statistical* model, it means $\mathrm{TV}\le\delta$.
- In the *standard* model, it means that polynomial-size circuits have advantage at most $\delta$. Honest algorithms run in polynomial time and may use the code of a hash in any way. A barrier then says that the scheme yields oblivious transfer or key agreement. Our reductions are straight-line, so they hold unchanged for quantum distinguishers.
- In the *oracle* model, all parties share a uniform function $O$ on a finite domain, and honest parties are classical. Here *$`\delta(Q)`$-close* refers to distinguishers with unlimited computation and $Q$ classical queries. This covers black-box use of hashes. Lemma 9 extends it to hashes evaluated inside proofs that are only made, checked and recursed on.

### From a test to information

If a test can tell a value that went into a state from a fresh one, then the state carries information about that value. Lemma 1 says how much. Lemma 2, the Bretagnolle–Huber inequality, goes the other way: with only a few bits of information, every test sometimes errs.

**Lemma 1 (binary test).** Let a randomized test read $(X,Y,Z)$. Suppose that it passes with probability at most $a$ under the joint distribution, and at least $b>a$ under the product distribution $`P_ZP_{X\mid Z}P_{Y\mid Z}`$. Then

```math
I(X;Y\mid Z)\ge d(a\Vert b)\ge(1-a)\log\frac{1}{1-b}-1.
```

*Proof.* $I(X;Y\mid Z)$ is the relative entropy of the joint distribution to the product. Data processing gives $I\ge d(a'\Vert b')$ for the true pass probabilities $`a'\le a<b\le b'`$. Where $`a'<b'`$, the partial derivatives of $d$ are $`\log\frac{a'(1-b')}{b'(1-a')}<0`$ and $\frac{(b'-a')\log e}{b'(1-b')}>0$, so $d(a'\Vert b')\ge d(a\Vert b)$. Finally, $d(a\Vert b)=-h(a)+a\log\frac{1}{b}+(1-a)\log\frac{1}{1-b}$. ∎

Since $d(a\Vert b)=d(1-a\Vert 1-b)$, complementing the test gives $I\ge d(a\Vert b)$ also when the inequalities in the hypothesis are reversed.

**Lemma 2 (distance from divergence).** $\mathrm{TV}(P,P')\le\sqrt{1-2^{-\mathrm{KL}(P\Vert P')}}\le 1-2^{-\mathrm{KL}(P\Vert P')-1}$.

*Proof.* By Cauchy–Schwarz, $(\sum\sqrt{PP'})^2\le\sum\min(P,P')\cdot\sum\max(P,P')=(1-\mathrm{TV})(1+\mathrm{TV})$. By Jensen's inequality, $`\sum\sqrt{PP'}=\mathrm{E}_P\,2^{-\frac{1}{2}\log(P/P')}\ge 2^{-\mathrm{KL}/2}`$. The last step is $\sqrt{1-x}\le 1-x/2$. ∎

### From a little doubt to oblivious transfer

Our reductions leave Bob only somewhat unsure of the bit that he should not learn. That is enough, because the exclusive-or of many such bits is nearly uniform.

A *$`(\delta_1,q,\varepsilon_1)`$-transfer* is a protocol between two semi-honest parties in which Bob has an input bit $c$, Alice outputs bits $x_0,x_1$, and Bob outputs $y$. Alice's views for $c=0$ and $c=1$ are $\delta_1$-close. For each $c$, Bob gets his chosen bit, in that $\Pr[y\ne x_c]\le\varepsilon_1$, and his view $V_B$ leaves the other in doubt, in that $`\mathrm{bias}(x_{1-c}\mid V_B,x_c)\le q`$. A *bit agreement* is a key agreement on one bit. Its *agreement* is the probability that the two keys are equal, and the *eavesdropper's success* is the probability that a polynomial-size circuit guesses Alice's key from the transcript.

**Lemma 3 (amplification).** In the standard model:

(a) A $(\delta_1,q,\varepsilon_1)$-transfer gives an $(n\delta_1,q^n,n\varepsilon_1)$-transfer for every $n$.

(b) If $\delta_1$ and $\varepsilon_1$ are negligible and $q\le 1-1/\mathrm{poly}$, then semi-honest oblivious transfer exists.

(c) A $(\delta_1,q,\varepsilon_1)$-transfer gives a bit agreement with agreement at least $1-\varepsilon_1$ and eavesdropper's success at most $(1+q)/2+\delta_1$.

*Proof.* (a) Run $n$ independent copies with the same $c$, and output the exclusive-or of the $x_0$, of the $x_1$ and of the $y$. The error follows from a union bound, and Alice's advantage from a hybrid over the copies, each of which the reduction can sample. For fixed $c$ the copies are independent, so $`\mathrm{E}[(-1)^{\oplus x_{1-c}}\mid\text{all }V_B,x_c]`$ is the product of the single-copy terms, and its expected absolute value is at most $q^n$. Bias cannot grow when the condition is coarsened.

(b) Take $n=\lceil\lambda/(1-q)\rceil$, so that $q^n\le e^{-\lambda}$. For inputs $s_0,s_1$, Alice sends $s_0\oplus x_0$ and $s_1\oplus x_1$. Given Bob's view and $x_c$, the bit $`x_{1-c}`$ is within $q^n/2$ of uniform, so $`s_{1-c}`$ is statistically hidden.

(c) Bob sets $c=0$, and the keys are $x_0$ and $y$. Alice can run the eavesdropper on the transcript and test its guess of $x_0$, so its success changes by at most $\delta_1$ when $c=1$. There the transcript is part of $V_B$, so its success is at most $(1+q)/2$. ∎

### A stand-in for the wallet

In the oracle model we need someone who has seen a wallet's message, but not its secret, to carry on as the wallet would. Say that the wallet published a nullifier $O(K)$ for a long random key $K$. The stand-in picks a random $K'$ and pretends that $O(K')$ is that nullifier. The server almost surely queries neither key, so the pretense never shows.

In general, the stand-in uses unlimited computation to sample a whole private history that fits the message, with made-up oracle answers. To keep these from clashing with what others see, it first asks the real oracle every query that the wallet is at all likely to have made. This is the technique of learning heavy queries, as in [Barak and Mahmoody](https://eprint.iacr.org/2008/032).

The *real run* has three steps.

1. The wallet's first phase $B_1^O$ outputs $m$. Its view $W$ consists of its randomness and its query set $Q_W$, with the answers. The output $m$ contains a table $L_0$ of some of these query–answer pairs, and at most $q_1\ge 1$ points of $Q_W$ lie outside $L_0$.
2. The server $\mathsf{Al}^O(m;b)$, with randomness $b$ independent of $(O,W)$, makes at most $q_A$ queries and outputs $\sigma$.
3. The wallet's second phase $B_2^O(W,\sigma)$ makes at most $q_2$ queries and outputs $o$.

Fix a threshold $\theta>0$ and an integer $r$, and let $N=2r\lceil q_1/\theta\rceil$. The *learner* starts with the table $L=L_0$. While some point $x$ outside $L$ has $\Pr[x\in Q_W\mid m,L]\ge\theta$, it queries the first such $x$ and adds it to $L$, stopping after $N$ queries at the latest. Let $e=(m,L)$ be all that it then knows, and let $\mu_e$ be the distribution of $W$ given $e$.

Write $W\triangleright O$ for the oracle that answers from $W$ on $Q_W$ and from $O$ elsewhere. The *fake run* equals the real run up to $\sigma$. The stand-in then draws $W'\sim\mu_e$ with fresh randomness, and outputs $o'=B_2^{W'\triangleright O}(W',\sigma)$.

**Lemma 4 (stand-in).** In the oracle model,

```math
\mathrm{TV}\big((e,b,\sigma,W,o)_{\mathrm{real}},(e,b,\sigma,W',o')_{\mathrm{fake}}\big)\le\xi:=(2q_A+q_2)\theta+2^{-r}.
```

*Proof.* First, the learner rarely reaches its cap. Consider it without the cap, at any intermediate view $e_t$. Each later query is a new point outside $L_0$, and lies in $Q_W$ with probability at least $\theta$ given the view at that time. So $`\theta\,\mathrm{E}[\text{later queries}\mid e_t]\le q_1`$. By Markov's inequality, $2\lceil q_1/\theta\rceil$ further queries occur with probability at most $1/2$ given $e_t$. Applying this $r$ times, the cap is reached with probability at most $2^{-r}$.

Both runs have the same distribution of $e$. Fix an $e$ at which the learner stopped before the cap, so that every point outside $L$ lies in $Q_W$ with $\mu_e$-probability below $\theta$. The event "the view is $W$ and the learner's table is $L$" depends only on the wallet's randomness and on $O$ at $Q_W$ and $L$. So given $(e,W)$, the oracle is $`W\triangleright O^{*}`$, where $`O^{*}`$ agrees with $L$ and is uniform and independent elsewhere.

Draw $W,W'\sim\mu_e$, $`O^{*}`$ and $b$ independently. We compare both runs with an *ideal run*, which computes $`\sigma=\mathsf{Al}^{O^{*}}(m;b)`$ and then $`B_2^{W'\triangleright O^{*}}(W',\sigma)`$.

The real run, with its view named $W'$, gives both algorithms the oracle $`W'\triangleright O^{*}`$. It equals the ideal run unless $\mathsf{Al}$ queries $`Q_{W'}`$ outside $L$. In the ideal run the queries of $\mathsf{Al}$ are independent of $W'$, so this has probability at most $q_A\theta$.

The fake run is the ideal run with $`O^{*}`$ replaced by $`W\triangleright O^{*}`$. They agree unless $\mathsf{Al}$ or $B_2$ queries $Q_W$ outside $L$. The ideal run is independent of $W$, so this has probability at most $(q_A+q_2)\theta$. ∎

The oracle-model parts of Theorem 8 allow any number of rounds, and use a published result in place of this lemma.

**The Barak–Mahmoody theorem** (Theorem 3.1 of [their paper](https://eprint.iacr.org/2008/032)). Suppose that two parties make at most $n_A$ and $n_B$ oracle queries, and that their outputs agree with probability at least $\rho_0$. Then for every $`0<\tau<\rho_0`$, a deterministic eavesdropper with $`400\,n_An_B/\tau^2`$ queries finds one named party's output with probability at least $\rho_0-\tau$.

## B. Pruning

A ledger that stores every nullifier grows forever. How much can it forget? Take the plainest case, in which each spend publishes a uniform nullifier. A wallet returns after $k$ spends, and the ledger must decide from what it kept whether the wallet's nullifier was among them. A false positive *burns* an unspent note, and a false negative allows a *replay* of a spent one. This is a membership filter, and [Carter et al.](https://doi.org/10.1145/800133.804332) (STOC 1978) showed that a filter with false-positive rate $\varepsilon$ and no false negatives needs about $\log(1/\varepsilon)$ bits per member.

Under perfect privacy, no cleverer format of spends does better. Any spend could have been the returning wallet's. So given a spend, imagine a wallet that would have made it, and ask whether the ledger would now let that wallet spend. The answer must be no for a spend that was mined, and yes for a fresh one that was not. The state is therefore a filter for the spends, whatever they look like.

### The ledger game

A public context $C$ holds everything that the adversary has seen, including whatever wallets have handed to services. Then come $k$ slots, with messages $m=(m_1,\ldots,m_k)$, and $`C_j=(C,m_1,\ldots,m_{j-1})`$ is the history before slot $j$. A message includes everything from which the state is computed. The *retained state* $\sigma=\mathsf{State}(C,m)$ uses fresh randomness and has $S$ bits. It is everything about $m$ that validators, servers and archives keep.

For a slot $j$ there is an *offline wallet*, whose secret $K$ is never updated from slot $j$ on. It can spend with an algorithm $\mathsf{Tx}(K,C_j)$. At the end, the honest wallet program is restored to the state $K$ and tries to spend, in any interaction with the holders of $\sigma$. The bit $\mathsf{Acc}(K,C_j,\sigma)$ says whether it succeeds.

In *world 0* the wallet sends nothing in slots $j,\ldots,k$. In *world $j$* the message $m_j$ is its spend $\mathsf{Tx}(K,C_j)$. A subscript on a probability or an information names the world. The wallet may differ from slot to slot and may be created after $C$, but world 0 is the same for all slots. We require four things.

- **(I1)** $(C_j,K)$ has the same distribution in both worlds.
- **(I2)** In world 0, $K$ is independent of $m$ given $C_j$. In world $j$, it is independent of $m$ given $(C_j,m_j)$.
- **No burn:** $\Pr_0[\mathsf{Acc}=1]\ge 1-\varepsilon$.
- **No replay:** $\Pr_j[\mathsf{Acc}=1]\le\eta$.

Condition (I2) says that the wallet's secret reaches the later ledger only through its own spend. It holds when the other owners' secrets are independent of $K$ given $C$ and each message is computed from its sender's secret and public data, since conditioning on such a message keeps independent secrets independent.

### Statistical privacy

Some ledgers show which bucket of notes a spend comes from, and hide it only within the bucket. The theorem allows for this with a public *label* on each message. Full privacy is the case of a single label, and is the one to have in mind first.

**Theorem 5 (statistical state bound).** For each slot $j$, let $\ell_j$ be a label determined by $(C_j,m_j)$, such that $`\pi_{j,l}=\Pr_0[\ell_j=l\mid C_j]`$ does not depend on $C_j$. Let $J$ be a set of pairs $(j,l)$ with $`\pi_{j,l}>0`$, each with its own offline wallet and its own world $j$ in the ledger game. For each pair, suppose that no burn holds given $\ell_j=l$, and that the distribution of $(C,m)$ in world 0 given $\ell_j=l$ is within total variation distance $\delta$ of its distribution in that world $j$. Put $`k'=\sum_{(j,l)\in J}\pi_{j,l}`$. If $`\eta+\delta<1-\varepsilon-\delta`$, then

```math
S\ge k'\,d(\eta+\delta\Vert 1-\varepsilon-\delta)\ge k'\Big((1-\eta-\delta)\log\frac{1}{\varepsilon+\delta}-1\Big).
```

So $k'$ is the expected number of spends that could be an offline wallet's, and under full privacy $k'=k$. Public buckets still give $k'=k$ as long as every bucket holds a note of an offline wallet. Only exhausted buckets drop out.

*Proof.* Fix $(j,l)$, and let $P$ be world 0 given $\ell_j=l$. Since $`\pi_{j,l}`$ is constant and $K$ is independent of $m$ given $C_j$, under $P$ the pair $(C_j,K)$ keeps its distribution, and $K$ stays independent of $(m,\sigma)$ given $C_j$. Let $\Gamma(\cdot\mid C_j,m_j)$ be the distribution of $K$ given $(C_j,m_j)$ in world $j$, and arbitrary where that is undefined. Our test draws an imagined wallet $`K^{*}\sim\Gamma(\cdot\mid C_j,m_j)`$ and outputs $`\mathsf{Acc}(K^{*},C_j,\sigma)`$.

*On the joint distribution, the test is a replay.* Apply the randomized map "draw $\sigma$, draw $`K^{*}`$" to $(C,m)$. On the world-$`j`$ transcript it yields the true distribution of $(C,m,\sigma,K)$ in world $j$, by (I2). So under $P$ the test passes with probability at most $\eta+\delta$.

*On the product distribution, it is a first spend.* Apply the map "draw $`K^{*}`$, draw $\sigma\sim P(\sigma\mid C_j)$" to $(C_j,m_j)$. On the $P$-transcript this runs the test on the product distribution. On the world-$`j`$ transcript, $`(C_j,K^{*})`$ is distributed as $(C_j,K)$, so by (I1), $`(C_j,K^{*},\sigma)`$ is distributed as $(C_j,K,\sigma)$ under $P$. So the test passes with probability at least $1-\varepsilon-\delta$.

Lemma 1 gives $I_P(\sigma;m_j\mid C_j)\ge d$, where $d$ is the divergence in the statement. The label is a function of $(C_j,m_j)$, so

```math
I_0(\sigma;m_j\mid C_j)\ge I_0(\sigma;m_j\mid C_j,\ell_j)\ge\sum_{l:(j,l)\in J}\pi_{j,l}\,d.
```

By the chain rule, the left sides sum over $j$ to $I_0(\sigma;m\mid C)\le S$. ∎

The bound does not depend on how many notes stay unspent. In this game it is tight to within $\log e\approx 1.44$ bits per spend. Let every message be an independent uniform nullifier, and let $K$ be one more. Keep the set of their prefixes of $\log(k/\varepsilon)$ bits, and accept when the prefix of $K$ is absent. Then $\eta=\delta=0$, a burn has probability at most $\varepsilon$, and $`S\le\log\sum_{i\le k}\binom{k/\varepsilon}{i}\le k(\log\frac{1}{\varepsilon}+\log e)`$. A real ledger would also have to withstand an adversary who grinds prefixes, which this game does not ask.

### Computational privacy

The test above samples a secret from a spend. That need not be efficient, so computational privacy says nothing about it. There are two ways around this. In the standard model, we let the true wallet run the test. It can tell from $\sigma$ whether its spend was mined, and if $\sigma$ is short an eavesdropper cannot be sure, which is a weak key agreement. In the oracle model, the stand-in of Lemma 4 runs the test with a bounded number of queries.

Both ways need spends that can be simulated from public data. A *cover sampler* $\mathsf{Sim}(C_i)$ draws a message for slot $i$ from fresh randomness. It keeps no state, and need not be efficient. A *cover stream* draws every message from $\mathsf{Sim}$. For a shielded ledger we first strip the proofs from the messages by Lemma 9, after which $\mathsf{Sim}$ outputs uniform strings and a public anchor. Theorem 6 does not cover a state that uses the bytes of proofs in a way that Lemma 9 excludes.

**Theorem 6 (pruning under computational privacy).** Let one offline wallet serve all slots of the ledger game.

(a) *Standard model.* Suppose that $(C,K)$ and the other owners' secrets come from a protocol between the wallet and the others, whose transcript is part of $C$. Let $j$ be uniform in $[k]$, and let $\tilde{m}$ be a cover stream. Suppose that mined and unmined spends both look like cover:

- In world $j$, $(j,C,m)$ is $\delta$-close to $(j,C,\tilde{m})$.
- In world 0, with an unmined spend $`m^{*}=\mathsf{Tx}(K,C_j)`$, the tuple $`(j,C,m,m^{*})`$ is $\delta$-close to $`(j,C,\tilde{m},\tilde{m}^{*})`$, where $`\tilde{m}^{*}`$ is a second independent draw of $\mathsf{Sim}$ for slot $j$.

Put $q=\sqrt{1-2^{-S/k}}$. Then for every $n$ there is a bit agreement with agreement at least $1-n(\varepsilon+\eta)/2$ and eavesdropper's success at most $(1+q^n)/2+n\delta$. If $\varepsilon,\eta,\delta$ are negligible and $S=O(k\log\lambda)$, then key agreement exists.

(b) *Oracle model.* Let $(C,K)\gets\mathsf{Init}^O$. Take as world 0 the cover stream, and as world $j$ the cover stream with $m_j=\mathsf{Tx}^O(K,C_j)$. Suppose that no burn and no replay hold in these *cover worlds*, and that $(C,m)$ is $\delta(Q)$-close between them. Suppose that the queries are bounded as follows.

- The ledger's own hashing is a deterministic $\mathsf{Pub}^O(C_j)$ with at most $q_A$ queries, whose query table is $L_0$.
- $\mathsf{Init}$, $\mathsf{Sim}$ before slot $j$ and $\mathsf{Tx}$ together query at most $q_1$ points outside $L_0$.
- $\mathsf{Sim}$ from slot $j$ on and $\mathsf{State}$ together make at most $q_A$ queries, and $\mathsf{Acc}$ makes at most $q_2$.

With $N$ and $\xi$ from Lemma 4, put $Q=2q_A+q_2+N$ and $\delta'=\delta(Q)+\xi$. If $`\eta+\delta'<1-\varepsilon-\delta'`$, then $`S\ge k\,d(\eta+\delta'\Vert 1-\varepsilon-\delta')`$.

*Proof.* (a) Bob plays the wallet, and Alice plays everyone else. She draws $j$, runs the slots before $j$, and sends $(j,C_j)$. Bob answers with $`m^{*}=\mathsf{Tx}(K,C_j)`$. Alice draws a bit $\beta$, and mines $`m^{*}`$ if $\beta=0$ and a message of her own if $\beta=1$. She runs the remaining slots privately and sends $\sigma$. Her key is $\beta$. Bob's is $\mathsf{Acc}(K,C_j,\sigma)$, which he computes by playing the holders of the state himself. They disagree with probability at most $(\eta+\varepsilon)/2$.

The eavesdropper sees $`(j,C_j,m^{*},\sigma)`$, an efficient function of the transcripts in the hypothesis. So we may pass to the cover stream, marked by tildes: $\beta$ together with this view is $\delta$-close to $\beta$ together with a sample of $`P_{\beta}`$, where $P_0$ is the distribution of $`(j,\tilde{C}_j,\tilde{m}_j,\tilde{\sigma})`$ and $P_1$ is that of $`(j,\tilde{C}_j,\tilde{m}^{*},\tilde{\sigma})`$. Given $`(j,\tilde{C}_j)`$, the second is the product of the marginals of the first, so

```math
\mathrm{KL}(P_0\Vert P_1)=\frac{1}{k}\sum_jI(\tilde{\sigma};\tilde{m}_j\mid\tilde{C}_j)\le\frac{S}{k}.
```

Since $\beta$ is uniform, its bias given the sample is $\mathrm{TV}(P_0,P_1)$, which is at most $q$ by Lemma 2.

Now run $n$ copies and take the exclusive-or of the keys. A hybrid replaces the copies one at a time, with the others fixed as advice, at cost $n\delta$. Biases then multiply as in Lemma 3. If $S/k=O(\log\lambda)$, then $q\le 1-2^{-S/k-1}=1-1/\mathrm{poly}$, and polynomially many copies suffice.

(b) Fix $j$. In Lemma 4, let $B_1$ run $\mathsf{Init}$, the cover slots before $j$, $\mathsf{Pub}$ and $\mathsf{Tx}$, and output $(C_j,m_j,L_0)$. Let $B_2=\mathsf{Acc}$. The test reads $(O,C_j,m_j,\sigma)$. It computes $L_0$, runs the learner, draws $W'\sim\mu_e$, and outputs $\mathsf{Acc}^{W'\triangleright O}(K(W'),C_j,\sigma)$, where $K(W')$ is the secret in the view $W'$. If it meets a view that $B_1$ cannot produce, it outputs 0.

We wrap the test in two distinguishers on $(C,m)$, each with at most $Q$ queries. $D_1$ computes $\sigma=\mathsf{State}^O(C,m)$ and runs the test. $D_2$ draws a fresh cover continuation of $C_j$ for slots $j,\ldots,k$, computes its state $\sigma^{\circ}$, and runs the test on $(m_j,\sigma^{\circ})$.

In world $j$, $D_1$ is the fake run in which $\mathsf{Al}$ continues the ledger after $m_j$. The matching real run is a replay, so $D_1$ passes with probability at most $\eta+\xi$. In the same world, $D_2$ is the fake run in which $\mathsf{Al}$ ignores $m_j$. In the matching real run, $(O,C_j,K,\sigma^{\circ})$ is distributed as in world 0, so $D_2$ passes with probability at least $1-\varepsilon-\xi$.

Move both to world 0, at cost $\delta(Q)$. There $D_1$ runs the test on the joint distribution of $(O,C_j,m_j,\sigma)$. Since $\mathsf{Sim}$ keeps no state, given $(O,C_j)$ the state $\sigma^{\circ}$ is distributed as $\sigma$ and is independent of $m_j$, so $D_2$ runs the test on the product distribution. Lemma 1 then bounds $I_0(\sigma;m_j\mid O,C_j)$ from below, and these terms sum to $I_0(\sigma;m\mid O,C)\le S$. ∎

Part (b) asks for the errors in the cover worlds, which we can get from the real ones. A party that holds $K$ and runs $\mathsf{State}$ and $\mathsf{Acc}$ is a distinguisher, so the errors grow by at most its advantage against the other owners' privacy.

Part (a) is informative only for a note that the wallet made for itself, such as change, in a scheme taken without its encrypted memos, which the game allows if $\mathsf{State}$ does not read them. Delivering a note on chain already contains key agreement, and a delivery off chain is not part of $C$. In part (b) the distinguisher has unlimited computation, so it could decrypt a memo sent to an address in $C$ and tell it from a uniform string. Where $C$ holds such addresses and $\mathsf{Sim}$ outputs uniform strings, part (b) too is informative only without the memos.

### Ways around the bound

The state $\sigma$ includes archives, so the bound lets validators forget, provided that someone else remembers. Wallets that keep listening lie outside the game, as do notes that expire. So do exhausted buckets, which [Chow et al.](https://eprint.iacr.org/2023/743) and [Cachin and Wicht](https://eprint.iacr.org/2025/1124) prune, and ledgers that show which account acts, such as that of [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987).

## C. Blind upkeep

This section makes the example of Bob's 1,000 notes precise. A wallet gives a server a *token* for one of its notes and goes away. The server follows the chain, and when the wallet returns they run a *closing* protocol, after which the wallet tries to spend.

### The upkeep game

One party creates $A\ge 2$ notes, a context $C$, and spends $`\mathsf{tx}_1,\ldots,\mathsf{tx}_A`$ of those notes, any subset of which can be mined. For an index $j$ it makes a token $\tau_j$, of any size, without interaction. The server is shown $`m^{(j)}=(C,\mathsf{tx}_1,\ldots,\mathsf{tx}_A,\tau_j)`$. Let $W$ be the creating party's view, including $j$.

Independent bits $b_a$, with $\Pr[b_a=1]=p\le 1/2$, say which spends are mined. The server and ledger compute a state $\sigma=\mathsf{Upd}(m^{(j)},b)$ of $S$ bits. It contains everything that depends on $b$ and that the closing protocol for $\tau_j$ can use: evidence kept for this token, shared state and anchors. $\mathsf{Close}(W,\sigma)$ runs both sides of the closing protocol and an attempt to spend note $j$, and outputs 1 if the attempt is rejected.

- **Correctness:** $\Pr[\mathsf{Close}\ne b_j]\le\varepsilon$ for uniform $j$.
- **Blindness:** for a uniform pair of distinct indices, $(i_0,i_1,m^{(i_0)})$ and $(i_0,i_1,m^{(i_1)})$ are $\delta$-close.

For a token that the wallet makes alone, two natural wishes are enough to put a scheme in this game. The token is *open-ended* if $\mathsf{Upd}$ is correct, with error $\varepsilon$, for every later epoch with no further message from the wallet. A scheme is *spend-unlinkable* if, for a uniform pair of distinct indices $(i_0,i_1)$, a server that holds this pair, $C$, the $A$ spends, $`\tau_{i_c}`$ and any later messages from the wallet has views for $c=0$ and $c=1$ that are $\delta$-close.

**Theorem 7 (blind upkeep).**

(a) An open-ended, spend-unlinkable scheme, whose token the wallet makes alone, is correct and blind for spends in every epoch.

(b) *Standard model.* If a scheme is correct and blind and $\zeta=h(p)-S/(A-1)>0$, there is a $(\delta,1-2h^{-1}(\zeta),\varepsilon)$-transfer. So negligible $\delta$ and $\varepsilon$, with $\zeta\ge 1/\mathrm{poly}$, give oblivious transfer and key agreement.

(c) *Oracle model.* Let a scheme be correct and blind, and let $q_1$, $q_A$ and $q_2$ bound the queries of the creating party, $\mathsf{Upd}$ and $\mathsf{Close}$. With $N$ and $\xi$ from Lemma 4,

```math
S\ge(A-1)\big(h(p)-\bar{h}(\varepsilon+\xi+\delta(N))\big).
```

Moreover, from correctness alone, for every $`0<\nu<p`$ a server with $N$ queries can output a list of at most $S/(h(p)-h(\nu))$ indices that contains $j$ with probability at least $1-(\varepsilon+\xi)/\nu$.

The last claim shows what a short state gives away when only a random oracle is used. For $p=1/2$ and small errors, a server with unlimited computation and $N$ queries can narrow the watched note down to about $S$ candidates.

*Proof.* (a) The server may ignore every later message from the wallet, including one that closes the token, and keep running $\mathsf{Upd}$. Correctness is then the definition of open-ended, and the view in the blindness game is a function of the view in the unlinkability game.

(b) Bob draws $(i_0,i_1)$, sets $j=i_c$ and $`i'=i_{1-c}`$, and sends $m^{(j)}$. Alice draws $b$ and sends $\sigma$. Only then does Bob send $(i_0,i_1)$. Alice outputs $`x_0=b_{i_0}`$ and $`x_1=b_{i_1}`$, and Bob outputs $\mathsf{Close}(W,\sigma)$. The error is at most $\varepsilon$, and Alice's view is an efficient function of the view in the blindness game.

It remains to show that Bob is unsure of $`b_{i'}`$. The bits $b_a$ with $a\ne j$ are independent given $(W,b_j)$, so $`\sum_{a\ne j}I(b_a;\sigma\mid W,b_j)\le S`$. Given $j$, the index $i'$ is uniform among the others and independent of $(W,b,\sigma)$. So $`H(b_{i'}\mid W,\sigma,b_j,i')\ge\zeta`$. By Fano's inequality the best guess errs with probability at least $h^{-1}(\zeta)$, and the bias is at most $1-2h^{-1}(\zeta)$. Since $h(s)\le 2\sqrt{s}$, we have $h^{-1}(\zeta)\ge\zeta^2/4$, and Lemma 3 finishes the proof.

(c) The server will use a stand-in for each of the $A$ notes in turn, to read that note's bit from $\sigma$. This works for the watched note by correctness, and then for a random other note by blindness.

Apply Lemma 4 with $L_0$ empty, $\mathsf{Al}=\mathsf{Upd}$, whose randomness includes $b$, and $B_2=\mathsf{Close}$. Fix $e$. For an index $a$, the decoder $\Delta_a$ draws $W'$ from $\mu_e$ conditioned on its index $j(W')$ being $a$, and outputs $\mathsf{Close}^{W'\triangleright O}(W',\sigma)$. If the condition has probability zero, it outputs a uniform bit. Let $`\mathrm{err}_a(e)=\Pr[\Delta_a\ne b_a\mid e]`$, a number that can be computed from $e$ with no query. The decoder reads $(O,e,\sigma)$, and $b$ is independent of $(O,e)$. So at this $e$,

```math
I(b_a;\sigma\mid O,e)\ge h(p)-\bar{h}(\mathrm{err}_a(e)),
```

and the left sides sum to at most $S$ over any set of indices.

In the fake run, $W'$ is independent of $(O,b,\sigma)$ given $e$, and $(e,j(W'))$ is distributed as $(e,j)$. So $`\mathrm{E}\,\mathrm{err}_j(e)=\Pr_{\mathrm{fake}}[o'\ne b_{j(W')}]\le\varepsilon+\xi`$. Now take the distinguisher that runs the learner and outputs 1 with probability $`\mathrm{err}_{i_0}(e)`$. Blindness against it gives $`\mathrm{E}\,\mathrm{err}_{i'}(e)\le\varepsilon+\xi+\delta(N)`$ for a uniform $i'\ne j$. To get the bound on $S$, sum over $a\ne j$, take expectations and use the concavity of $\bar{h}$.

For the last claim, output $`\{a:\mathrm{err}_a(e)\le\nu\}`$. Each member contributes at least $h(p)-h(\nu)$ to the sum, and Markov's inequality bounds $`\Pr[\mathrm{err}_j(e)>\nu]`$. ∎

### Where the bound applies

The bound is at most one bit per candidate note. So it constrains only servers that prune, or evidence that is fixed without a query from the returning wallet. Theorem 8(d) covers the remaining case, a query to a full archive. As a bound on size it adds nothing when Theorem 5 or 6(b) already gives 40 bits per mined spend for the same $\sigma$, unless spends are extremely rare: since $h(p)\le p\log(e/p)$, the expected $40pA$ bits are at least $Ah(p)$ for all $p\ge e/2^{40}$, which is $2^{-38.56}$.

Two hash-based designs with an archive avoid both Theorem 7 and Theorem 8(d). One gives each note a single, static nullifier and checks exclusion in the clear at the time of the spend (compare [static nullifiers with exclusion proved by anyone](../sets/static-nullifier-exclusion.md)). The other delegates only closed epochs, so that the server never sees a spend that it could match. Tachyon's sync service need not be blind inside the range it was given, so that range also lies outside the game.

## D. Hiding a fetch from the server and the senders

A spend is either mined or not, so Theorem 7 gets at most one bit from each note. From a first fetch, the same kind of argument gets far more. A slot in the ledger could have held any of a great many notes, and a fetch tells whether it holds the right one.

Let Alice hold 1,000 random bytes. Bob prepares 256 alternative notes for each of 1,000 slots, and Alice fills slot $a$ with the alternative that her byte $a$ names. Bob picks a random slot $j$, guesses its byte, and tries a first fetch for the note that he guessed. Usually that note is absent, and they start again with fresh bytes and notes. But about one time in 256 the fetch accepts. Then Bob knows byte $j$, and because the fetch is hidden, Alice does not know $j$. If he downloaded only 500 bytes, he cannot know all of the other 999, and we have oblivious transfer again.

More alternatives push the bound higher, for as long as a lucky guess is much likelier than a false acceptance and the reduction can afford the work.

### The inclusion game

There are $A\ge 2$ slots, each with $k=2^{\kappa}$ alternatives.

1. A *preparation phase* between a client side and a server side gives public entries $x[a,v]$ and client secrets $s[a,v]$, for every slot $a\in[A]$ and alternative $`v\in\{0,1\}^{\kappa}`$. It may be interactive and of any length, so it includes any preprocessing that is done before the notes arrive.
2. A uniform $`b\in(\{0,1\}^{\kappa})^A`$ is drawn. The ledger holds $x[a,b_a]$ for all $a$, in any format, along with any entries of the server's own.
3. For a uniform slot $j$ and an alternative $v$, the client program runs on $(j,v,s[j,v])$ with the server, for any number of rounds. At the end, either side computes a bit $\mathsf{acc}$.

The *download* $Y$ is everything that the client receives after $b$ is drawn, including anchors, beacons and hints. It has $D$ bits. We require three things.

- **Completeness:** $\Pr[\mathsf{acc}=1\mid v=b_j]\ge 1-\gamma\ge 1/2$.
- **Soundness:** $\Pr[\mathsf{acc}=1\mid v\ne b_j]\le\varepsilon$ for uniform $v$. This is asked only of the honest client program.
- **Privacy:** for a uniform pair of distinct slots $(i_0,i_1)$ and $v=b_j$, the server's views for $j=i_0$ and $j=i_1$ are $\delta$-close. A view consists of all entries, $b$, the server's randomness, the transcript and $(i_0,i_1)$.

Think of each slot as a payment to a different recipient. The server is told which entry is whose, so learning $j$ would name the wallet. That is how the game expresses collusion with the senders.

The game may look more demanding than the usual ones, which have just $A$ notes. But if notes are independent draws $(x,s)\gets\mathsf{Gen}$, the usual games give this one for every $k$, with the same $\gamma$, $\varepsilon$ and $\delta$. The $A(k-1)$ unused notes are independent of the rest, so the distinguisher can sample them itself.

**Theorem 8 (hidden retrieval).** Put $\varepsilon'=k\varepsilon/(1-\gamma)$, $\delta_1=\delta+2(\varepsilon'+\gamma)$ and $\zeta=\kappa-(D+\kappa+1)/(A-1)$. In (a), (b) and (d), let the scheme be complete, sound and private.

(a) *Standard model.* If $\zeta>0$, then for every $t$ there is a $(\delta_1,q,\varepsilon')$-transfer that uses $t$ sessions, with

```math
q=1-\frac{1}{2}\Big(\frac{\zeta}{\kappa+2}\Big)^2+e^{-t/(2k)}.
```

So with independent notes, negligible $\gamma,\varepsilon,\delta$ and $A\ge 3$, any $D=O(A\log\lambda)$ gives oblivious transfer.

(b) *Oracle model.* Let $n_S$ and $n_C$ bound all queries of the server side and the client side. For $`0<\tau<1-\varepsilon`$, put $`Q=400\,n_Sn_C/\tau^2`$, plus $n_C$ if the distinguisher samples unused notes, and put $\varepsilon''=\varepsilon'+k\tau/(1-\gamma)+\delta_1(Q)$. If $\varepsilon''\le 1/2$, then

```math
D+\kappa+1\ge(A-1)\big((1-\varepsilon'')\kappa-h(\varepsilon'')\big).
```

(c) *One download for all notes, in any model.* Let $Z$ be the oracle and all public randomness, let $(x_a,s_a)\gets\mathsf{Gen}^Z$ be independent for $a\in[A]$, and let $Y$ have $D$ bits. Let acceptance be $\mathsf{Acc}^Z(a,s,Y)$, a function of the note and the download alone, so that the anchor is inside $Y$. If each $s_a$ is accepted with probability at least $1-\gamma$, and a fresh note in its place with probability at most $`\varepsilon<1-\gamma`$, then

```math
D\ge A\,d(1-\gamma\Vert\varepsilon)\ge A\Big((1-\gamma)\log\frac{1}{\varepsilon}-h(\gamma)\Big).
```

(d) *Exclusion from a full archive.* Change the game as follows. Let $k=2$, and let the entries be spends of $2A$ notes. The ledger mines $x[a,1-b_a]$ for all $a$ and keeps everything, and $\mathsf{acc}=1$ means "unspent". So $\gamma$ bounds burns, $\varepsilon$ bounds replays, and privacy says that a server that is shown all $2A$ spends cannot match the session to one. Then the transfer of (a) and the bound of (b) hold with $\kappa=1$. With negligible errors, $D+2\le(A-1)(1-1/\mathrm{poly})$ gives oblivious transfer. In the oracle model, $D+2\ge(A-1)(1-\varepsilon''-h(\varepsilon''))$ if $\varepsilon''\le 1/2$.

The quantity $\zeta$ measures Bob's doubt. It is the $\kappa$ bits that choose a slot's note, less roughly that slot's share of the download. Part (c) is the membership-filter bound of Carter et al. again, this time for the notes.

*Proof.* We first analyze *one try*, in which Bob plays the client side and Alice the server side. Bob draws $(i_0,i_1)$ and a uniform $v$, and sets $j=i_c$ and $`i'=i_{1-c}`$. Alice draws $b$. They run the session and announce $\mathsf{acc}$. The pair $(j,i')$ is uniform for either $c$, and the session does not use $i'$.

Let $M$ be the event $v=b_j$, which has probability $1/k$. Let $\alpha_0=\Pr[\mathsf{acc}=1]\ge(1-\gamma)/k\ge 1/(2k)$. Write $P'$ for the distribution given $\mathsf{acc}=1$, and $H'$ for entropy under it. Three facts hold for an accepted try.

(i) *Bob's guess is rarely wrong:* $P'[\neg M]\le\varepsilon/\alpha_0\le\varepsilon'$.

(ii) *Alice learns little about his choice:* under $P'$, her views together with $(i_0,i_1)$ are $\delta_1$-close for $c=0$ and $c=1$. Indeed, $P'$ is within $\varepsilon'$ of the distribution given $M$ and $\mathsf{acc}=1$. That is within $\gamma$ of the distribution given $M$, which is the privacy game. The announced bit is constant under $P'$.

(iii) *Bob is unsure of the other slot.* Let $R$ consist of the oracle (if any), Bob's randomness except $i'$, and what he received in the preparation phase. Then $`H'(b_{i'}\mid R,Y,b_j,i')\ge\zeta`$. Before conditioning, $b$ is uniform and independent of $R$. Conditioning on an event of probability $\alpha_0$ multiplies densities by at most $1/\alpha_0$, so

```math
\kappa+1\ge\log\frac{1}{\alpha_0}\ge\mathrm{KL}(P'_{b,R}\Vert P_{b,R})\ge A\kappa-H'(b\mid R).
```

Hence $H'(b\mid R,Y,b_j)\ge(A-1)\kappa-D-\kappa-1$. Subadditivity over $a\ne j$ and the independence of $i'$ give the claim.

(a) The parties repeat tries with fresh randomness until $\mathsf{acc}=1$, at most $t$ times. If all fail, which has probability at most $e^{-t/(2k)}$, both output zeros. Failed tries are independent of $c$ and of the successful try. After a success, Bob sends $(i_0,i_1)$ and Alice sends a uniform $`u\in\{0,1\}^{\kappa}`$. The outputs are inner products modulo 2: $`x_0=\langle u,b_{i_0}\rangle`$, $`x_1=\langle u,b_{i_1}\rangle`$ and $y=\langle u,v\rangle$. Facts (i) and (ii) give $\varepsilon'$ and $\delta_1$.

For the bias, let $V=(R,Y,b_j,i')$ in the successful try. With $u$ it determines $x_c$ and Bob's view of that try. His view of the failed tries is independent of $(b,V,u)$, and the case that all fail adds at most $e^{-t/(2k)}$. Let $\pi_V$ be the distribution of $`b_{i'}`$ given $V$, so that his best guess of $`b_{i'}`$ errs with probability $\bar{s}=1-\mathrm{E}\max\pi_V$. Fact (iii) and Fano's inequality give $\zeta\le h(\bar{s})+\bar{s}\kappa\le(\kappa+2)\sqrt{\bar{s}}$. Parseval's identity gives

```math
\mathrm{E}_u\Big(\sum_x\pi_V(x)(-1)^{\langle u,x\rangle}\Big)^2=\sum_x\pi_V(x)^2\le\max\pi_V.
```

So by Jensen's inequality the bias is at most $\sqrt{1-\bar{s}}\le 1-\bar{s}/2$.

For the last claim, take $\kappa=\lceil(D+A)/(A-2)\rceil=O(\log\lambda)$, so that $\zeta\ge 1$ and $k$ is polynomial. Take $t=\lambda k$ and use Lemma 3.

(b) One try makes a key agreement. Bob sets $c=0$, and announces $i_0$ at the end. If $\mathsf{acc}=1$, Alice outputs $`b_{i_0}`$ and Bob outputs $v$, and otherwise both output $\bot$. They agree with probability at least $1-\varepsilon$. So the eavesdropper of the Barak–Mahmoody theorem misses Alice's output with probability at most $\varepsilon+\tau$, and at most $(\varepsilon+\tau)/\alpha_0$ under $P'$.

Alice can run this eavesdropper, capped at its query bound, and test its guess of $`b_{i_0}`$. So by (ii), it misses with probability at most $\varepsilon''$ when $c=1$. But there $i_0=i'$, and the guess is a function of $(R,Y,i')$, because Bob's messages are functions of $(R,Y)$. Fano's inequality and (iii) give $\zeta\le h(\varepsilon'')+\varepsilon''\kappa$.

(c) Given $Z$ the secrets are independent, so $D\ge\sum_aI(s_a;Y\mid Z)$. Under the product distribution given $Z$, $s_a$ is a fresh note. Apply Lemma 1, reversed, to the test $\mathsf{Acc}$.

(d) The note $(j,v)$ is unspent exactly when $v=b_j$, so the three requirements read as before. Facts (i) to (iii) use only these requirements, the independence of $b$ from the preparation, and the size of $Y$. They do not depend on how the ledger is computed from the entries and $b$. For oblivious transfer, $\zeta\ge 1/\mathrm{poly}$, so $t=\lambda$ makes $q\le 1-1/\mathrm{poly}$ and Lemma 3 applies. ∎

### The gap between (b) and (c)

Part (c) does not use privacy, and so it needs its hypothesis on acceptance. If the wallet simply sends its entry and the server checks its own list, then $D=0$. That protocol is not private, but a private one can also gain something from a verifier that holds more than $Y$.

Let the ledger hold the entries $x_1,\ldots,x_A$, and cut the oracle's output to $\log(1/\varepsilon)$ bits. The server sends the differences $Y_a=O(x_a)\oplus O(x_1)$, leaving out $Y_1=0$. A wallet that expects the entry $x$ in slot $j$ answers $O(x)\oplus Y_j$, and the server accepts if this is $O(x_1)$. An absent note passes with probability $\varepsilon$. Every note that is present passes with the same answer, so privacy in the inclusion game is perfect. The download has $(A-1)\log(1/\varepsilon)$ bits, one note's worth below the bound of (c).

For protocols whose verifier holds more than $Y$, and for those whose download depends on the wallet's query, we have only (a) and (b). Whether a private one that uses only a random oracle can beat the bound of (c) by noticeably more than one note's worth is an open problem.

### Ways around the bound

The $D$ bits are paid once per wallet and set of entries. A wallet that streams the entries can keep a hint that serves many later queries, as in the retrieval with preprocessing that [Ishai, Shi and Wichs](https://eprint.iacr.org/2024/976) and [Hoover, Persiano and Yeo](https://eprint.iacr.org/2026/1384) study. A scheme can also change the setting.

- **Reserved slots.** If recipients reserve their slots beforehand, the game applies only for $k$ up to the number of alternatives that a paid slot still admits. The bound then falls to about $\log k$ bits per slot.
- **Pushed witnesses.** The sender knows whom it paid, and can send them the path. The barrier then applies to a wallet that recovers from its seed, or whose sender withholds the path.
- **Shuffling.** The theorem does not apply if messages are shuffled among honest clients. In that model, [Ishai, Kushilevitz, Ostrovsky and Sahai](https://eprint.iacr.org/2006/084) obtain key agreement with no computational assumption.
- **Non-colluding servers.** The game has a single server side, so it says nothing about servers that keep their views apart.

## E. Proofs that are only checked

A proof about a hash uses the hash's circuit, and so a ledger with such proofs seems to leave the oracle model. Could recursive proofs get around the bounds in bits?

If proofs are only made, checked and recursed on, the bounds survive with a small loss. Everyone in our games follows the protocol, and to an honest program a proof says only that a certain statement was checked. A short fingerprint of the statement can say the same, and needs no circuit. So we replace every proof by a fingerprint, and apply the barriers to what is left.

Let a scheme call two more procedures, which may depend on the hash function in any way. $`\mathsf{Prove}(x,w,(x_i,\pi_i)_i)`$ proves a statement $x$ from a witness $w$ and earlier proved statements, and $\mathsf{Verify}(x,\pi)$ checks a proof. Statements are encoded as distinct strings of one length, and $x(\pi)$ is the statement for which $\pi$ was made. For a fingerprint length $n$, the use of proofs is *opaque* if the following hold in every experiment of the game.

- **(V1)** Every proof is an output of $\mathsf{Prove}$. Honest programs only store, copy, send or delete a proof, test it for $\bot$, or pass it to the two procedures. In the encodings that define $S$ and $D$, each proof has its own field of at least $n+1$ bits.
- **(V2)** The caller of $\mathsf{Prove}$ first evaluates the proved predicate on $`(x,w,(x_i)_i)`$ and runs $\mathsf{Verify}(x_i,\pi_i)$. The result is $\bot$ exactly when one of these checks fails.
- **(V3)** There are at most $V$ calls of $\mathsf{Verify}$. With probability at least $1-\nu$, every call $\mathsf{Verify}(x',\pi)$ accepts exactly when $\pi\ne\bot$ and $x'=x(\pi)$.

The *stripped scheme* begins by publishing a uniform linear map $u$ over $\mathrm{GF}(2)$, from statements to $n$ bits. Its $\mathsf{Prove}$ returns the fingerprint $u(x)$ in place of a proof, and its $\mathsf{Verify}(x',\pi)$ accepts when $\pi=u(x')$. For a view of the real scheme, let $g(\text{view})$ replace each proof $\pi\ne\bot$ by $u(x(\pi))$, drop the internal randomness of the two procedures, and append $u$.

**Lemma 9 (stripping proofs).** Let the use of proofs be opaque, and put $\nu'=\nu+V2^{-n}$. The stripped scheme has the same $S$ and $D$, and it calls the hash function only where the honest programs and the predicates do. Each acceptance probability changes by at most $\nu'$. Each stripped view is within $\nu'$ of $g(\text{real view})$, jointly with the oracle. If the statements of all proofs in a view can be computed from it with $q_V$ queries, then two real views that are $\delta(Q+q_V)$-close give stripped views that are $(\delta(Q+q_V)+2\nu')$-close against $Q$ queries.

*Proof.* Run both schemes on the same hash function and randomness. Call the real run *bad* if the event in (V3) fails, or if some call has $x'\ne x(\pi)$ and $u(x')=u(x(\pi))$. The real run does not read $u$, so the second event has probability at most $V2^{-n}$.

If the run is not bad, then by induction on the steps the stripped state is the image of the real state under $g$. A step allowed by (V1) preserves this. A call of $\mathsf{Verify}$ gives the same verdict in both runs. A call of $\mathsf{Prove}$ sees the same data and verdicts, so by (V2) both return $\bot$ or neither does. Fingerprints and $\bot$ fit in the fields for proofs. For the last claim, the distinguisher draws $u$ and computes $g$. ∎

So Theorems 6, 7 and 8 apply to the stripped scheme, with $u$ in $C$ or in the preparation phase, and with the hashes of each predicate counted as queries of its prover. They need privacy only of $g(\text{view})$. In Theorem 6 the cover sampler computes $u(x)$ itself. The lemma carries over the errors of the real worlds, and the remark after that theorem moves them to the cover worlds.

Condition (V3) is a hypothesis on the concrete proof system. The lemma does not cover proving that is split between parties, garbled hash gates, or ledger values that are computed from the bytes of proofs.

## F. Path refresh

In a tree that fills from left to right, a Merkle path changes in a simple way. The siblings to the left of a leaf are fixed from the start, and a sibling to its right is fixed once all of its leaves exist. So a returning wallet needs only the siblings that were unfinished at its last visit. Each of these lies on or beside the path of the leaf that was then the newest. That one *last-leaf path* therefore refreshes all of the wallet's paths, but asking for it tells the server when the wallet last came.

To hide that too, every wallet should download the same thing. If a leaf was already old at the last visit, its small siblings were finished, and only large ones can be missing. So the common download can be fine near the present and coarser further back. Here is such a *skyline*, which covers blocks 0 to 21 with eight tree nodes.

```
level 3  [     0-7      ]
level 2                  [  8-11  ][ 12-15  ]
level 1                                      [16-17]
level 0                                             [18][19][20][21]
```

A wallet that took the path of block 16 just after block 17 arrived now needs the nodes for blocks 18–19 and 20–23. It computes both from the skyline, since leaves 22 and up are still empty. Had it left one block earlier, it would also need leaf 17, which has by now disappeared into the node 16–17. The older a note is at one visit, the longer the absence that we can guarantee.

### The tree and its skyline

The tree has $T=2^{\Lambda}$ leaves, one for each block. Time counts final blocks only: at time $t\le T$, blocks $0,\ldots,t-1$ exist and are never reorganized. Node $(l,i)$, at level $l$, covers the blocks $[i2^l,(i+1)2^l)$. At time $t$, leaf $(0,i)$ holds the root of block $i$ if $`i<t`$, and otherwise a constant with no known opening as a block root. Every other node holds the hash $G$ of its children's values.

A node is *complete* if $(i+1)2^l\le t$, after which its value never changes. It is *empty* if $i2^l\ge t$, and its value is then a public constant of its level. The header at time $t$ holds the value of the root $(\Lambda,0)$, which is the anchor.

Choose a power of two $\rho=2w\le T$. The skyline will have about $\rho$ leaves, then about $w$ nodes on each higher level until it reaches block 0. The picture has $\rho=4$. Level $l$ has $n_l$ complete nodes, and the skyline's part of it starts at an even index $a_l$, which is block $B_l$:

```math
n_l=\lfloor t/2^l\rfloor,\qquad a_l=2\max(0,\lceil n_l/2\rceil-w),\qquad B_l=a_l2^l,\qquad B_{-1}=t.
```

The *skyline* at time $t$ is the list of values of the nodes $(l,i)$ with $`B_l\le i2^l<B_{l-1}`$. The wallet takes $t$ and the anchor from an authentic header, downloads the whole list, recomputes the anchor from all of it, and aborts on a mismatch. It then replaces the siblings on its path that were not complete at its last visit.

It matters that the wallet checks the whole list. If it checked only what it needed, a server could corrupt one node and learn from an abort that the wallet uses it. This is also why each level starts at an even index. A plain list of the last $\rho$ complete nodes of each level can hold a node that the computation of the root does not check.

**Theorem 10 (skyline).**

(a) The skyline's nodes are complete and partition $[0,t)$, and there are at most $\rho+w\log(T/\rho)$ of them.

(b) The root, and every node $(l,i)$ with $i\ge a_l$, can be computed from them.

(c) A wallet that holds the path of block $p$ at time $t_0=p+\alpha$, at age $\alpha\ge 1$, can compute its path from the skyline at every time $t$ with $0\le t-t_0\le(\rho-1)(\alpha+1)/2$.

(d) Given $t$, the request and the decision to abort depend neither on the wallet's notes nor on $t_0$. If the wallet accepts a list other than the true one, the two lists give a collision of $G$.

(e) If $1\le t-p\le\rho-1$, the whole path of block $p$ can be computed from the skyline alone. If $t-p\ge\rho+1$, its level-0 sibling lies strictly inside a higher node of the skyline.

(f) If $t-t_0\le(\rho-1)2^l$, every level-$`l`$ node that was not complete at $t_0$ can be computed from the skyline at $t$.

*Proof.* (a) Let $\phi_l=n_l\bmod 2$, so that $`\lceil n_l/2\rceil=n_{l+1}+\phi_l`$ and $2\lceil n_l/2\rceil=n_l+\phi_l$. Each $B_l$ is a multiple of $2^{l+1}$, so level $l$ contributes $`c_l=(B_{l-1}-B_l)/2^l`$ nodes. Let $l_0$ be the first level with $n_l\le\rho$. Then $a_l=0$ exactly for $l\ge l_0$, and $l_0\le\log(T/\rho)$. If $l_0=0$, there are $t\le\rho$ nodes. Otherwise $c_0=\rho-\phi_0$, and for $`0<l<l_0`$,

```math
c_l=(n_l+\phi_{l-1}-w)-(n_l+\phi_l-\rho)=w+\phi_{l-1}-\phi_l\ge 0.
```

Also $`0<c_{l_0}=n_{l_0}+\phi_{l_0-1}-w\le w+\phi_{l_0-1}`$. So $`t=B_{-1}\ge B_0\ge\cdots\ge B_{l_0}=0`$, which gives the partition and completeness. The sum of the $c_l$ telescopes to at most $\rho+wl_0$.

(b) Skyline nodes above level $l$ lie in $[0,B_l)$, which node $(l,i)$ avoids. So each skyline node that meets $(l,i)$ has level at most $l$ and lies inside it, and these nodes cover its existing blocks. A node with this property is a skyline node, or is empty, or has two children with the property. By induction on the level it can be computed. The root qualifies because $`a_{\Lambda}=0`$.

(c) Siblings to the left of $p$ are complete at $t_0$, and complete siblings keep their values. So let $(l,i)$ be a right sibling that is not complete at $t_0$. Then $i$ is odd, $(i-1)2^l\le p$ and $(i+1)2^l\ge t_0+1$, so the sibling is large: $2^l\ge(\alpha+1)/2$. Hence $`t\le t_0+(\rho-1)2^l<(i+\rho)2^l`$, and $n_l\le i-1+\rho$. The right side is even, so $2\lceil n_l/2\rceil\le i-1+\rho$ and $a_l\le i-1$. Apply (b).

(d) The request is $t$, and the check reads only the list and the header. The shape of the list is fixed by $t$, and every listed node is an input to the computation of the root. If two lists differ and give one root, go up from a node where they differ to the first node where they agree. Its two inputs collide.

(e) and (f) If $t\le y+(\rho-1)2^l$, then $n_l\le\lfloor y/2^l\rfloor+\rho-1$, so $a_l\le\max(0,n_l+1-\rho)\le\lfloor y/2^l\rfloor$. A node that is not complete at $t_0$ has $i\ge\lfloor t_0/2^l\rfloor$, so $y=t_0$ gives (f), by (b). With $y=p$ and $t-p\le\rho-1$, the inequality holds for every $l$. Since $a_l$ is even, it is then at most the index of $p$'s ancestor and at most that of the ancestor's sibling. Finally, if $t\ge p+\rho+1$, then $a_0\ge t-\rho>p$. Since $a_0$ is even, both $p$ and its sibling lie below $B_0$. ∎

A wallet that is willing to show $t_0$ can stay away for as long as it likes. The last-leaf path is the consistency proof of a transparency log, as in [Dowling, Günther, Herath and Stebila](https://eprint.iacr.org/2016/452) and [Hu et al](https://eprint.iacr.org/2021/453).

**Proposition 11 (last-leaf path).** Let a wallet that holds paths at time $t_0$ request $(t_0,t)$, and receive leaf $x=t_0-1$ and its $\Lambda$ siblings at time $t$. It recomputes the anchor and aborts on a mismatch. For every $t\ge t_0$, this updates every path that it holds. The request and the decision to abort depend on the wallet only through $(t_0,t)$, and a false list that is accepted gives a collision of $G$.

*Proof.* Let $(l,i)$ be a sibling on the path of $p\le x$ that is not complete at $t_0$. As in Theorem 10(c), $i$ is odd and $`(i-1)2^l\le p\le x<(i+1)2^l`$. So $(l,i)$ is either the level-$`l`$ ancestor of $x$, which is recomputed, or that ancestor's sibling, which is downloaded. All $\Lambda+1$ values enter the root, so the argument of Theorem 10(d) applies. ∎

### What stays visible

By hiding $t_0$, the skyline keeps a request from linking two visits. That helps only if the search for incoming payments, the upkeep of exclusion and the network layer hide $t_0$ too. The times of the visits remain visible, so they must follow a schedule that ignores the ages of notes. A wallet that falls back on the last-leaf path only when it is outside the range of Theorem 10(c) reveals $t_0$, and also that it holds a note whose age $\alpha$ at $t_0$ had $`\alpha+1<2(t-t_0)/(\rho-1)`$.

A note may arrive during a long absence, and be too old for Theorem 10(e) when the wallet returns. Its first path can then be computed from the last-leaf path and all block roots since $t_0$, but that request names $t_0$ again.

Neither method covers the path inside the block or forked headers. Both refresh a witness before proving, and neither *lifts* a finished proof to a newer anchor. In Tachyon [anyone can lift a proof](../../goals.md#r26), without the wallet.

## G. The fold lookup

The top of a Merkle tree is small enough for everyone to store. If the $2^m$ nodes of one level form a public table, a spender can stop hashing its hidden path at that level, and show that the node reached is somewhere in the table. The *fold lookup* does this with one field element per skipped level for each input, and one more for the whole spend.

In each round the prover pairs up the table's entries, and names the slope $\Delta$ of the line through the pair that holds its hidden entry. A random point $r$ then *folds* the table to half its size, replacing every pair by the value of its line at $r$. An honest prover's hidden value moves along its line to an entry of the folded table, and a wrong value almost surely stays wrong. After $m$ folds a single entry is left, which anyone can compute. The slopes would give away which pairs the prover used, so it sends each under a one-time pad to which it has committed.

### The protocol

Let $F$ be a finite field in which two elements can hold a digest. So the public table has two components $`T_0,T_1:\{0,1\}^m\to F`$, which encode one digest per entry injectively. The multilinear extension of $f$ is $`\tilde{f}(r)=\sum_xf(x)\,\mathrm{eq}(r,x)`$, where $\mathrm{eq}(r,x)=\prod_i(r_ix_i+(1-r_i)(1-x_i))$.

We model the spend's proof as an *ideal commit-and-prove system*. It stores a witness before any challenge, and later tells the verifier only whether a stated predicate holds on it. For each input of the spend, the witness holds a value $R=(R_0,R_1)\in F^2$, an index $z\in F^m$, fresh uniform pads $p_1,\ldots,p_m$ and an element $\varsigma$. The predicate includes $`z_i\in\{0,1\}`$ and $\varsigma=\sum_iz_ip_i$. The goal is to show that $R=T(z)$, where $T(z)=(T_0(z),T_1(z))$.

The prover first checks the whole table against the header, and aborts on a mismatch. Write $`z_{>i}`$ for the bits of $z$ after $z_i$.

1. The verifier sends a challenge $\beta$. Put $f_0=T_0+\beta T_1$.
2. For $i=1,\ldots,m$, the prover computes the slope $`\Delta_i=f_{i-1}(1,z_{>i})-f_{i-1}(0,z_{>i})`$ and sends $e_i=\Delta_i+p_i$. The verifier sends a challenge $r_i$, and the table folds to $`f_i(y)=f_{i-1}(0,y)+r_i(f_{i-1}(1,y)-f_{i-1}(0,y))`$.
3. The prover sends the last entry, $v=f_m$.

Two claims remain. The *public claim* is $`v=\tilde{T}_0(r)+\beta\tilde{T}_1(r)`$. The *hidden claim* is added to the predicate, and $\varsigma$ is there to make it linear in the witness:

```math
R_0+\beta R_1+\varsigma-\sum_ir_ip_i-\sum_ie_iz_i=v-\sum_ir_ie_i.
```

All inputs of one witness share $\beta$, $r$ and $v$. They have independent pads, and all must pass.

**Theorem 12 (fold lookup).** In the ideal commit-and-prove system:

(a) The honest prover's claims are true.

(b) If some input has Boolean $z$, correct $\varsigma$ and $R\ne T(z)$, then each of the $m+1$ challenges has round-by-round error $1/|F|$: it rescues the prover with at most that probability. So both claims hold with probability at most $(m+1)/|F|$.

(c) Any verifier's view can be simulated perfectly from the table.

*Proof.* Follow the prover's hidden value through the folds. Its slopes are $d_i=e_i-p_i$, and its value starts at $g_0=R_0+\beta R_1$ and moves by $`g_i=g_{i-1}+(r_i-z_i)d_i`$. Expanding $\sum_i(r_i-z_i)(e_i-p_i)$ shows that the hidden claim is $g_m=v$.

The true entry is $`g_i^{*}=f_i(z_{>i})`$. For Boolean $z_i$ we have $`f_{i-1}(z_i,z_{>i})=f_{i-1}(0,z_{>i})+z_i\Delta_i`$, so $`g_i^{*}=g_{i-1}^{*}+(r_i-z_i)\Delta_i`$. By induction $`f_i(y)=\tilde{f}_0(r_1,\ldots,r_i,y)`$, so the public claim is $`g_m^{*}=v`$.

(a) Here $`g_0=g_0^{*}`$ and $d_i=\Delta_i$.

(b) Fix the first such input, and call a state *doomed* if $`g_i\ne g_i^{*}`$. The difference $`g_0-g_0^{*}`$ is a nonzero polynomial of degree at most 1 in $\beta$. From a doomed state and for any $e_i$, the difference

```math
g_i-g_i^{*}=(g_{i-1}-g_{i-1}^{*})+(r_i-z_i)(d_i-\Delta_i)
```

has degree at most 1 in $r_i$, and is nonzero at $r_i=z_i$. So each difference has at most one root. If the last state is doomed, no $v$ satisfies both claims.

(c) Given all earlier messages and challenges, $p_i$ is uniform, and $\Delta_i$ is fixed by them and $z$. So $e_i$ is uniform. The value $v$ is a function of $(T,\beta,r)$, and the proof system answers "true" by (a), which holds for all challenges. ∎

### Three precautions

**Check the table.** An honest prover that runs on a wrong table $T'$ has $`g_m-v=R_0+\beta R_1-f'_0(z)`$, where $`f'_0=T'_0+\beta T'_1`$. So whoever supplied the table could change one entry, and learn from the hidden claim whether it was entry $z$.

**Use pads and commitments once.** Two runs on the same pads reveal the difference $`\Delta_1-\Delta'_1`$ of their first slopes, which is a known function of $z$. Under Fiat–Shamir, a run that aborts before sending any message can still leak if its challenges are exposed, since they are hashes of its messages. Take $m=14$ and two inputs, the exposed challenges $\beta$ and $r_1$ of an aborted run, and the messages of a later run on the same commitment and pads. Each index has $2^{13}$ candidates for its first slope, and [a search](../../code/wallets/private-witness-upkeep/fold-lookup.out) over the $2^{26}$ pairs recovers both indices up to the bit of the first fold. The search finds nothing if the aborted run hashed a secret nonce before $\beta$. On the toy Reed–Solomon commitment of that program, two completed runs also open enough columns to recover the witness.

**Keep to one witness per challenge.** If many witnesses share a challenge and any one of them may pass, the error multiplies by their number. The same holds for a commitment that binds the prover only to a list of candidates. The lookup also does not force the inputs to be distinct, so distinctness of nullifiers needs its own check.

### What it costs in a ledger

Take as the table the $2^m$ nodes of level $\Lambda-m$ in the tree of Section F, at some time $t$. A spend proves a hidden path up to such a node $R$, and looks $R$ up. Empty nodes are in the table too, which is why the empty leaf must have no known opening. A wallet that has checked the table once can refresh it from a checked skyline, by Theorem 10(d) and (f). With the parameters of Section H and $m=14$, that covers absences of up to $511\cdot 2^{10}$ blocks, or 454 days.

Let the spend's proof be [our BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), whose field has $2^{192}$ elements, and take $m=14$, two inputs and 32-byte digests. The proof's field must contain $F$, and we take $F$ to be that field. The messages are 29 field elements, or 696 bytes, and the table has 524 kB. On one core of a Xeon 8375C, folding it [takes](../../code/wallets/private-witness-upkeep/times.out) 0.16 ms, evaluating the public claim 0.09 ms, and checking it against the header, by 16,383 compressions, 1.2 ms.

Each level of the path costs one call, so a two-input spend sheds 28 calls, of up to 1,983. This leaves out what each input gains in return, 14 pads and the products $z_ip_i$.

A verifier's work grows slowly with the calls proved. In Section H of that page, shapes for 959, 1,983 and 4,031 calls, all at rate 1/24, are verified in 1,322, 1,466 and 1,679 calls, which is 0.10 to 0.14 for each further call proved. Shapes for 831, 1,471 and 1,983 calls, which take about the same time to prove, are verified in 1,143, 1,340 and 1,466 calls, which is 0.25 to 0.31 for each. So a circuit that verifies the proof recursively saves three or four calls at the same rate, and seven to nine at the same proving time. With the ternary trees that this proof allows, 14 binary levels are 9 calls, and it saves two to six.

The same circuit must now hash the lookup's transcript, in calls that absorb up to 64 bytes and give one challenge each. One call absorbs the anchor, into a state that already holds the proof's commitment, and gives $\beta$, each of the 14 rounds absorbs 48 bytes and gives $r_i$, and one more absorbs $v$, which makes 16 calls. The public claim must also be carried through each merge, for example by a sumcheck that moves all claims to one point, as [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/538) accumulate evaluations of public polynomials. The table changes with $t$, so a merged proof keeps one value for each time that its spends use, and the validator checks each value against the table of that time. An adversary's spends may all use different times, so a validator that checks the values one by one makes up to one pass over a table for each transaction. On these counts the lookup is a net loss under recursion.

Theorem 12 is about the ideal system. Whether a concrete hash-based proof realizes it for predicates that are chosen after the commitment, and with what error under Fiat–Shamir against classical and quantum queries, is open. So is its soundness under recursion.

## H. Figures

We use two [security profiles](../../conventions.md#security-bounds). *P1* has 256-bit digests and keys, and error $2^{-128}$ in each round of a proof. *P2* has 384-bit digests and error $2^{-256}$.

### The barriers

The oracle-model bounds work by building a distinguisher, so the more private a scheme is, the more it must store or send. We take its privacy to be $\delta(Q)=Q/2^{\lambda_p}$ against $Q$ classical queries. This is a hypothesis on the scheme. The keys of P1 allow $\lambda_p=256$, the case most favorable to the barriers. A loss over $2^{40}$ targets gives 216, and a scheme with 128-bit privacy gives 128.

The honest parties' query counts in the table are assumed. With $q_1=2^{16}$, only one wallet makes private queries, and the other entries of $C$ are cover strings. A count of $2^{75}$ adds the hashes of proof of work to the ledger's queries. We take $q_2\le q_A$ throughout, $\eta=\varepsilon$ in Theorem 6, and $p=1/2$ in Theorem 7. In Theorem 8 we take $A=2^{24}$, $\gamma=0$ and $n_C=2^{27}k$, which is eight queries for each prepared note. [A script](../../code/wallets/private-witness-upkeep/bounds.py) searches over the free parameters $\theta$, $r$, $\kappa$ and $\tau$.

| Lower bound, in bits | Honest queries | $\varepsilon$ | $\lambda_p=256$ | $\lambda_p=216$ | $\lambda_p=128$ |
| --- | --- | --- | --- | --- | --- |
| Pruning, per spend (Theorem 6(b)) | $q_1=2^{16}$, $q_A=2^{45}$ | $2^{-40}$ | 40.0 | 40.0 | 28.6 |
| | $q_1=2^{16}$, $q_A=2^{45}$ | $2^{-108}$ | 91.9 | 72.0 | 28.6 |
| | $q_1=2^{49}$, $q_A=2^{45}$ | $2^{-40}$ | 40.0 | 40.0 | 12.6 |
| | $q_1=2^{16}$, $q_A=2^{75}$ | $2^{-40}$ | 40.0 | 40.0 | 14.0 |
| | $q_1=2^{75}$, $q_A=2^{75}$ | $2^{-40}$ | 40.0 | 28.1 | 0 |
| Blind service, per candidate other than the watched one (Theorem 7(c)) | $q_1=2^{49}$, $q_A=2^{45}$ | $2^{-40}$ | 1.000 | 1.000 | 0.998 |
| First fetch, per note of the set in which it hides (Theorem 8(b)) | $n_S=2^{46}$ | $2^{-108}$ | 50.4 | 37.4 | 9.6 |
| | $n_S=2^{75}$ | $2^{-108}$ | 40.9 | 28.1 | 1.3 |
| | $n_S=2^{46}$ | $2^{-40}$ | 32.1 | 32.1 | 9.6 |
| Query to an archive, per mined spend (Theorem 8(d)) | $n_S=2^{46}$ | $2^{-40}$ | 1.000 | 1.000 | 0.999 |

At 256-bit privacy and $\varepsilon=2^{-40}$, the pruning bound reaches the 40 bits of a membership filter with room to spare. The distinguisher in the first row makes only $2^{158}$ queries.

The bound on a first fetch stops at 50.4 because the distinguisher runs out of queries. Here $n_C$ grows with $k$, and $\tau$ must be below $1/k$, so $Q$ grows as $k^3$. The best choice is $\kappa=52$, which already takes $2^{249.1}$ queries. This bound is therefore the more sensitive to the hypothesis on privacy: with $\delta(Q)=Q^2/2^{256}$, the 40.0 of the first row becomes 38.0, but 50.4 becomes 10.4. Lemma 9 adds $q_V$ queries and a loss $\nu'$. With $q_V=2^{75}$ and $\nu'=2^{-80}$, which needs fingerprints of more than $80+\log V$ bits, both 40.0 and 50.4 are unchanged, and 91.9 falls to 78.4.

Theorem 8(c) needs no hypothesis on privacy. Suppose that an absent note is accepted with probability at most $\omega/2^{128}$ after work $\omega$. With $\gamma=0$, the bound is then $128-\log\omega$ bits per note, where $\omega$ is the work to make and try one note. Taking $\omega=2^{20}$ gives 108 bits, so a download of $2^{20}$ bytes covers at most 77,672 notes. Downloading every 32-byte commitment is within a factor of 2.4 of this bound. At P2, soundness $\omega/2^{256}$ gives 236 bits and at most 35,544 notes.

### Path refresh

Take $T=2^{24}$ blocks, which last 39.9 years at 75 seconds each, and $\rho=512$. [We compute](../../code/wallets/private-witness-upkeep/skyline.py) the following sizes, which do not depend on the chain's throughput.

| Download | Nodes | P1 | P2 | Hashes to check it |
| --- | --- | --- | --- | --- |
| Last-leaf path | 25 | 800 bytes | 1,200 bytes | 24 |
| Skyline, at most | 4,352 | 139 kB | 209 kB | 4,351 + 24 |

Theorem 10(c) guarantees a refresh from the skyline after these absences.

| Age of the note at the last visit | 1 block | 1 hour | 1 day | 2 weeks |
| --- | --- | --- | --- | --- |
| Absence, up to | 10.6 hours | 10.9 days | 255.7 days | 9.8 years |

The tight spot is the first path, which the skyline guarantees only within 511 blocks (10.6 hours) of finality. A wallet that misses this window can download the block roots since its last visit, at 36.9 kB per day of absence at P1.

Other costs can be larger than the refresh itself.

- **Headers.** Consensus must make the root of this tree the anchor, and the wallet must authenticate a header. [Bünz, Kiffer, Luu and Zamani](https://eprint.iacr.org/2019/226) report less than 500 kB for doing so on Ethereum with FlyClient.
- **The note's own block.** With two 32-byte outputs per transaction, a block's outputs take 0.48 MB at 100 transactions per second, and 240 MB at 50,000. Fetching them names the block. Streaming every block names nothing, and takes 0.55 or 276 GB per day.
- **Proving the path.** At those two rates, a spend proves 14 or 23 levels inside the block and 24 above it, which makes 38 or 47 hidden hashes per input. These depths fit an average block, but a spend that hides its block must prove the depth of the largest one allowed. Room for twice the average adds one level. At P2 two children exceed one 64-byte hash block, so each level costs two calls of BLAKE3's size or one wider call. Plain BLAKE3 will not do for the two calls, since it chains them through 32 bytes, whose collisions cost no more than at P1.

## I. Lean and code

The [Lean proofs](../../lean/wallets/private-witness-upkeep/README.md) cover the two membership-filter bounds, the first in a restricted form. Theorem 5 is proved for one label and one distribution of wallets, a secret that is independent of the earlier slots, and deterministic $\mathsf{State}$ and $\mathsf{Acc}$ that read only $(C,m)$ and $(K,C,\sigma)$. The ledger of prefixes after that theorem meets these hypotheses at every size, and a ledger without privacy that keeps one bit shows that $\delta$ matters. The first inequality of Theorem 8(c) is proved for $\varepsilon>0$, with the 108 bits per note of Section H as a case. Downloading every note attains it when notes are uniform and $1/\varepsilon$ is the number of possible notes.

For path refresh, Lean proves Theorem 10(a) and (b), the collision claim of (d), and the inequalities on node indices behind (c), (e), (f) and Proposition 11. One statement combines (c) and (d) for any function $G$: after an absence in the range of (c) and an accepted list, the refreshed path is the true one, or the recomputed and the true inputs of a node collide.

For the fold lookup, Lean works in characteristic 2 and takes the witness as fixed before the challenges. It proves Theorem 12, with the simulator of part (c) written out, the identity behind the table check, and the leak when two runs with different challenges $\beta$ use the same pads.

The [code](../../code/wallets/private-witness-upkeep/README.md) evaluates the bounds, tests both kinds of path refresh on small trees with real hashes, and times the lookup. It also runs the lookup on a toy Reed–Solomon commitment that checks only the linear claims, to show what goes wrong with an unchecked table, reused pads or equal inputs.
