# Message detection by servers that hold no keys, and why short reads leak a count

How does a wallet that has only its seed find its payments? It can scan, trying to decrypt every entry of the ledger. Or it can upload a detection key and have a server scan for it. In *oblivious message retrieval* (OMR) that key is encrypted, so the server does not learn which entries match. Either way, somebody goes through the whole ledger once per wallet. Tachyon, Zcash's proposed next protocol, avoids the scan by keeping state for each sender, but a *stateless* wallet, whose files may be lost or copied, cannot rely on that ([the chapter on delivery](../../09-delivery.md)).

We show that in theory neither the scan nor the upload is needed. From lattice assumptions we build one public index that serves every wallet. Anyone can compute it from the ledger, with no keys and in nearly linear time, and a wallet finds each of its payments there by a private binary search. This is a feasibility result. The estimates of Section H put an address and an entry above $2^{4700}$ bits each, and at that size our security bound is vacuous for the key and digest lengths of [profiles P1 and P2](../../conventions.md#security-bounds), our two security targets, which use 256-bit and 384-bit digests.

The construction lets the server learn roughly how many payments a wallet has received. Our second result, which applies at real sizes, is that some such leak is the price of short reads. In any scheme that tells a wallet which entries are its own, if an unpaid wallet downloads much less than one bit per ledger entry, then enough payments at random positions must lengthen its download. A payer who can watch that length gains some advantage in recognizing the payee.

## The idea of the construction

Group the entries of the ledger into a binary tree, by twos, fours, eights and so on, and give each node a public *table*. We want each wallet to have a *label* at each node, which it can compute from its seed and some public data, and which appears in the table exactly when the node holds an entry for that wallet. The wallet then starts at the top and descends into every child whose table has its label.

It makes each lookup by private information retrieval (PIR), so that the server does not see where it goes. We use *doubly efficient* PIR (DEPIR), in which a database is preprocessed once so that a query can be answered without going through all of it.

The hard part is to fill in the tables without keys. Suppose that anyone could evaluate an entry to get its payee's label. Then two payments to Alice in one node would give the same value, and everyone would see that they share a payee. So only one of Alice's entries, say the first, may give her label. But which entry is first depends on the other entries, which its payer cannot read.

We let the entry work this out. Each entry carries an encrypted search program that contains the payee's viewing key. Anyone can run the program on a node, and for entry $j$ the result is, up to noise,

```math
\text{payee's label}+\text{program's output}-\text{pad}_j,
```

where the *pad* is a mask that belongs to this entry and this node. The program finds the payee's first entry in the node, decrypts it, recomputes that entry's pad, and outputs the pad. Here is a node with four entries.

| Entry | Payee | The program outputs | The table gets |
|-|-|-|-|
| 1 | Bob | $`\text{pad}_1`$ | Bob's label |
| 2 | Alice | $`\text{pad}_2`$ | Alice's label |
| 3 | Carol | $`\text{pad}_3`$ | Carol's label |
| 4 | Alice | $`\text{pad}_2`$ | Alice's label, plus $`\text{pad}_2-\text{pad}_4`$ |

The pad cancels in each payee's first entry and in no other. Alice's label appears once, and the table looks just as it would with four different payees.

The program is run once for every entry of every node, so it must not scan either. It descends as the wallet does, through the tables already built for smaller nodes. A malicious payer could attach Alice's program to an entry that does not pay her, and the program may then find nothing. In that case it outputs a secret *stop pad*, which lets us prove that no payer can plant a wallet's label in a node where that wallet has no payment.

The program travels in three layers of encryption. The wallet makes the inner layer once. It wraps this in a different middle layer for each address, so that its addresses cannot be linked. The payer adds an outer layer, so that the entry cannot be linked to the address. The inner layer supplies the label, and the pad is the sum of one pad from each of the other two.

So a program has to compute the pads left by the very layers that evaluate it. With the usual lattice techniques that would be circular, since the mask left by an evaluation depends on the program evaluated. A *key equation* of [Abram, Malavolta and Roy](https://eprint.iacr.org/2026/741) breaks the circle. It lets us swap that mask for a pad that does not depend on the program (Sections C and D).

Neither payers nor servers need be honest. Each entry carries a proof that it was made correctly, which validators check. Each table carries a *certificate* that it was built correctly, which the wallet checks. No proof is recursive, and nothing is pruned.

## The idea of the lower bound

A wallet that learns which of $N$ entries are its own can be sent any of $2^N$ messages: pay it in some positions, and pay someone else in the rest. For most of these patterns it must therefore download about $N$ bits. Now take its payments away one at a time. If no step noticeably changes the length of its download, then the wallet still downloads about $N$ bits when it has no payments at all. If each payment also carries $\ell$ bits chosen by the payer, the same argument gives about $N\ell$ bits, which is a scan of all the payloads.

One way out is to pad the count up to a multiple of some $\bar{k}$, and to give away the rounded count; Section G also treats random padding. [We compute](../../code/delivery/keyless-message-detection/lower_bound.py) the following for a day's download, with one entry per transaction (Section H).

| Download per day | 100 transactions per second | 50,000 per second |
|-|-|-|
| Lower bound, count hidden, no payload | 1.1 MB | 540 MB |
| Lower bound, count hidden, 32-byte payloads | 0.28 GB | 138 GB |
| Lower bound, count rounded up to a multiple of 64, 32-byte payloads | 2.2 kB | 2.3 kB |
| A full scan with ML-KEM-1024 in our [cell design](../systems/cell-design.md), at 1,784 bytes per transaction | 15.4 GB | 7.7 TB |

"Hidden" here means that the advantage from moving one payment is well below $1/N$. The leak that the bound forces can be faint. With 32-byte payloads, if an unpaid wallet downloads 10 MB, then some payer who makes up to 0.31 million payments to it has an advantage of about $2^{-18}$ or more.

## The main theorem

A wallet that is reading the ledger is a *reader*, and the entries meant for it are its *receipts*. The security parameter is $\lambda$.

**Theorem (main).** Take a ledger of $`N<2^L`$ entries, of which $k$ are for the reader, a padding $\bar{k}$, and a constant $\epsilon>0$.

1. *Construction.* Given the tools of Section A, with $\log^2\lambda\le L\le\mathrm{polylog}(\lambda)$ and payloads of $\ell=\mathrm{poly}(\lambda)$ bits, there is a scheme with unlimited static addresses in which keyless, deterministic preprocessing costs $N^{1+\epsilon}\mathrm{poly}(\lambda)$ and a read from an honest server costs $(k+\bar{k})\mathrm{poly}(\lambda)$. Let the reader know a true digest of the chain. Against malicious payers and servers, on all valid forks, a read returns exactly the reader's receipts or aborts, except with the probabilities of Theorem 8 and Corollary 9(a). Addresses, entries and the server's view of a read can be simulated from which addresses are repeats, the entries' public tags, the range read and the *rounded count* $\max(1,\lceil k/\bar{k}\rceil)$. The distinguishing advantage is $`\varepsilon\le 3n^2L\sum\varepsilon_{*}+(5n^2+n\ell_p)2^{-\lambda}`$, where $n\ge 3$ bounds the numbers of seeds, addresses, entries, reads and DEPIR queries made by the reads, the $`\varepsilon_{*}`$ are the advantages against the tools, and an entry encrypts $\ell_p$ bits to its payee.
2. *Lower bound.* Take any scheme, with any trusted parties, in which the reader recovers its receipts and their $\ell$ payer-chosen bits with error $\eta$. Let $R$ be the length of its download in bits, and fix $\tau\le N$. Suppose that a payer who sees $R$ has advantage at most $\varepsilon_K$ in telling whether one entry went to this reader or to another, however it assigns the other entries, so long as the reader has at most $\tau$ receipts. Then for every $r$, an unpaid reader has $\Pr[R\le r]\le 2^{r+1}/\big(\binom{N}{\tau}2^{\tau\ell}\big)+\eta+\tau\varepsilon_K$. Counting sets of receipts of every size makes the first term $2^{r+1}/(1+2^{\ell})^N$, with $\tau=N$. At $\tau=\bar{k}\le N/2$ the first term is at most $2^{r+1-\bar{k}(\ell+1)}$, so the read of item 1, which costs an unpaid reader $\bar{k}\,\mathrm{poly}(\lambda)$, is within a factor $\mathrm{poly}(\lambda)$ of the shortest that hides counts up to $\bar{k}$.
3. *Some form of DEPIR is necessary.* A scheme with the guarantees of item 1 at $\bar{k}=1$, together with a PRF, gives multi-round secret-key DEPIR, with preprocessing that does not depend on the number of queries.

Item 1 assumes LWE and its recent variant, decomposed LWE, both at a subexponential ratio of modulus to noise. It also uses homomorphic encryption and DEPIR built on Ring-LWE with quasi-polynomial approximation factors, and ordinary symmetric primitives and proofs. Against quantum attackers we take that Ring-LWE premise [only below quasi-polynomial time](../../conventions.md#block-sizes), so a quantum reading of item 1 is for attackers of polynomial time. It also needs the version whose proofs use no random oracle, in which the NIZK has a uniform reference string and consensus sets the tables' roots. An oracle may still expand the public matrices from a short value. That reading covers attackers whose calls to the game are classical and who state the randomness of the entries that they make (Section A). The proof of item 1 is in Section F: the costs are Lemma 7, the simulation and its bound are Theorem 8, and the exact result of a read is Theorem 8 with Corollary 9(a). Item 2 needs no assumption. It is Theorem 10 with Corollary 11, in Section G, which can be read by itself. Item 3 is Proposition 12 there.

On valid chains the wallet of item 1 [keeps no memory that matters](../../goals.md#r39), provided that every output carries an entry, that consensus fixes $\bar{k}$ and the schedule of a read, and that the wallet's randomness, for entries as well as reads, is fresh or bound to its inputs as in Corollary 9(d). The second way adds three terms to the bound, and shows the server which reads repeat. In either case the server sees the time, range and rounded count of each session. Take a payer who colludes with it, and a wallet whose sessions they can tell apart and that has no other receipts in the range. The payer can test whether an entry paid that wallet for the price of $\bar{k}$ dust payments, or whether two addresses belong to it for one payment more. Other receipts give no protection if the payer knows how many there are, since at most $\bar{k}$ dust payments then fill the padding. Nor do they if it sees the wallet read the whole ledger before and after, with nobody else paying it in between, since $\bar{k}+1$ payments to an address then lengthen the session exactly if the address is the wallet's. The theorem does not cover invalid chains, or other holders of the wallet's seed, who can hide payments from it.

Item 2 needs the observer to know whose download it is measuring, and needs the reader to learn the set of its receipts.

## Related work

The construction rests most of all on the work of [Abram, Malavolta and Roy](https://eprint.iacr.org/2026/741). They use their key equation to build a PRF whose outputs can be shifted by a hidden function, even one that evaluates the PRF itself. Our two outer layers follow that design. Keys that hide a shift are due to [Peikert and Shiehian](https://eprint.iacr.org/2017/1094).

[Beimel, Ishai and Malkin](https://doi.org/10.1007/3-540-44598-6_4) propose DEPIR. [Canetti, Holmgren and Richelson](https://eprint.iacr.org/2017/568) and [Boyle, Ishai, Pass and Wootters](https://eprint.iacr.org/2017/567) give the first candidates with one server, in which the preprocessing uses a key. [Lin, Mook and Wichs](https://eprint.iacr.org/2022/1703) construct DEPIR with no key from Ring-LWE, using Kedlaya and Umans's preprocessing of polynomials, and homomorphic encryption that can read from a large database. [Dong et al.](https://eprint.iacr.org/2024/897) add such reads to the lattice encodings that we use in Section D.

[Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089) hide a wallet's matches among false ones, and [Madathil et al.](https://eprint.iacr.org/2021/853) define private signaling, which they build from trusted hardware or from two servers. [Liu and Tromer](https://eprint.iacr.org/2021/1256) introduce OMR, and define for it resistance to denial of service by malicious senders and unlinkability of keys. [Liu, Sotiraki, Tromer and Wang](https://eprint.iacr.org/2024/510) prove the first from LWE for one of Liu and Tromer's schemes. [Lee and Yeo](https://eprint.iacr.org/2024/1814) and [Fisch, Liu, Tromer and Wang](https://eprint.iacr.org/2026/910) make OMR much faster. OMR servers do linear work per wallet, and some of the schemes have a download of $`\bar{k}\,\mathrm{polylog}N`$ under a cap of $\bar{k}$ receipts. At every real size they cost less than our construction.

[Shuhan, Baldimtsi and Ateniese](https://eprint.iacr.org/2026/1975) move the work to sending, with one encrypted inbox per recipient that every send updates. [Jakkamsetti, Liu and Madathil](https://eprint.iacr.org/2023/572) get sublinear server work from trusted hardware, and [Kaviani, Rathee, Annem and Popa](https://eprint.iacr.org/2025/687) get it from two servers. Hiding the number of results is also a problem for encrypted databases, where [Kamara and Moataz](https://eprint.iacr.org/2018/978) and [Patel, Persiano, Yeo and Yung](https://eprint.iacr.org/2019/1292) study it as volume hiding. Section I explains how the construction escapes our own [lower bounds for stateless wallets](../wallets/memoryless-wallet-barriers.md).

## A. Notation and tools

Fix $L$ with $\log^2\lambda\le L\le\mathrm{polylog}(\lambda)$ and put $L'=9L$, which will be enough bits to address any preprocessed string. Fix constants $`0<\epsilon_0\le 1`$ and $`0<\gamma<1`$. Logarithms are base 2.

We write $\Vert\cdot\Vert$ for the largest absolute value in a vector or matrix, with residues taken in $(-q/2,q/2]$. The identity matrix is $`\mathbf{1}_n`$, and $e_i$ is a unit vector. The *gadget matrix* $G$, for the modulus and dimension in use, reassembles numbers from their bits, and $G^{-1}(X)$ is the binary matrix with $GG^{-1}(X)=X$. Letters introduced in the proof of Lemma 1 or in Section G are local, as are $n$, $r$ and $\tau$ in the main theorem.

A malicious payer chooses its own randomness, so correctness must hold for every choice. For that reason every noise sampler is a discrete Gaussian cut off at $\sqrt{\lambda}$ widths, and its output is always bounded. The statistical cost of the cut is counted in the advantage of the assumption that uses it. Each $\varepsilon$ below bounds an advantage against adversaries whose time is that of the whole game, plus one run of $\mathsf{Build}$ (Section B) for each read. The reductions of Theorem 8 need that run to find the reader's indices and to test the bad events. That time is polynomial, so $N$ is polynomial in every game.

A search program needs to look at a few places in a long string. We model it as a *read circuit*, a layered circuit of NAND gates, identity gates and *read gates*. A read gate takes an address $i$ on at most $L'$ wires and outputs $x[i]$, for a public string $x$ fixed outside the circuit.

Noise grows with circuit depth, which we count generously. An *arithmetic step* is a matrix product over the integers, a product of a list of matrices, a reduction, a comparison or a rounded division. On inputs of $S$ bits, each has a circuit of size $\mathrm{poly}(S)$ and depth $O(\log^4S)$. Every such $S$ will be polynomial in $\lambda$ (Lemma 7), so we charge each arithmetic step depth $\lambda$, and we use $\log S\le\lambda$.

The results hold given the following tools, each in the form stated here.

### Lattice tools

**LWE** ($`\varepsilon_{lwe}`$). The secret is uniform of dimension $\kappa-1$, the noise is Gaussian with bound $\beta=\mathrm{poly}(\lambda)$, and there are polynomially many samples. The modulus $q\le 2^{(\kappa-1)^{\gamma}}$ is a power of two; Theorem 3.1 of [Micciancio and Peikert](https://eprint.iacr.org/2011/501) treats prime powers.

**Decomposed LWE** ($`\varepsilon_{dl}`$). This is LWE for a public matrix whose blocks are products of a few public factors. We use Definition 4.1 of [Abram, Malavolta and Roy](https://eprint.iacr.org/2025/339), with $t+1$ blocks indexed $0,\ldots,t$. Let $Q$ be prime, $n=K\lceil\log Q\rceil$ and $m=2n$. Draw each $W_i$ uniformly from $`\mathbb{Z}_Q^{K\times m}`$, and each $R_j\in\mathbb{Z}^{m\times n}$ from a Gaussian of polynomial width with bound $\rho$. Put

```math
Z_{ij}=W_iR_j+\delta_{ij}G.
```

The assumption is that, given all $W_i$ and $R_j$, the vectors $`r^TZ_{ij}+e_{ij}^T`$ are pseudorandom, for uniform $r$ and noise with bound $\beta'\le 2^{\lambda}$. We need it at $Q\le 2^{K^{\gamma}}$.

By Theorem 4.2 of that paper, it follows from *succinct LWE* at the same $K,m,Q$, when $Q$ is prime, the $R_j$ have width $`\sqrt{n}\,\omega(\sqrt{\log m})`$, and the noise is superpolynomially wider. The succinct LWE instance has that width for both its noise and its trapdoor (Definition 3.6 there). Succinct LWE at ratio $2^{K^{\gamma}}$ against polynomial time is Assumption 1 of [Wee](https://eprint.iacr.org/2024/1416).

**Leveled ASHE-FHE** ($`\varepsilon_{cpa}`$, for IND-CPA with many messages). ASHE stands for algebraic somewhat homomorphic encryption. Its ciphertexts are ring elements, and a polynomial of low degree can be applied to plaintexts by lifting its coefficients to that ring and evaluating it at the ciphertexts. ASHE-FHE adds ordinary homomorphic evaluation, and a *refresh* that makes the polynomial's value fit for further use. We use Definition 6.1, Theorem 6.4 and Remark 6.2 of [Lin, Mook and Wichs](https://eprint.iacr.org/2022/1703), built on Ring-LWE with quasi-polynomial factors, in the leveled form that has a ladder of keys. Plaintexts lie in $`\mathbb{Z}_p`$ for the first prime $p>L^{\prime 2/\epsilon_0}$. For *every* key pair in the support of key generation there is a set of good ciphertexts at each level, such that:

- fresh ciphertexts are good at level 1, for every choice of randomness;
- evaluating an arithmetic circuit of depth $j$ raises the level by $j$;
- evaluating a lifted polynomial of total degree below $p\lceil L'/\log p\rceil$, and refreshing, raises it by 1;
- the secret key decrypts the last level.

Only key generation and the public key grow with the number of levels.

**Preprocessing and DEPIR** ($`\varepsilon_{pir}`$). These are Theorem 2.1, Claim 4.2.1 and Theorem 4.4 of the same paper. A string $x$ of at most $2^{L'}$ bits can be viewed as a polynomial that maps the base-$`p`$ digits of $i$ to $x[i]$. The lift of this polynomial is preprocessed deterministically into a string $\tilde{x}$, in time $|x|^{1+\epsilon_0}\mathrm{poly}(\lambda)$ (Section 7.2 there). It can then be evaluated at any point by reading a few cells of $\tilde{x}$, whose addresses depend only on the point. Evaluating it at the encrypted digits of $i$ gives an encryption of $x[i]$, and that is the DEPIR scheme. It is perfectly correct, and a query ciphertext hides its index.

One polynomial $\tau(\lambda)$ bounds the length of a ciphertext and twice the circuit size of each of these operations: encryption, evaluation of one gate, refresh, decryption, conversion to digits, and preprocessed evaluation. If evaluation uses randomness, that randomness is fixed.

### Symmetric primitives and proofs

We use a PRF $F$ ($`\varepsilon_{prf}`$), a pseudorandom permutation $\Pi$ of $2\lambda$ bits ($`\varepsilon_{prp}`$), a collision-resistant hash $H$ ($`\varepsilon_{cr}`$), and a commitment $\mathsf{Com}$ ($`\varepsilon_{hide}`$, $`\varepsilon_{bind}`$). The generator $`\mathsf{PRG}(\sigma)\in\mathbb{Z}_Q^v`$ makes each coordinate by reducing $\log Q+2\lambda$ bits of $F(\sigma,\cdot)$, and its advantage $`\varepsilon_{prg}`$ includes the bias. All of these are concrete circuits.

**Proofs for entries.** We use a NIZK $(\mathsf{Prove},\mathsf{Vf},\mathsf{Sim},\mathsf{Ext})$ with many-theorem zero knowledge ($`\varepsilon_{zk}`$) and straight-line true-simulation extraction ($`\varepsilon_{ext}`$). In the extraction game, the adversary gets simulated proofs of true statements, and the answers of $\mathsf{Ext}$ on proofs of its choice. It wins by outputting an accepted proof of another statement on which $\mathsf{Ext}$ returns no witness. This strengthens Definition 3.1 of [Dodis, Haralambiev, López-Alt and Wichs](https://eprint.iacr.org/2010/154), in which the adversary outputs one proof and has no access to $\mathsf{Ext}$. Their notion also suffices for Theorem 8, with $`\varepsilon_{ext}`$ replaced by $n_RN$ times the advantage in their game, where $n_R$ is the number of reads.

**Certificates for tables.** Let $\mathsf{Rt}$ be a public deterministic map that takes time $T$ on a list $x$ with Merkle root $\mathsf{hs}(x)$. A certificate shows the value of $\mathsf{Rt}(x)$ to someone who knows only that root. It has prover time $`T\,\mathrm{poly}(\lambda)`$, verifier time $\mathrm{poly}(\lambda)$ and perfect completeness. The advantage $`\varepsilon_{cert}`$ bounds the probability of finding $`(x,\mathsf{rt}^{*},\mathsf{cert})`$ such that $`\mathsf{rt}^{*}\ne\mathsf{Rt}(x)`$ and $\mathsf{cert}$ is accepted for $`(\mathsf{hs}(x),\mathsf{rt}^{*})`$. With collision resistance, a succinct argument of knowledge with a quasi-linear prover in the random-oracle model gives this; we have in mind the transform of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). If instead consensus sets the values of $\mathsf{Rt}$, which will be the tables' Merkle roots, then $`\varepsilon_{cert}=0`$.

Both proof systems may use a random oracle. They are verified only outside circuits, and no circuit or relation below contains an oracle call or a verifier.

### Setup and attackers

The setup is transparent, in the sense that the parameters $\mathsf{pp}$ are a function of a uniform string that may be public. A reduction that is handed the matrices can produce such a string for them, as follows. All public matrices are uniform except the $R_j$. A coordinate of $R_j$ has polynomial support, so we draw it from $2\lambda$ uniform bits by a cumulative table, and the reduction resamples those bits as a uniform point of the right interval. Residues modulo $Q$ are drawn from $\log Q+2\lambda$ bits and resampled likewise. The resampling error is counted in $`\varepsilon_{dl}`$. The NIZK still needs either a uniform reference string, which is part of $\mathsf{pp}$, or a random oracle that $\mathsf{Sim}$ programs and $\mathsf{Ext}$ observes.

With a random oracle in the proof systems, our proofs of items 1 and 3 cover classical attackers. With the whole uniform string given, a reference string for the NIZK and roots set by consensus, no random oracle occurs. Every game hop of Theorem 8, Corollary 9 and Proposition 12 is then statistical, or is a reduction that runs the adversary once. By [the one-run lift](../../12-quantum-proofs.md), the bounds then hold for quantum attackers who make classical calls to the game, assuming that the tools have the stated advantages against quantum attackers. In Corollary 9(a), such an attacker states the randomness of the entry that it made.

The uniform string is longer than the matrices. If the part that gives them is expanded from a short public value, we model the expansion as a random oracle, whose values the reductions set at the start. That value must be fixed before the game, and the attacker's starting state must not depend on the oracle. The points that are set do not depend on the attacker, so [the oracle clause of the lift](../../12-quantum-proofs.md#the-one-run-lift) admits $n_H$ quantum queries to this oracle, unlike the oracle of a proof system. A reduction answers each query by a lookup among those points and a $2n_H$-wise independent function. So the advantages are taken at a time longer by $n_H$ lookups and about $n_H^2$ field operations.

## B. The primitive and its game

**Syntax.** A scheme has five algorithms, none of which keeps state.

- $\mathsf{Addr}(\mathsf{mk},\mathsf{id})$ derives an address deterministically from the seed $\mathsf{mk}$ and an index $`\mathsf{id}\in\{0,1\}^{2\lambda}`$.
- $\mathsf{Out}(\mathsf{addr},u,\mathsf{tg})$ makes an entry for a payload $`u\in\{0,1\}^{\ell}`$. The *tag* $\mathsf{tg}$ is a public string that names the transaction and output, and is chosen before the entry. An entry consists of a *statement* and a proof, whose witness includes the address and the payload.
- $\mathsf{Ver}$ checks an entry. A ledger $x$ is a list of $`N<2^L`$ entries, and it is *valid* if all of them pass and their tags are distinct.
- $\mathsf{Build}$ computes the tables from the ledger. It is public and deterministic, and whoever runs it is a *builder*.
- $\mathsf{Read}(\mathsf{mk},\mathsf{ch},\mathsf{cov})$ talks to a server, and either aborts or outputs a set of triples $(j,\mathsf{id},u)$: a position, the index of the address paid, and a payload.

A *node* $I$ of level $`l<L`$ is an interval $[c2^l,(c+1)2^l)$ inside $[0,N)$. The *chain digest* $\mathsf{ch}$ consists of $N$ and the Merkle roots of the maximal nodes. The *cover* $\mathsf{cov}$ says which part of the ledger to read, as a public list of at most $2L$ disjoint nodes. Every range of positions has a cover. The whole of $[0,N)$ has one even when builders run late, so long as each table lags by fewer entries than its node spans. We write the rounded count as $\mathrm{ses}(k)=\max(1,\lceil k/\bar{k}\rceil)$, since it sets the length of a session.

Security means that the following two games are indistinguishable.

**Real game.** The adversary gets $\mathsf{pp}$ and three oracles for $n_K$ honest seeds, which are numbered by $i$.

- $\mathsf{Addr}(i,\mathsf{id})$ returns the address, which is then *issued*.
- $\mathsf{Out}(i,\mathsf{id},u,\mathsf{tg})$ returns an entry to an issued address, made with fresh randomness.
- $\mathsf{Read}(i,x,\mathsf{cov})$, for any valid ledger $x$, runs the reader on the digest of $x$. The adversary plays the server and gets the reader's output.

Let $n_A$, $n_E$ and $n_R$ count the distinct addresses, the entries and the reads, and let $n_Q$ count the DEPIR queries. The oracles are stateless and the adversary chooses $x$ afresh for each read. So the game covers restored, rolled-back and cloned wallets, entries that are dropped or posted again, and reorganizations of the chain.

No oracle opens a seed. The adversary can draw seeds of its own, and can run $\mathsf{Out}$ on their addresses itself, since that needs no secret. If it may open honest seeds as it goes, we argue only Corollary 9(a) to (c), for seeds that it never opens. A reduction guesses those seeds at the start, draws all the others itself, and stops with a random answer if the guess is wrong. This multiplies the bound of (a) by $n_K$ and those of (b) and (c) by $n_K^2$, with $\varepsilon$ taken for one or two seeds.

**Ideal game.** Here addresses and entries are drawn from fixed distributions $\mathcal{A}$ and $\mathcal{E}$, so they say nothing about their owners, and the game itself keeps track of who was paid.

- $\mathsf{Addr}$ gives each new $(i,\mathsf{id})$ a fresh sample of $\mathcal{A}$.
- $\mathsf{Out}$ returns $\mathsf{tg}$, a fresh sample of $\mathcal{E}$ and a simulated proof. It records $(i,\mathsf{id},u)$ under the statement, keeping the first record if there are several.
- $\mathsf{Read}$ counts the $k$ entries for $i$ in the cover, and runs a simulator on $(\mathsf{ch},\mathsf{cov},\mathrm{ses}(k))$ against the server. It returns those $k$ triples unless the simulator aborts.

An entry is *for* $i$, with $(\mathsf{id},u)$, in two cases. Either its statement is so recorded, or its statement is not recorded and $\mathsf{Ext}$, which is run once per entry, returns a witness with payload $u$ whose address was issued for $(i,\mathsf{id})$ before the call. The second case accounts for the adversary's own payments.

## C. The key equation and the swap

Evaluating an encrypted program will give its output plus a mask $s^Ta$, where $s$ is an LWE secret and $a$ is a public matrix. The matrix is computed gate by gate from the program, so the program cannot simply compute it too. This section trades the mask for one that is fixed before any program is chosen.

The new mask comes from a family of matrices $`P_{\alpha}`$, one for each bit string $\alpha$, built from the $W_i$ of decomposed LWE alone. Put $v=mn$, $t=2v$ and $\omega=tn\rho$, and let $`Z\in\mathbb{Z}_Q^{K\times t^2n}`$ list the $`Z_{ij}`$ with $1\le i,j\le t$. Let $`v_i\in\{0,1\}^v`$ stack the $m$ columns of $G^{-1}(-W_i)$. These vectors fill two square matrices, $V_0=(v_1,\ldots,v_v)$ and $`V_1=(v_{v+1},\ldots,v_t)`$, and we put $`P_{\alpha}=V_{\alpha_1}V_{\alpha_2}\cdots`$ over the integers. A bar, as in $`\bar{P}_{\alpha}`$, keeps the first $w\le v$ columns.

The key equation says that a single matrix $M_g$ holds the whole truth table of a function $g$, and that multiplying by $`\bar{P}_{\alpha}`$ looks up $g(\alpha)$, up to a multiple of $Z$ with bounded coefficients. It is from Section 1.2 of [Abram, Malavolta and Roy](https://eprint.iacr.org/2026/741). We prove it in the form that we need, with explicit norms and depth.

**Lemma 1 (key equation).** Let a NAND circuit of depth $\Delta$ on $d$ bits output the bits of $G^{-1}(g(\alpha))$, where $`g(\alpha)\in\mathbb{Z}_Q^{K\times w}`$. In time polynomial in its size, $d$ and $\omega$, one can compute a binary matrix $M_g$ and a circuit $`\alpha\mapsto H_{\alpha}`$ of depth $(\Delta+3)\lambda$ such that, for all $\alpha$,

```math
GM_g\bar{P}_{\alpha}-g(\alpha)=ZH_{\alpha}\pmod Q,\qquad\Vert H_{\alpha}\Vert\le\omega^{(d+1)(\Delta+5)}.
```

*Proof.* We put the truth table at the leaves of a Merkle tree whose hash is linear, and in which multiplying a node by $V_b$ opens child $b$. Then we build such trees gate by gate, without visiting their $2^d$ leaves.

*One step.* For $X_0,X_1\in\mathbb{Z}^{n\times v}$, whose columns together are $x_1,\ldots,x_t$, put $h=\sum_jR_jx_j$ and $`\Lambda(X_0,X_1)=h^T\otimes\mathbf{1}_n`$. This hash is linear, and $\Vert\Lambda\Vert\le\omega\max\Vert X_b\Vert$. By the definitions of $v_i$ and $`Z_{ij}`$,

```math
G\Lambda v_i=-W_ih=Gx_i-\sum_jZ_{ij}x_j.
```

So $G\Lambda V_b=GX_b+ZS_b$, where $S_b$ holds the vectors $-x_j$ and zeros.

*A tree.* Take leaves $`X_{\alpha}`$ of norm at most $\xi$, and put $`X_{\pi}=\Lambda(X_{\pi 0},X_{\pi 1})`$ for each proper prefix $\pi$. Applying the step along the path $\alpha$ gives

```math
GX_{\emptyset}P_{\alpha}=GX_{\alpha}+ZT_{\alpha},\qquad T_{\alpha}=\sum_{j=1}^dS^{(j)}V_{\alpha_{j+1}}\cdots V_{\alpha_d},
```

where $S^{(j)}$ comes from the path's node at depth $j$ and its sibling. Those nodes have norm at most $\omega^{d-j}\xi$, and each $V$ costs a factor $v$, so $`\Vert T_{\alpha}\Vert\le\xi\sum_j(\omega v)^{d-j}\le\omega^{2d}\xi`$. The root matters only through $`GX_{\emptyset}`$, so we replace it by the binary matrix $`M=G^{-1}(GX_{\emptyset})`$.

*Wires.* Let $E$ be the first $n$ columns of $`\mathbf{1}_v`$. Say that a binary $M_f$ *encodes* the bit function $f$ if $`U_f=M_fP_{\alpha}E`$ satisfies $GU_f=f(\alpha)G+ZH_f$ for all $\alpha$. Since $M_f$ is binary, $\Vert U_f\Vert\le v^d$. We encode each wire of depth $j$ with $\Vert H_f\Vert\le\eta_j$, where $\eta_j=\omega^{(d+1)(j+4)}$.

Constants use leaves $0$ or $E^T$. In the second case every node of depth $j$ is $O_j$, where $O_d=E^T$ and $`O_j=\Lambda(O_{j+1},O_{j+1})`$. Input $i$ uses leaves $\alpha_iE^T$. Its nodes are $\alpha_iO_j$ at depth $j\ge i$, and take a single value at each smaller depth, so its root too is easy to compute. For these wires $`H_f=T_{\alpha}E`$ has norm at most $\eta_0$.

For the NAND of $f$ and $f'$, take the leaves $`(\mathbf{1}_n-U_fU_{f'})E^T`$, which have norm at most $\omega^{2d+1}$. Since

```math
GU_fU_{f'}=(fG+ZH_f)U_{f'}=ff'G+Z(H_fU_{f'}+fH_{f'}),
```

the new wire's $H$ is $`T_{\alpha}E-H_fU_{f'}-fH_{f'}`$. If the inputs have depth at most $j$, its norm is at most $`\omega^{4d+1}+(nv^d+1)\eta_j\le\eta_{j+1}`$.

*No enumeration.* The root of a NAND's tree can be found without its leaves. Define

```math
\mathcal{B}_d(U,U')=UEU'EE^T,\qquad\mathcal{B}_j(U,U')=\Lambda\big(\mathcal{B}_{j+1}(UV_0,U'V_0),\mathcal{B}_{j+1}(UV_1,U'V_1)\big).
```

By induction from the leaves, the node at a prefix $\pi$ of length $j$ is $`O_j-\mathcal{B}_j(M_fP_{\pi},M_{f'}P_{\pi})`$. Because $\Lambda$ is linear, each $`\mathcal{B}_j`$ is bilinear. So it is described by $(nv)^3$ integers of $O(d\log\omega)$ bits, which we compute from $`\mathcal{B}_{j+1}`$ on pairs of basis elements.

*Output.* Let $`f_{ij}`$ be the bits of $G^{-1}(g)$, and take the leaves $`X_{\alpha}=\sum_{ij}U_{f_{ij}}e_ie_j^T`$, which have norm at most $nv^d$. Then $`GX_{\alpha}=(g(\alpha)\mid 0)+Z\sum_{ij}H_{f_{ij}}e_ie_j^T`$. The nodes are sums of linear maps of the $`M_{f_{ij}}P_{\pi}`$, which we tabulate by the same recursion, and the root gives $M_g$. The norm of $`H_{\alpha}`$ is at most $`\omega^{3d+1}+n\eta_{\Delta}\le\eta_{\Delta+1}`$.

*Depth.* All the $M_f$ and tabulated maps are constants of the circuit. One arithmetic step computes all prefix and suffix products of the $`V_{\alpha_j}`$ in parallel, and a second computes all $U_f$ and $`T_{\alpha}`$. The recursion on $H_f$ costs one step per layer and one for the output. ∎

The matrices $`P_{\alpha}`$ do not depend on $g$, so $g$ is free to compute them. This is what breaks the circle.

Now for the swap. The old mask lives modulo a power of two $q$, in dimension $\kappa$, with gadget matrix $G_q$ of width $\mu=\kappa\log q\le n$. Let $Y$ be the first $\mu$ columns of $`Z_{01}`$, a block that is not part of $Z$. We take a second secret $r$ and publish three vectors: LWE samples $z$ at $Z$, an encryption $c$ of $s$ under $r$, and a correction $\delta$. From these, anyone can compute the old mask $s^Ta(\alpha)$ plus a new one, $`\theta\bar{P}_{\alpha}`$, for a vector $\theta$ of our choice. The two masks have different moduli, so we add them as fractions modulo 1.

**Lemma 2 (swap).** Let $`a(\alpha)\in\mathbb{Z}_q^{\kappa\times w}`$ be computed by any circuit. Put $\Gamma=G_q^{-1}(a(\alpha))$, and take $M_g$ and $`H_{\alpha}`$ from Lemma 1 for $g=Y\Gamma$. For $`s\in\mathbb{Z}_q^{\kappa}`$, $`r\in\mathbb{Z}_Q^K`$, $`\theta\in\mathbb{Z}_Q^v`$ and noise $e_z,e_c$ of norm at most $\beta'$, put

```math
z=r^TZ+e_z,\qquad c=r^TY+e_c+\Big\lfloor\frac{Q}{q}(s^TG_q\bmod q)\Big\rceil,\qquad\delta=r^TGM_g-\theta,
```

and $`y=zH_{\alpha}+c\Gamma-\delta\bar{P}_{\alpha}`$. Then, on $\mathbb{R}/\mathbb{Z}$,

```math
\frac{y}{Q}=\frac{\theta\bar{P}_{\alpha}}{Q}+\frac{s^Ta(\alpha)}{q}+\frac{\mathrm{err}'}{Q},\qquad\Vert\mathrm{err}'\Vert\le t^2n\beta'\Vert H_{\alpha}\Vert+(\beta'+1)\mu.
```

*Proof.* By Lemma 1, $`zH_{\alpha}=r^TGM_g\bar{P}_{\alpha}-r^Tg+e_zH_{\alpha}`$. Next, $c\Gamma=r^Tg+e_c\Gamma+\frac{Q}{q}(s^TG_q\bmod q)\Gamma+e''$, where the rounding error has $\Vert e''\Vert\le\mu/2$ because $\Gamma$ is binary. In the sum, the terms $r^Tg$ cancel. The integer vector $(s^TG_q\bmod q)\Gamma$ equals $s^Ta$ modulo $q$, and the scaling turns multiples of $q$ into multiples of $Q$. Subtracting $`\delta\bar{P}_{\alpha}`$ replaces $`r^TGM_g\bar{P}_{\alpha}`$ by $`\theta\bar{P}_{\alpha}`$. ∎

## D. Two-phase keys and swapped keys

We can now encrypt a program. The program's circuits are public, and a *key* hides only its secret input. There are two kinds. A *two-phase key* evaluates to the program's output plus the mask $s^Ta$; it will be the inner layer, and its mask will give the label. A *swapped key* evaluates to the output minus a pad, and will serve for the middle and outer layers.

Programs have two phases because the key equation can only take a short input $\alpha$, its norms being exponential in $d$, while the program searches a long string. Phase 1 does all the reading, and a short digest records all that the mask needs to know about it. That digest goes into $\alpha$. Phase 2 reads nothing from the long string, but may depend on $\alpha$, so it can compute pads.

Formally, a *program* is a read circuit $F_1(x;b)$ with $J$ output bits, followed by a plain circuit $F_2(\chi;F_1,b)$ that outputs the bits of a vector in $`\mathbb{Z}_{q_0}^w`$. Here $b$ is the *hidden input*, $x$ is the long public string, and $\chi$ is a string of public constants. Both circuits have depth at most $D$. Let $q_0$ divide $q$. Secrets have the form $s=(s',-1)$, with $s'$ uniform in $`\mathbb{Z}_q^{\kappa-1}`$.

### Two-phase keys

Two kinds of homomorphic evaluation work together here. Homomorphic encryption hides the input, but leaves the output encrypted. The *encodings* of [Boneh et al.](https://eprint.iacr.org/2014/356) give an output under a mask $s^Ta$ whose matrix does not depend on the input, but their evaluator must know the input. So we encode a ciphertext, and evaluate the homomorphic evaluation. We finish with a ciphertext under the same $s$ as the encodings, and the product with $s^T$ that the encodings perform then decrypts it. This is the dual use of [Brakerski, Tsabary, Vaikuntanathan and Wee](https://eprint.iacr.org/2017/795).

A two-phase key for $b$ under $s$ is $\mathsf{K}=(\mathsf{ct},\psi)$. The bit string $\mathsf{ct}$ holds an ASHE-FHE public key with $2D\tau+1$ levels, and encryptions of the bits of $b$. For each bit $\xi$ of the ASHE-FHE secret key it also holds an encryption $C$ under $s$, in the style of [Gentry, Sahai and Waters](https://eprint.iacr.org/2013/340). The vector $\psi$ encodes the bits of $\mathsf{ct}$. With fresh uniform $U$, fresh noise $e$, and a public uniform matrix $A$, these are

```math
C=\begin{pmatrix}U\\ s^{\prime T}U+e^T\end{pmatrix}+\xi G_q,\qquad\psi=s^T(A-\mathsf{ct}\otimes G_q)+e.
```

Let $\mathcal{K}$ be the distribution of a dummy key $`(\mathsf{ct}^{*},\psi^{*})`$, which has encryptions of 0, uniform matrices $C$ and a uniform $`\psi^{*}`$. It depends on neither $b$ nor any public matrix.

In the next lemma, (a) and (b) are public work, shared by all keys. Part (c) evaluates one key, with few reads. That evaluation again has the two phases of a program, which is why one layer can run inside another. Part (d) is privacy.

**Lemma 3 (two-phase keys).** Put $\hat{D}=3D\tau^2+2\tau\lambda$, and suppose that the string $x^{+}$ of (a) has at most $2^{L'}$ bits, so that read gates can address it.

(a) From $(x,A)$ one can compute, in time $|x|^{1+\epsilon_0}\mathrm{poly}(\lambda)$, a digest $\mathsf{dig}(x)$ of $J\tau$ matrices in $`\mathbb{Z}_q^{\kappa\times\mu}`$, and a string $x^{+}$. They depend on $F_1$, and not on $F_2$ or $\chi$.

(b) A circuit of depth $\hat{D}\lambda$, fixed by $(F_2,A)$, maps $(\chi,\mathsf{dig})$ to a matrix $`a\in\mathbb{Z}_q^{\kappa\times w}`$ and a string $\chi^{+}$.

(c) There are a read circuit $`\mathsf{Ev}_1(x^{+};\mathsf{K})`$ with $J\tau(1+\mu\log q)$ output bits and a circuit $`\mathsf{Ev}_2(\chi^{+};\mathsf{Ev}_1,\mathsf{K})`$, both of depth at most $2\hat{D}\lambda$ and defined on all strings $\mathsf{K}$. For a key made with *any* choice of randomness, their output is

```math
\mathsf{Ev}(\mathsf{K})=s^Ta+\frac{q}{q_0}F_2(\chi;F_1(x;b),b)+\mathrm{err},\qquad\Vert\mathrm{err}\Vert\le 2^{(\hat{D}+2)\lambda}.
```

(d) If $b$ is chosen before $A$, and $s$ is used nowhere else, then $(A,b,\mathsf{K})$ can be told from $(A,b,\mathcal{K})$ with advantage at most $`\varepsilon_{lwe}+\varepsilon_{cpa}`$.

*Proof.* We first write the homomorphic evaluation as two circuits on the bits of $\mathsf{ct}$, and then run those circuits on the encodings.

*The circuits.* Bits are $`0,1\in\mathbb{Z}_p`$, and a NAND is $1-\xi\xi'$. A read gate converts its address bits to digits, evaluates the lifted polynomial of $x$ at these good ciphertexts through $\tilde{x}$, and refreshes. Pad each of the two circuits to exactly $D$ layers with identity gates, and give every layer exactly $\tau$ levels, padding with products by 1. Fresh ciphertexts are at level 1, so the outputs of $F_1$ are at level $D\tau+1$ and those of $F_2$ at the last level. Nothing is ever written to $x$, so all gates of a layer run in parallel under the same keys of the ladder. This gives a read circuit $`\hat{C}_1(\tilde{x};\mathsf{ct})`$ of depth $D\tau^2$, whose $J\tau$ output bits are good encryptions of $F_1$.

The circuit $`\hat{C}_2`$ encrypts $\chi$ with fixed randomness, raises these ciphertexts and the encryptions of $b$ by $D\tau$ levels, and evaluates $F_2$, all in depth $2D\tau^2$. It then moves the result to the key $s$, by running ASHE-FHE decryption on the matrices $C$, with each ciphertext bit $\xi$ entered as $\xi G_q$. Every such matrix has $s^TC=\xi s^TG_q+\text{error}$, and $G_q-CG_q^{-1}(C')$ encrypts a NAND, with error at most $\mu+1$ times the larger input error. For a coordinate of the result with bits $f_j$, put

```math
\hat{c}=\sum_jC_{f_j}G_q^{-1}\Big(2^j\frac{q}{q_0}e_{\kappa}\Big).
```

Since $`s_{\kappa}=-1`$, and each $G_q^{-1}(\cdot)$ here is a unit vector, $s^T\hat{c}$ is that coordinate of $-\frac{q}{q_0}F_2$, up to $\beta(\mu+1)^{\tau}\log q$. The circuit $`\hat{C}_2`$ outputs the bits of $G_q^{-1}(\hat{c})$. The two circuits have total depth at most $\hat{D}$. All this holds for every choice of randomness, because the noise is bounded and ASHE-FHE is perfectly correct on its whole support.

*The encodings.* Each wire gets a matrix $A'$, which is independent of $\mathsf{K}$, and a vector $\psi'=s^T(A'-\xi G_q)+\text{error}$, where $\xi$ is the wire's value. Input wires take the blocks of $(A,\psi)$, and a constant bit takes $(\xi G_q,0)$. A NAND takes $G_q-A_1G_q^{-1}(A_2)$ and $-\psi_1G_q^{-1}(A_2)-\xi_1\psi_2$. Expanding shows that these have the right form, and that the error grows by a factor $\mu+1$.

For a read gate we follow [Dong et al.](https://eprint.iacr.org/2024/897), Theorem 4.5. Let its address wires have matrices $A_h$ and vectors $\psi_h$. Build a tree with leaves $\tilde{x}[i]G_q$, padded to a power of two, in which a node at height $h$ with children $X_0,X_1$ is

```math
X=X_0+A_h\Delta_X,\qquad\Delta_X=G_q^{-1}(X_1)-G_q^{-1}(X_0).
```

Since $G_q\Delta_X=X_1-X_0$, we have $`X-X_{i_h}=(A_h-i_hG_q)\Delta_X`$ for either value of the address bit $i_h$. Along the path of $i$ these differences add up to the root minus $\tilde{x}[i]G_q$. So the gate takes the root as its matrix, and as its vector the sum of $\psi_h\Delta_X$ over the nodes $X$ of that path. The error grows by a factor $L'\mu$. The tree is built once, and each key visits just one path.

For a coordinate of the output, with wires $(A_i,\psi_i)$ for $i\le\mu$, put $a=\sum_iA_ie_i$ and $\mathsf{Ev}=\sum_i\psi_ie_i=s^T(a-\hat{c})+\text{error}$. The total error is at most $\mu(L'\mu)^{\hat{D}}\beta+\beta(\mu+1)^{\tau}\log q\le 2^{(\hat{D}+2)\lambda}$.

*Parts (a) to (c).* The digest lists the output matrices of $`\hat{C}_1`$, and $x^{+}$ holds $\tilde{x}$, all the wire matrices of $`\hat{C}_1`$ and all its trees. Each read gate costs $2|\tilde{x}|$ matrix products, and there are polynomially many. The string $\chi^{+}$ holds $\chi$ and all the wire matrices of $`\hat{C}_2`$, which take one arithmetic step per layer. The circuit $`\mathsf{Ev}_1`$ computes the values and vectors of $`\hat{C}_1`$, spending on each layer some address arithmetic, one layer of reads into $x^{+}$ and one arithmetic step. It returns the values and vectors of the output wires. The circuit $`\mathsf{Ev}_2`$ does the same for $`\hat{C}_2`$, with the constants $\chi^{+}$.

*Part (d).* Draw $`A^{*}`$ uniformly and set $`A=A^{*}+\mathsf{ct}\otimes G_q`$. As $\mathsf{ct}$ is independent of $`A^{*}`$, the joint distribution is unchanged. Now $s'$ occurs only in LWE samples at the matrices $U$ and at the top rows of $`A^{*}`$, and the reduction builds $\mathsf{ct}$, $A$ and $\psi$ from these. With uniform samples, all $C$ and $\psi$ are uniform, $A$ is independent of them, and the ASHE-FHE secret key is unused. We can then replace the encryptions of $b$ by encryptions of 0. ∎

### Swapped keys

Adding the three vectors of Lemma 2 to a two-phase key replaces its mask by a pad. Let $`\alpha\in\{0,1\}^d`$ contain a field for $\mathsf{dig}$, and let $\chi=\chi(\alpha)$ be computed by a circuit. Then Lemma 3(b) gives a circuit for $a(\alpha)$, and we take $g$, $M_g$ and $`H_{\alpha}`$ as in Lemma 2.

A swapped key for $b$ with seed $\sigma$ is $\mathsf{S}=(\mathsf{K},z,c,\delta)$, made with its own secrets $s$ and $r$, and with $\theta=\mathsf{PRG}(\sigma)$. With $y$ as in Lemma 2, its *output* and its *pad*, both modulo $q_0$, are

```math
\mathsf{out}(\mathsf{S})=\Big\lfloor q_0\Big(\frac{\mathsf{Ev}(\mathsf{K})}{q}-\frac{y}{Q}\Big)\Big\rceil,\qquad\mathsf{Pad}(\sigma,\alpha)=\Big\lfloor\frac{q_0}{Q}\mathsf{PRG}(\sigma)\bar{P}_{\alpha}\Big\rceil.
```

Let $\mathcal{S}$ be the distribution of a dummy swapped key: a sample of $\mathcal{K}$, with uniform $z$, $c$ and $\delta$.

**Lemma 4 (swapped keys).**

(a) Suppose that $\alpha$ holds $\mathsf{dig}(x)$, and that the errors of Lemmas 3 and 2 satisfy $q/q_0\ge 2\Vert\mathrm{err}\Vert$ and $Q/q_0\ge 2\Vert\mathrm{err}'\Vert$. Then $\mathsf{out}(\mathsf{S})=F_2-\mathsf{Pad}(\sigma,\alpha)+e$ with $\Vert e\Vert\le 2$, for every choice of randomness.

(b) The pad depends only on $`(\sigma,\bar{P}_{\alpha})`$.

(c) Suppose that $\sigma$, $r$ and $s$ are uniform and used nowhere else, and that $b$ is chosen before the public matrices. Given $b$ and those matrices, the key can be told from a sample of $\mathcal{S}$ with advantage at most $`\varepsilon_{sw}=\varepsilon_{prg}+\varepsilon_{dl}+\varepsilon_{lwe}+\varepsilon_{cpa}`$.

*Proof.* (a) By Lemmas 2 and 3, the terms $s^Ta/q$ cancel on $\mathbb{R}/\mathbb{Z}$. The two errors and the two roundings add at most $1/2$ each. Part (b) holds by definition.

(c) We remove the secrets one at a time. First make $\theta$ uniform, which makes $\delta$ uniform. Now $r$ occurs only in samples at $Z$ and $`Z_{01}`$, so decomposed LWE makes $(z,c)$ uniform. Now $s$ occurs only in $\mathsf{K}$, and Lemma 3(d) applies. In each step the reduction can compute $M_g$, which is a function of public matrices. ∎

## E. The construction

We now put one key inside another. The inner, middle and outer layers are numbered 0, 1 and 2, and each has one key for every level $l$ of the tree.

| Layer | Key | Hidden input | Where it is |
|-|-|-|-|
| 0 | Two-phase key $`\mathsf{K}_l`$, under a secret $s_l$ | The wallet's secrets | In the wallet, never shown |
| 1 | Swapped key $`\mathsf{S}_l^1`$ | $`\mathsf{K}_l`$ | In an address |
| 2 | Swapped key $`\mathsf{S}_l^2`$ | $`\mathsf{S}_l^1`$ | In an entry |

The program of each swapped key evaluates the key that it hides. If the inner program outputs $F_2$, then Lemmas 3 and 4 give the formula with which we began:

```math
\mathsf{out}(\mathsf{S}_l^2)\approx\mathsf{out}(\mathsf{S}_l^1)-\mathsf{Pad}_2\approx s_l^Ta_0+F_2-\mathsf{Pad}_1-\mathsf{Pad}_2.
```

Layer $i$ has its own $(q_i,\kappa_i,\mu_i,A_i)$, where $q_0$ divides $q_1$ and $q_2$. Layers 1 and 2 also have their own $(Q_i,K_i,W^{(i)},R^{(i)})$, which define $`P_{\alpha}^{(i)}`$ and $`\mathsf{Pad}_i`$. Outputs have $w=\lambda+2L$ coordinates. If $E_0$ is the error bound of Lemma 3(c) for layer 0, the total error above is at most $E=E_0+4$, and we take $q_0>16E2^L$.

Everyone has to agree on these choices, down to the last bit of each sampler. So consensus fixes a hash $\mathsf{par}$ of the network's name, $\mathsf{pp}$, the matrices $`M_{g_1}`$ and $`M_{g_2}`$ of the two swaps, all sizes, moduli, widths, samplers and programs, the padding $\bar{k}$, the reader's schedule and the DEPIR client's parameters.

### Keys, addresses and entries

**Encryption.** A payer sends its payload and pad seed by [Regev](https://doi.org/10.1145/1060590.1060603)'s LWE encryption. Fix $(\kappa_e,q_e,m_e)$, all polynomial, with $q_e$ a power of two, $m_e\ge(\kappa_e+1)\log q_e+4\lambda$ and $`m_e\beta<q_e/4`$. A public key is $(A_e,p_e)$ with $p_e=\mathsf{sk}^TA_e+e$, and a bit $\xi$ is sent as $`(A_e\varrho,\ p_e\varrho+\xi q_e/2)`$ for a random $`\varrho\in\{0,1\}^{m_e}`$. Decryption is correct for every choice of randomness. It needs only $\mathsf{sk}$, so one secret key serves many public keys.

**Keys.** The wallet derives each of its secrets from the seed, as $F(\mathsf{mk},(\mathsf{par},\text{name},\text{indices}))$. They are $\mathsf{sk}$, a key $k_d$ for pad seeds, a MAC key $k_m$ and a permutation key $k_p$. For each level $l$ there are also a secret $s_l$, a stop pad $`\zeta_l\in\mathbb{Z}_{q_0}^w`$, and the randomness of $`\mathsf{K}_l`$. The hidden input of $`\mathsf{K}_l`$, padded with zeros, is

```math
b=(\mathsf{sk},k_d,k_m,\zeta_l,s_0,\ldots,s_{l-1}).
```

A search that starts at level $l$ needs labels only at lower levels. So with one secret per level, no key hides its own secret, and we need no assumption of circular security.

**Address.** Hide the index as $\nu=\Pi(k_p,\mathsf{id})$, and derive all randomness from the seed, at indices that include $\nu$. Make a public key $(A_e,p_e)$ under $\mathsf{sk}$. For each $l$, make the swapped key $`\mathsf{S}_l^1`$ for $`\mathsf{K}_l`$, with seed $F(k_d,(\nu,l))$. The address is $\mathsf{addr}=(\mathsf{body},\mathsf{mac})$, where $\mathsf{mac}$ has $\lambda+L$ bits and

```math
\mathsf{body}=(\nu,A_e,p_e,(\mathsf{S}_l^1)_l),\qquad h=H(\mathsf{body}),\qquad\mathsf{mac}=F(k_m,h).
```

**Entry.** Using fresh randomness throughout, the payer draws $\sigma$, puts $\mathsf{pt}=(\sigma,\nu,h,\mathsf{mac},u)$, and commits to it as $\mathsf{com}=\mathsf{Com}(\mathsf{pt};\mathsf{salt})$. It encrypts the $\ell_p$ bits of $(\mathsf{pt},\mathsf{salt})$ to the address's public key; from here on, $\mathsf{ct}$ means this ciphertext. For each $l$ it makes the swapped key $`\mathsf{S}_l^2`$ for $`\mathsf{S}_l^1`$, with seed $F(\sigma,l)$.

The entry is the statement $`(\mathsf{par},\mathsf{tg},\mathsf{ct},\mathsf{com},(\mathsf{S}_l^2)_l)`$ and a proof, and $\mathsf{Ver}=\mathsf{Vf}$ is a consensus rule. A witness consists of any strings $(\mathsf{body},\mathsf{mac})$ of the right lengths, a payload $u$, and randomness on which this algorithm outputs the statement. So the proof does not show that anyone issued the address.

**Leaf test.** Suppose that a malicious entry could pass for Alice's while its pads failed to cancel. Her program would take it for her first entry, and her later payments in that node would go unseen. The commitment and the MAC prevent this. To test an entry, decrypt $\mathsf{ct}$ with $\mathsf{sk}$, giving $\mathsf{pt}'=(\sigma',\nu',h',\mathsf{mac}',u')$ and $\mathsf{salt}'$. The entry *passes* if these open $\mathsf{com}$ and $\mathsf{mac}'=F(k_m,h')$. The commitment ties what Alice decrypts to what the payer proved, and the MAC shows that the payer wrapped an address of hers.

### Tables and programs

**Tables.** The table of a node $I$ of level $l$ has a matrix $`a_0(I)\in\mathbb{Z}_{q_0}^{\kappa_0\times w}`$, an *offset* $o(I)$, and a sorted list $D(I)$ of $2^l$ strings in $`\{0,\ldots,7\}^w`$, one for each entry.

The wallet knows $s_l^Ta_0(I)$ exactly, but a builder gets it only with noise. So both round each coordinate to its top three bits, by $\mathrm{rd}(y)=\lfloor 8(y\bmod q_0)/q_0\rfloor$. A value near a boundary could still round two ways, so the builder first shifts all the node's values by an offset that keeps them clear of the boundaries. The wallet's label is

```math
\mathsf{lab}(I)=\mathrm{rd}(s_l^Ta_0(I)+o(I)),
```

and $I$ is *present*, for that wallet, if $\mathsf{lab}(I)\in D(I)$.

**The inner program.** Its long string $x_0(I)$ holds, in a fixed layout, the tables of all nodes strictly inside $I$ and the $(\mathsf{ct},\mathsf{com})$ of all entries in $I$. It holds nothing preprocessed, so the cost of preprocessing does not compound from level to level, and $|x_0(I)|=2^l\mathrm{poly}(\lambda)$.

Phase 1 is a *walk* down from $I$. At an internal node it goes to the left child if that is present, else to the right child if that is present, and otherwise stops. It tests a child of level $`j<l`$ by computing the label from $s_j$, and looking for it in the child's sorted list by binary search. At a leaf it runs the leaf test, and stops if the test fails. It outputs a bit that says whether an entry passed, and that entry's two pad seeds, $\sigma_1=F(k_d,(\nu',l))$ and $\sigma_2=F(\sigma',l)$.

Phase 2 has the constants $`\chi_0(\alpha)=(\bar{P}_{\alpha}^{(1)}\bmod Q_1,\ \bar{P}_{\alpha}^{(2)}\bmod Q_2)`$. It outputs $`\mathsf{Pad}_1(\sigma_1,\alpha)+\mathsf{Pad}_2(\sigma_2,\alpha)`$ after a pass, and $\zeta_l$ after a stop.

**The middle program** evaluates the inner key. Its phases are $`\mathsf{Ev}_1`$ and $`\mathsf{Ev}_2`$ of layer 0, on $x_1=x_0^{+}$ and $\chi_1=\chi_0^{+}$.

**The outer program** computes the output of the middle key. Its phase 1 is $`\mathsf{Ev}_1`$ of layer 1, on $x_2=x_1^{+}$. Its phase 2 runs $`\mathsf{Ev}_2`$ of layer 1 and computes that layer's $\mathsf{out}$, from the constants $`\chi_2=(\chi_1^{+},a_1(\alpha),H_{\alpha}^{(1)},\bar{P}_{\alpha}^{(1)})`$.

In each layer, phase 1 depends on $l$ and is padded to one depth for all levels, while phase 2 does not depend on $l$. All three layers use the same short input,

```math
\alpha=(\mathsf{dig}_0(x_0),\mathsf{dig}_1(x_1),\mathsf{dig}_2(x_2)).
```

Although the inner program computes the pads of the layers that evaluate it, these definitions are not circular. The digests depend only on phase 1, and the pads need only the seeds, $\alpha$ and the matrices $V$. The objects of phase 2 can be defined in the order

```math
V^{(1)},\ V^{(2)},\ \chi_0,\ \text{the inner }F_2,\ a_0,\ \chi_1,\ a_1,\ g_1,\ M_{g_1},\ H^{(1)},\ \chi_2,\ a_2,\ g_2,\ M_{g_2},\ H^{(2)}.
```

The hash $\mathsf{par}$ comes last, and no program contains it.

### Building and reading

**Build.** A builder handles a node $I$ after its children.

1. Compute what all the entries share: $x_0$, $x_1$, $x_2$, $x_2^{+}$, $\alpha$, $a_0(I)=a_0(\alpha)$, $\chi_2^{+}$ and $`H_{\alpha}^{(2)}`$.
2. For each entry $j\in I$, compute $`\mathsf{out}_j=\mathsf{out}(\mathsf{S}_l^2)`$ from that entry's key.
3. Let $o(I)$ be the least offset that Lemma 5 below allows, and let $D(I)$ be the sorted list of all $`\mathrm{rd}(\mathsf{out}_j+o(I))`$, keeping repeats.
4. Preprocess $x_0(I)$ and the table of $I$ as one DEPIR database. Let $\mathsf{rt}(I)$ be the Merkle root of the *preprocessed* cells, which are what a reader will receive.
5. Certify that $\mathsf{rt}(I)=\mathsf{Rt}(\text{entries of }I)$. The map $\mathsf{Rt}$ recomputes the whole subtree, and verifies no proof.

**Read.** For each node $I$ of the cover, the reader checks an opening of $\mathsf{hs}(I)$ against $\mathsf{ch}$, and checks the certificate. It then knows the root of that node's database.

To read one bit, it makes a fresh DEPIR query to *every* database of the cover, asking for index 0 in those that it does not need, so as not to show which one it wants. It derives the cell addresses from its query ciphertexts and sends them to the server. It aborts if the Merkle path of a returned cell fails. Otherwise it does the evaluation and the decryption itself.

A *probe* tests whether a node is present, by reading its $(a_0,o)$ and searching its $D$ in $L+1$ steps. A *fetch* reads the $(\mathsf{ct},\mathsf{com})$ of an entry. Each reads a fixed number of bits in a fixed order. The reader follows this schedule, whose order of probes and rule for dummies are fixed in $\mathsf{par}$.

1. Probe the nodes of the cover, and then both children of every present internal node. Let $k$ be the number of present leaves found.
2. Add dummy probes until there have been $`2L+2L\bar{k}\,\mathrm{ses}(k)`$. Abort if there have already been more.
3. Make $`\bar{k}\,\mathrm{ses}(k)`$ fetches, taking the present leaves first.
4. Output $(j,\Pi^{-1}(k_p,\nu'),u')$ for each of these leaves $j$ that passes the leaf test.

## F. Why the construction works

This section proves item 1 of the main theorem. We show that the tables are right unless one of four bad events occurs, that all sizes are polynomial, and that the real game is close to the ideal one.

### The tables are right

**Lemma 5 (offsets).** For each coordinate there is an $o\in[0,q_0/8)$ such that $`\mathrm{rd}(\mathsf{out}_j+o+e)=\mathrm{rd}(\mathsf{out}_j+o)`$ for all $j\in I$ and $|e|\le E$.

*Proof.* Rounding cuts $`\mathbb{Z}_{q_0}`$ into intervals of width $c=q_0/8$, so it suffices that $`(\mathsf{out}_j+o)\bmod c\in[E,c-E)`$ for all $j$. Each $j$ rules out $2E$ values of $o$, and $`2E2^l<c`$. ∎

Fix a seed, a valid ledger and a witness for every entry. An entry is an *own* entry if the address in its witness is an issued address of this seed. The bad events are these.

- *Bind*: an entry passes the leaf test with a $\mathsf{pt}'$ other than the plaintext of its witness.
- *Coll*: the body in a witness differs from an issued body with the same hash.
- *Forge*: a witness has $\mathsf{mac}=F(k_m,h)$, where $h$ is not the hash of a body that this seed had issued when the witness was fixed. In the games, a witness is fixed when the oracle makes the entry or $\mathsf{Ext}$ is run on it.
- *Plant*: for some node $I$ of level $l$ and some $j\in I$, we have $`\Vert\mathsf{out}_j-\mathsf{Ev}(\mathsf{K}_l)+\zeta_l\Vert<q_0/8+E`$, where $\mathsf{Ev}$ is taken on the data of $I$.

The last event says that an entry has in effect guessed the stop pad, as it must to plant a label where the walk finds nothing.

**Lemma 6 (exact presence).** Suppose that none of the four events occurs. Then the leaf test passes exactly on own entries. For every node $I$, the walk ends at the first own entry of $I$, or stops if there is none, and $I$ is present exactly when it holds an own entry.

*Proof.* An own entry is encrypted to an honest public key, so it decrypts to the plaintext and salt of its witness, and passes. Conversely, suppose that an entry passes. Then $\mathsf{pt}'$ is the plaintext of its witness (no Bind), $h$ is the hash of an issued body (no Forge), and the witness has that body (no Coll) with the issued $\mathsf{mac}$. So it is an own entry.

Now induct on the level $l$. At level 0 the walk is just the leaf test. At a higher level, presence is exact at both children. So the walk enters the first child that has an own entry, if either has one, and continues as that child's walk. It remains to decide whether $I$ is present. Put $y=s_l^Ta_0(I)$.

Suppose that the walk passes at entry $f$. Then $`\mathsf{Ev}(\mathsf{K}_l)=y+\mathsf{Pad}_1(\sigma_1,\alpha)+\mathsf{Pad}_2(\sigma_2,\alpha)`$, up to $E_0$. The witness of $f$ shows that its $`\mathsf{S}_l^2`$ is a swapped key with seed $\sigma_2$ for the issued $`\mathsf{S}_l^1`$, which has seed $\sigma_1$ and hides $`\mathsf{K}_l`$. The outer program computes $`\mathsf{out}(\mathsf{S}_l^1)`$ exactly, and the middle one computes $`\mathsf{Ev}(\mathsf{K}_l)`$ exactly. By Lemma 4(a), applied twice, the pads cancel and $`\Vert\mathsf{out}_f-y\Vert\le E`$. Lemma 5 then puts the label in $D(I)$.

Suppose instead that the walk stops. Then $`\mathsf{Ev}(\mathsf{K}_l)=y+\zeta_l`$, up to $E_0$. If $I$ were present, some $j$ would have $`\Vert\mathsf{out}_j-y\Vert<q_0/8`$, and Plant would occur. ∎

### The sizes are polynomial

Deeper circuits need larger moduli, and larger moduli make circuits deeper. Charging depth $\lambda$ for every arithmetic step breaks this loop, and lets us choose the parameters one after another.

**Lemma 7 (parameters and cost).** For large $\lambda$, all the conditions on the parameters can be met with sizes $\mathrm{poly}(\lambda,\ell)$, which we shorten to $\mathrm{poly}$. Put $1+\epsilon=(1+\epsilon_0)^3$. Then all of $\mathsf{Build}$ takes time and space $N^{1+\epsilon}\mathrm{poly}$. An address, an entry and $\mathsf{Ver}$ each cost $\mathrm{poly}$. A read from an honest server costs $(k+\bar{k})\mathrm{poly}$ in time, bits and rounds.

*Proof.* The walk has at most $L$ steps, each with one parallel read, one product and two searches, and then the leaf test. The pads need $F$ and three arithmetic steps. So a fixed polynomial $D_0$ bounds the depth of the inner program, and its phase 1 has $J_0=2\lambda+1$ output bits. With $`\hat{D}_i`$ as in Lemma 3, put $`\log q_0=(\hat{D}_0+2)\lambda+L+6`$, and work outward:

```math
\kappa_i=1+\lceil(\log q_i)^{1/\gamma}\rceil,\qquad J_{i+1}=J_i\tau(1+\mu_i\log q_i),
```

```math
D_{i+1}=2\hat{D}_i\lambda+3\lambda,\qquad\log q_{i+1}=\log q_0+(\hat{D}_{i+1}+2)\lambda+1.
```

The length of $\alpha$ is $d=\sum_iJ_i\tau\kappa_i\mu_i\log q_i$. None of this mentions $Q_1$ or $Q_2$. The long vectors $z$ and $\delta$ of the middle key are only hidden input, so they affect the width of $A_2$ and never $d$.

The depth of $g_1$ is at most $`\Delta_1=(\hat{D}_0+\hat{D}_1+4)\lambda`$, counting a product and a reduction each for $\chi_0$ and for $Y\Gamma$. By Lemma 1, that of $g_2$ is at most $`\Delta_2=(\Delta_1+\hat{D}_2+5)\lambda`$. Take a public prime $Q_i$ of $(d+1)(\Delta_i+5)\lambda+\log q_0+3\lambda$ bits, and $K_i=\lceil(\log Q_i)^{1/\gamma}\rceil$. Every size is now a fixed polynomial, so $\log^4S\le\lambda$ and $\log\omega\le\lambda$ for large $\lambda$. This justifies the charges and gives the hypothesis of Lemma 4(a). Also $w,\mu_i\le d\le n\le v$, as Section C requires.

Applying Lemma 3(a) three times gives $|x_2^{+}|\le 2^{l(1+\epsilon)}\mathrm{poly}\le 2^{8L}\mathrm{poly}$. Since $L\ge\log^2\lambda$, this is at most $2^{L'}$, so read gates can address every string. A node also needs $2^l$ evaluations, two matrices $`H_{\alpha}`$, a sort, one more preprocessing, and a certificate for at most $L$ times all this work. We sum over the $N/2^l$ nodes of each of the $L$ levels. For reads, $`\bar{k}\,\mathrm{ses}(k)\le k+\bar{k}`$. ∎

### The real game is close to the ideal one

**Theorem 8 (security).** The advantage in telling the real game from the ideal game is at most

```math
\begin{aligned}\varepsilon={}&\varepsilon_{zk}+\varepsilon_{ext}+\varepsilon_{cert}+\varepsilon_{bind}+3\varepsilon_{cr}+2\Sigma+(n_K+n_E)n_AL\,\varepsilon_{sw}\\&+n_K\varepsilon_{lwe}+n_E(\varepsilon_{hide}+\varepsilon_{prf})+(2n_R+3n_A^2+n_E\ell_p)2^{-\lambda},\end{aligned}
```

where

```math
\Sigma=n_Q\varepsilon_{pir}+n_K(3\varepsilon_{prf}+\varepsilon_{prp})+n_KL(\varepsilon_{lwe}+\varepsilon_{cpa}).
```

The simulator never aborts against an honest server. If $n\ge 3$ bounds all five counts, the largest coefficient is that of $`\varepsilon_{lwe}`$, which is $2n^2L+2nL+n\le 3n^2L$, and $2n+3n^2\le 5n^2$. This gives the bound in item 1.

*Proof.* We first make reads independent of the wallet's secrets, and then replace the three layers by dummies, from the inside out. Every game is efficient, since $\mathsf{Ext}$ is straight-line. Tables need no simulation: on any ledger, real or hypothetical, they are public functions of strings that the adversary holds.

*Game 1: simulate the proofs* of the entries that the oracle makes. This costs $`\varepsilon_{zk}`$.

*Game 2: answer reads by the ideal rule.* $\mathsf{Read}$ takes $k$ and its output from that rule, but still checks openings, certificates and paths. It asks for the indices that the real reader would ask for on the true $\mathsf{Build}(x)$, cut or padded to the schedule for $\mathrm{ses}(k)$. As witnesses we use the recorded ones for the oracle's statements, and extracted ones otherwise.

Let *Twin* be the event that two issued addresses have the same $h$. Let *Bad* be the event that, at some read, a false root is accepted, a false opening or cell is accepted, extraction fails, or one of Bind, Coll, Forge, Plant and Twin occurs for the reader's seed and the nodes under the cover. Without Bad, accepted cells are true, so DEPIR returns true bits. The own entries are exactly the entries for $i$: without Twin a body has one index, and without Forge an extracted address was issued before its extraction. So by Lemma 6 these are the present leaves. At most $kL$ internal nodes are present, the budget of probes is not exceeded, and the two readers act alike. So Games 1 and 2 differ by at most the probability of Bad in Game 2.

All simulated statements are still true. Direct reductions, which hold all the seeds, bound the first three kinds of failure together with Bind and Coll by $`\varepsilon_{cert}+\varepsilon_{ext}+\varepsilon_{bind}+\varepsilon_{cr}`$. We cannot yet bound Forge or Plant, because $k_m$ and $\zeta_l$ are inside every address. But these two and Twin can be tested efficiently from $F(k_m,\cdot)$, $\zeta_l$, the strings $`\mathsf{K}_l`$ and the witnesses, without any $s_l$ or $\mathsf{sk}$; a missing witness triggers none of them. So we carry the three tests along to Game 6, and pay for the intervening games a second time.

*Game 3: every query asks for index 0.* The DEPIR decryption keys are unused, and cell addresses and aborts depend only on the query ciphertexts and the server's answers. So this costs $`n_Q\varepsilon_{pir}`$. The reader is now the simulator.

*Game 4: each $`F(\mathsf{mk}_i,\cdot)`$ is a random function.* This costs $`n_K\varepsilon_{prf}`$. Distinct indices $\mathsf{id}$ have distinct $\nu$, so all of a wallet's keys and random strings are now independent and uniform. We draw them before $\mathsf{pp}$, assigning randomness to addresses in order of first use.

*Game 5: dummy inner keys.* For each $i$, and for $l=L-1,\ldots,0$ in that order, replace $`\mathsf{K}_l`$ by a sample of $\mathcal{K}$. At that step $s_l$ occurs only as the secret of $`\mathsf{K}_l`$, since the higher keys are gone and the lower keys hold only lower secrets. The hidden input $b$ is drawn before $A_0$ and is known to the reduction, which derives $`M_{g_1}`$, $`M_{g_2}`$ and all the other keys from $A_0$. So Lemma 3(d) applies.

*Game 6: ideal symmetric keys.* Now $k_d$, $k_m$ and $k_p$ are used only as keys, and we replace them by two random functions and a random injection. Games 3 to 6 together cost $\Sigma$.

Here we can bound the three events. The stop pad $\zeta_l$ is uniform and independent of everything else, and Plant puts each of its coordinates in a window of at most $q_0/4+2E\le q_0/2$ residues. So Plant has probability at most $n_RNL2^{-w}\le n_R2^{-\lambda}$. When $\mathsf{Ext}$ is run on an entry, the MAC of a hash not yet issued is independent of the adversary's view and of the witness, so Forge has probability at most $n_RN2^{-\lambda-L}$. Bodies contain independent uniform matrices $A_e$, so Twin has probability at most $`\varepsilon_{cr}+n_A^22^{-\lambda}`$.

*Game 7: dummy middle keys.* For each $i$, each $c\le n_A$ and each $l$, replace $`\mathsf{S}_l^1`$ in the $c$-th address of $i$ by a sample of $\mathcal{S}$. Its seed is uniform and used once. Its hidden input is the dummy that replaced $`\mathsf{K}_l`$, which we draw before $\mathsf{pp}$. By Lemma 4(c), this costs $`n_Kn_AL\,\varepsilon_{sw}`$.

*Game 8: uniform ciphertexts.* Each $`\mathsf{sk}_i`$ now occurs only in the vectors $p_e$, so LWE makes them uniform. The map $\varrho\mapsto(A_e\varrho,p_e\varrho)$ is then a universal hash, because distinct binary vectors differ by a unit in some coordinate. By the leftover hash lemma, the encryption of each bit is within $2^{-2\lambda}$ of uniform, on average over one key. For a key chosen after all have been seen, it is within $n_A2^{-2\lambda}\le 2^{-\lambda}$. The salt is then used nowhere else, so $\mathsf{com}$ can become a commitment to 0. After that $\sigma$ is used only as a key, and the outer seeds can become uniform.

*Game 9: dummy outer keys.* Number all the addresses by $c\le n_A$, and draw their samples from Game 7 before $\mathsf{pp}$. For each $c$, each $c'\le n_E$ and each $l$, replace $`\mathsf{S}_l^2`$ in the $c'$-th entry to address $c$. Going address by address fixes each hidden input in advance, as Lemma 4(c) requires. This costs $`n_An_EL\,\varepsilon_{sw}`$.

*Game 10: uniform $\nu$ and $\mathsf{mac}$* in each address. This costs $n_A^22^{-2\lambda}$, and Twin once more.

We have reached the ideal game. A sample of $\mathcal{A}$ has $L$ dummy keys of layer 1, and is otherwise uniform. A sample of $\mathcal{E}$ has a uniform $\mathsf{ct}$, a commitment to 0, and $L$ dummy keys of layer 2. ∎

The proof also works with the weaker notion of extraction of Dodis et al. (Section A), which gives the adversary no access to $\mathsf{Ext}$. Games 1 and 2 agree until Bad, so the probability that Bad begins with a failed extraction is the same in both. We bound it in Game 1, where $\mathsf{Ext}$ serves only to define Bad and no read uses its answers. A reduction guesses which of the at most $n_RN$ proofs in the ledgers read will fail, runs that game up to the guessed read, and outputs the proof. The reductions for the other events and the later games set up the NIZK themselves, so they can run $\mathsf{Ext}$.

Theorem 8 does not by itself show that a malicious payer's payments are found. From Game 8 on, the simulated statements are false, so the extractor that credits those payments in the ideal game has no guarantee. Part (a) below fills this gap. Parts (b) and (c) give privacy in its more familiar forms, and (d) covers a wallet whose random generator has been rolled back or cloned.

**Corollary 9 (what a wallet gets).**

(a) *Completeness.* Take an entry in the cover that the oracle made for $i$, or that the adversary made by running $\mathsf{Out}$, with any randomness, on an issued address of $i$. The probability that a read of $i$ does not abort, and yet omits this entry or gives it another payload, is at most $`\varepsilon+\varepsilon_{bind}`$.

(b) *Key privacy and unlinkability.* For a secret bit $\iota$, give the adversary one challenge: either $`\mathsf{Out}(i_{\iota},\mathsf{id}_{\iota},u_{\iota},\mathsf{tg})`$, or $`\mathsf{Addr}(i_{\iota},\mathsf{id}^{*})`$ at an index that is not otherwise asked for. Call an entry *marked* if it has the challenge statement or is for the challenge address. Later reads of $`i\in\{i_0,i_1\}`$ leave marked entries out of their results. Such a read is refused unless $`\mathrm{ses}(k')=\mathrm{ses}(k'+k^{*})`$, where the cover has $k'$ unmarked entries for $i$ and $`k^{*}`$ marked entries, as counted by reads of both seeds from an honest server. Then the advantage in guessing $\iota$ is at most $2\varepsilon$, with $\varepsilon$ taken at three times the number of reads.

(c) *Private reads.* Let two seeds read the same cover of one ledger, with the same rounded count. The server can tell which is reading with advantage at most $2\varepsilon$.

(d) *Replayed randomness.* Let $\xi$ be a secret random string that may be used more than once, and derive all the randomness of an entry as $F(\xi,H(\mathsf{par},\mathsf{addr},u,\mathsf{tg}))$. Then equal inputs give the same entry, and different inputs give independent randomness, up to $`\varepsilon_{prf}+\varepsilon_{cr}`$. The same holds for the secrets of one seed under two values of $\mathsf{par}$.

It also holds for a read that follows the schedule in $\mathsf{par}$, if its $c$-th query, for index $i$ in the database of node $I$, has randomness $F(\mathsf{mk},H(\mathsf{par},\xi,\mathsf{ch},\mathsf{cov},c,I,i))$. No random string then serves two indices. A replay with the same $(\mathsf{par},\xi,\mathsf{ch},\mathsf{cov})$ repeats the session, up to an abort, and the server sees that it is a repeat.

*Proof.* (a) Go to Game 2, without Bad. The adversary's witness and the game's witness open the same $\mathsf{com}$, so they have the same $\mathsf{pt}$ or break binding. The body in the game's witness then hashes to the issued $h$, and so is the issued body (no Coll).

(b) The challenger is itself an adversary for Theorem 8. In the ideal game, $\iota$ affects none of the challenge, $k'$, $`k^{*}`$, the refusals, the views and the results. Part (c) is proved in the same way.

(d) Different inputs reach the PRF as different strings, unless $H$ collides. Without Bad, and before an abort, the indices of a read are a function of the seed, the true data and the schedule. So two reads repeat all their queries or none. ∎

Theorem 8 survives replayed randomness. Let the reads' inputs to $F(\mathsf{mk},\cdot)$ carry a name of their own, so that they differ from the inputs that derive keys. Let the oracles draw their randomness as in (d), from $n_{\xi}$ uniform strings of $\lambda$ bits, with the adversary naming the string for each call. Then Theorem 8 holds with $`n_{\xi}\varepsilon_{prf}+3\varepsilon_{cr}+n_{\xi}^22^{-\lambda}`$ added, for an ideal game that repeats its answer to a repeated $\mathsf{Out}$ and tells the simulator which reads repeat. To see this, move Game 4 to the front. Then index the reads' randomness by the unhashed inputs, with each $\xi$ replaced by its number, and stop if two ledgers have one digest. Now each $\xi$ is used only as a key, so make $F(\xi,\cdot)$ random and index it by unhashed inputs too. The other games follow. From Game 2 on, a repeated read reuses the queries of its earlier runs, which changes nothing without Bad. Removing the stop at the end costs the third $`\varepsilon_{cr}`$.

The refusal in (b) is necessary, because our scheme is open to a simple attack. Suppose that a payer wants to know whether some entry paid Alice, who has no other receipts in the range that she reads. The payer fills her padding with $\bar{k}$ dust payments. Her session now grows exactly if that entry is hers, and a colluding server sees whether it does. Against a payer and a server together, a recipient's privacy is worth only the price of $\bar{k}$ entries. The effect also lasts, since every later read of the whole ledger includes those entries. A wallet could read a shorter range, but that needs a cache and shows the range to the server.

## G. The lower bound, and why DEPIR is needed

### Short reads leak the count

Could a better scheme keep its reads short and hide the count entirely? It cannot, if it returns the set of receipts and a payer can see the length of a wallet's read. To show this, we allow the scheme any setup, helpers, preprocessing and interaction, and count only the bits that one wallet receives.

Take two wallets and $N$ slots, each holding one entry. An *assignment* $\varphi$ is a set $S$ of slots, with a payload in $`\{0,1\}^{\ell}`$ for each. In the experiment $X(\varphi)$, the slots of $S$ pay wallet 0 with these payloads, and the other slots pay wallet 1. So in $X(\emptyset)$, wallet 0 is unpaid.

Let $\omega$ collect all the randomness: that of the setup, keys, payers, helpers and oracles, the payloads to wallet 1, and the reader's own state and randomness. Its distribution does not depend on $\varphi$. Wallet 0 receives a bit string $\mathsf{tr}$, which includes the chain digest and anything signaled by timing, and outputs $\mathsf{dec}(\omega,\mathsf{tr})$. Its download is $R=|\mathsf{tr}|$.

Fix a length $r$, in bits, and a family $\Phi$ of assignments, all with $|S|\le\tau$. We ask two things of the scheme.

- *Error $\eta$.* For $\varphi$ uniform in $\Phi$, wallet 0 outputs $\varphi$ except with probability $\eta$.
- *Privacy $\varepsilon_K$.* Take any member of $\Phi$, restricted to any subset of its slots. Removing one slot from $S$ changes $\Pr[R\le r]$ by at most $\varepsilon_K$.

The second follows from key privacy, with challenge payloads that may differ, against an observer who holds both addresses, makes all the other entries, and sees the length of one read that it knows to be wallet 0's.

**Theorem 10 (lower bound on downloads).** In $X(\emptyset)$,

```math
\Pr[R\le r]\le\frac{2^{r+1}}{|\Phi|}+\eta+\tau\varepsilon_K.
```

*Proof.* Fix $\omega$. Fewer than $2^{r+1}$ strings have length at most $r$, so fewer than $2^{r+1}$ assignments can have both $R\le r$ and a correct output. Hence $\Pr[R\le r]\le 2^{r+1}/|\Phi|+\eta$ on average over a uniform $\varphi\in\Phi$. Now remove the slots of each $\varphi$ one at a time. We reach $\emptyset$ in at most $\tau$ steps, and each changes the probability by at most $\varepsilon_K$. ∎

The observer need not know which step leaks most. It can draw $\varphi$ and the step at random, and get the average advantage.

Different families $\Phi$ give the bounds for a hidden count, for a short read, and for a padded count.

**Corollary 11 (cases of the lower bound).** Let $s>0$, and let $R$ be the download of an unpaid reader.

(a) *A hidden count.* Take all assignments. Then $R>N\log(1+2^{\ell})-s-1$, except with probability $2^{-s}+\eta+N\varepsilon_K$. This is about $N$ bits with no payload, and about $N\ell$ with long payloads. So when the count is hidden, the download of a scan is optimal up to the expansion of its ciphertexts.

(b) *A short read.* Take the assignments with exactly $\tau$ slots. Suppose that $R\le r$ with probability $\pi$, and that $\log\binom{N}{\tau}+\tau\ell\ge r+s+1$. Then $\varepsilon_K\ge(\pi-\eta-2^{-s})/\tau$, for an observer who pays wallet 0 fewer than $\tau$ times besides the challenge. The choice $\tau=\lceil(r+s+1)/(\ell+1)\rceil$ suffices, if it is at most $N/2$.

(c) *A padded count.* Suppose that the scheme is private only among counts $k\le\bar{k}$, as in Corollary 9(b). Then $R\ge\log\binom{N}{\bar{k}}+\bar{k}\ell-s-1$, except with probability $2^{-s}+\eta+\bar{k}\varepsilon_K$. For $\bar{k}\le N/2$, the bound on $R$ is at least $\bar{k}(\ell+1)-s-1$.

(d) *Correctness for single payments.* Let $\ell=0$, and write the output as one bit per slot. In place of error $\eta$, suppose only that bit $j$ is wrong with probability at most $\eta_1$ when $`S\subseteq\{j\}`$. Suppose also that removing a slot other than $j$ changes the distribution of bit $j$ by at most $\varepsilon_K$, as privacy requires if payers see which payments are credited. Then Theorem 10 holds with $\eta=N(\eta_1+\tau\varepsilon_K)$.

*Proof.* In (a), $|\Phi|=(1+2^{\ell})^N$. In (b), and in (c) with $\tau=\bar{k}$, we have $|\Phi|=\binom{N}{\tau}2^{\tau\ell}$ and $\binom{N}{\tau}\ge(N/\tau)^{\tau}$. For (d), remove all slots other than $j$, and then take a union bound over $j$. ∎

Random padding shows that (b) is tight up to a factor $\mathrm{poly}(\lambda)$. Let the reader of Section E size its session for $k+k'$ receipts, with $k'$ uniform in $`\{1,\ldots,\bar{k}\}`$. An unpaid read then costs at most $`\bar{k}\,\mathrm{poly}(\lambda)`$. As long as reads find the right $k$, moving one payment shifts the length of one read by statistical distance $1/\bar{k}$, at every count. But the leak grows with repeated reads: the shortest of $m$ reads with independent $k'$ shows $k$, except with probability $(1-1/\bar{k})^m$. [Patel, Persiano, Yeo and Yung](https://eprint.iacr.org/2019/1292) likewise relax volume hiding to differential privacy, so that the cost of a query follows its own volume and not the largest.

The payload length $\ell$ counts only bits that a payer chooses freely and that the reader must output. The randomness of a *note*, or coin, does not count if it is derived from a shared secret or from consensus data, and a payer can choose amounts freely only if it can fund them. So $\ell=0$ is the only case that does not depend on the scheme.

Whenever the length of a read is seen, the theorem applies to detection keys, registered inboxes, per-sender tags and trusted helpers alike. It does not cover reads that return less than the set of receipts (a balance, say), keys that nobody else can pay, payments that are delivered late, or sessions that cannot be attributed to a wallet. To see why attribution matters, let each of the two wallets split its read into $1+k$ anonymous sessions of one size, in the same window of time. Moving a payment between the wallets then leaves the total unchanged, timing aside.

### Detection implies DEPIR

Our construction uses DEPIR, and any scheme with the same guarantees gives a form of it. In *secret-key* DEPIR, the client preprocesses the database itself and keeps a short secret key for its queries. The idea is to invent one wallet for each position of the database, and to pay it the item stored there. [Fisch, Liu, Tromer and Wang](https://eprint.iacr.org/2026/910) take the analogous step from OMR to PIR.

**Proposition 12 (DEPIR from detection).** A scheme with the guarantee of Theorem 8 at $\bar{k}=1$, together with a PRF, gives multi-round secret-key DEPIR with a stateless client. Preprocessing costs $N$ entries and one run of $\mathsf{Build}$, and a query costs one read. The error is at most $`\varepsilon+\varepsilon_{prf}`$, and the advantage against privacy is at most $`2\varepsilon+2\varepsilon_{prf}`$, with $\varepsilon$ taken at $n_K=n_A=n_E=N$, at $n_R$ the number of queries, and at the $n_Q$ of those reads.

*Proof.* Put $`\mathsf{mk}_i=F(k_0,i)`$, post $`\mathsf{Out}(\mathsf{Addr}(\mathsf{mk}_i,0),\mathsf{DB}[i],i)`$ at position $i$, and build. The client keeps $(k_0,\mathsf{ch})$, and queries position $i$ by reading with the seed $`\mathsf{mk}_i`$. With the seeds made uniform, this is the real game. In the ideal game the result is $\mathsf{DB}[i]$, and every view is simulated from the same rounded count, 1. ∎

The known limits on black-box DEPIR stop short of this case. [Lin, Mook and Wichs](https://eprint.iacr.org/2025/552) show that black-box use of generic primitives does no more for secret-key DEPIR than one-way functions do, and they rule out black-box schemes with two rounds and a passive server. [Hoover, Persiano and Yeo](https://eprint.iacr.org/2026/1384) rule out black-box public-key DEPIR whose preprocessing makes no oracle queries. Neither result excludes a multi-round, secret-key scheme. It matters that the preprocessing of Proposition 12 does not depend on the number of queries. For a number fixed in advance, [Canetti, Holmgren and Richelson](https://eprint.iacr.org/2017/568) need only one-way functions, with server storage linear in that number plus the size of the database.

## H. Numbers

### The lower bound at real sizes

With one entry per transaction, a day has $N=8.64\cdot 10^6$ entries at 100 transactions per second, and $N=4.32\cdot 10^9$ at 50,000. We take $s=40$, and the figures are in [the script's output](../../code/delivery/keyless-message-detection/lower_bound.out).

The first two rows of the opening table come from Corollary 11(a), with $\ell=0$ and $\ell=256$. They need $N\varepsilon_K$ to be small, so $\varepsilon_K$ must be well below $2^{-23}$ at the lower rate and $2^{-32}$ at the higher. The third row comes from part (c), which gives 2,190 and 2,262 bytes at $\bar{k}=64$. The last row takes each transaction to be one of the cell design's identical units, from which a scan reads 1,784 bytes, by Section G of [the page on its scanning wallet](../wallets/scan-stateless-wallet.md).

For the 10 MB example we apply part (b) to an observer who makes only $\tau$ entries. These are all the slots, and the rest of the ledger's traffic goes into $\omega$. The condition becomes $\tau\ell\ge r+s+1$, which gives $\tau=312{,}501$ for 32-byte payloads. If $\pi-\eta$ is near 1, the advantage is at least about $1/\tau\approx 2^{-18}$. The bound is stronger for shorter reads. At 10 kB the same calculation gives $\tau=313$ and about $2^{-8}$.

Published OMR schemes already come fairly close to these bounds in download. One scheme of [Liu and Tromer](https://eprint.iacr.org/2021/1256) detects payments with 4.5 bits per entry, at a false-positive rate of $2^{-21}$ per entry, against the 1 bit of Corollary 11(a). Their compact scheme has a download that is quasi-linear in $\bar{k}$ and polylogarithmic in $N$, much as in part (c).

Corollary 11(a) asks for the exact set, while that false-positive rate gives a uniform assignment about 2 false hits on average at the lower load, and 1,030 at the higher. The counting argument can allow for them. If the output need only be within $2^{-11}N$ slots of $S$, the first term of Theorem 10 is multiplied by $\sum_{i\le 2^{-11}N}\binom{N}{i}\le 2^{0.0061N}$, the number of sets that are so close to one output. This takes 0.6% off the bound at $\ell=0$. With their false-negative rate of $2^{-30}$, the output is farther from $S$ with probability below $2^{-10}$, by Markov's inequality, and this probability takes the place of $\eta$.

What remains linear is the server's work. For $2^{19}$ messages of 612 bytes and a cap of 50 receipts, [Fisch, Liu, Tromer and Wang](https://eprint.iacr.org/2026/910) report about 25 s and 4 MB per recipient for their scheme, and over 1,250 s and 260 kB for that of [Lee and Yeo](https://eprint.iacr.org/2024/1814). Scaling the 25 s linearly, we estimate that a day's ledger takes a server about 7 minutes per wallet at the lower rate, and 2.4 days at the higher. All that our construction gains is sublinear server work per read, and no key to upload. The encrypted key sits on chain instead, in every entry.

### The size of the construction

To show the scale of the construction, [we evaluate](../../code/delivery/keyless-message-detection/sizes.py) the recurrences in the proof of Lemma 7 with $\lambda=128$, $L=64$ and ASHE-FHE ciphertexts of $2^{12}$ bits. The parameters are not sized for a security level, and each choice below favors the construction. An arithmetic step on $S$ bits is charged depth $\log S$, in place of the $O(\log^4S)$ of Section A. One homomorphic gate costs depth $c$, where Lemma 3 has $3\tau^2$. Each lattice dimension, such as $K$, is 32 times the logarithm of its modulus, which for $\gamma\le 0.8$ is less than Lemma 7 asks, and $\rho=1$. Of an address or an entry, we count only the vector $z$ of one swapped key.

| Depth factor $c$ | Matrix $a_0$ of a table, in bits | Address, in bits per level | Entry, in bits per level |
|-|-|-|-|
| 1 | $2^{58}$ | $2^{4726}$ | $2^{4859}$ |
| $2^6$ | $2^{71}$ | $2^{6358}$ | $2^{6528}$ |
| $2^{10}$ | $2^{79}$ | $2^{7431}$ | $2^{7647}$ |

To see where such numbers come from, take $c=2^6$. The three values of $\log q_i$ are about $2^{29}$, $2^{44}$ and $2^{59}$. Each layer turns every output bit of phase 1 into a ciphertext and its encodings, all of which the next layer's phase 1 must output. So the lengths multiply, and $\alpha$ has $d\approx 2^{519}$ bits. The norms of Lemma 1 are exponential in $d$, which takes $\log Q_1$ and $\log Q_2$ to about $2^{575}$ and $2^{591}$. Finally, $n=K\log Q=32(\log Q)^2$, so $z$ has $16n^5\log Q=2^{29}(\log Q)^{11}$ bits. Even a single swap, with $d=128$ and a circuit of depth 0, needs more than $2^{206}$ bits for $z$.

Lemma 7 itself needs a far larger $\lambda$. At $c=1$, $\log S$ runs from 124 to about 3,900 and $\log\omega$ is about 2,600, so neither $\log^4S\le\lambda$ nor $\log\omega\le\lambda$ holds. The bound $|x_2^{+}|\le 2^{L'}$ in its proof can fail too: at $c=2^6$, one tree in each layer already gives $x_2^{+}$ more than $2^{690}$ bits for a node of level 63, against $L'=576$.

The table leaves out the price of $\epsilon$ and of the setup. Take $p$ as in Section A. At $\epsilon_0=1$, where Lemma 7 bounds $\mathsf{Build}$ only by $N^8\mathrm{poly}$, we have $p>2^{18}$ and a degree bound above $2^{23}$. In the scheme of Lin, Mook and Wichs the ciphertext modulus alone has more bits than the degree bound, so $2^{12}$ bits is far too few. The exponent 2 in place of 8 takes $p>2^{70}$, and 1.5 takes $p>2^{126}$. The proof of Lemma 1 computes $`M_{g_2}`$, once at setup, from tables of $(nv)^3=8n^9$ integers, more than $2^{7900}$ at $c=1$.

At $\bar{k}=64$, the shortest read makes $2L+2L\bar{k}=8{,}320$ probes, and each probe reads a whole matrix $a_0$, one bit at a time. At $c=1$ that is more than $2^{71}$ DEPIR queries to each database of the cover. Even at one bit per query, this is more than the scan in the opening table reads from $2^{57}$ transactions. At $c=2^6$ that figure is $2^{70}$, so the read is longer than that scan on every ledger that $L=64$ allows.

The advantages in Theorem 8 are against adversaries with at least the running time of the whole game, which includes writing out an address. At these sizes that is time enough for exhaustive search at the key and digest lengths of profiles P1 and P2. This is why the bound is vacuous there.

## I. Scope and relations

### Delivering notes: a sketch

So far a payload has been any string. To deliver notes in a shielded pool, we would add these rules.

- The payer makes the note commitment first, and includes it in $\mathsf{tg}$. Consensus requires commitments to be unique.
- The transaction's signature covers the entry. Otherwise anyone could swap in another valid entry under the same tag.
- A wallet credits a note only if its entry passes the leaf test and its opening matches the wallet's own *payment key*, the key to which its notes are made out. This applies whether the note arrives by a read, by a scan or out of band. Otherwise a junk $\mathsf{mac}$ would make a note that a scan finds and a read does not.
- A wallet draws its address indices at random, since it cannot keep a counter. Any payment key in an address needs its own unlinkability.

Issuing an address needs $\mathsf{mk}$, so $\mathsf{mk}$ plays the part of Zcash's incoming viewing key. But its holders can do more than view. They can plant labels, which lead the walk away from real payments and hide them.

An address is valid for only one value of $\mathsf{par}$. Each $`\mathsf{S}_l^2`$ must be kept at least until its node of level $l$ is built, and a wallet has to scan whatever the finished tables do not yet cover.

### Invalid chains

The reader relies on validators to check the entries' proofs. On a chain where they are not checked, our scheme loses both completeness and key privacy. Suppose that an attacker wants to know whether an entry $e$ paid Alice. It pays Alice with an entry $f$, and places a copy of $e$ before it, both inside one node. Let $I$ be the smallest such node, of level $l$, and suppose that $I$ does not hold $e$ itself and that no entry for Alice precedes the copy in $I$. The copy keeps $\mathsf{ct}$, $\mathsf{com}$ and the keys below level $l$. In $`\mathsf{S}_l^2`$ the attacker changes $\delta$, so that the output moves by $q_0/2$ in some coordinate. It can do so because $\alpha$ does not depend on the keys of level $l$, and the output is affine in $\delta$ up to rounding.

If $e$ did not pay Alice, the copy fails her leaf test, her walks end at entries of her own, and she finds $f$. If $e$ did pay her, the copy passes, its pads cancel below level $l$, and her walk from $I$ ends at the copy. The copy's output now misses her label. That of $f$ is the label plus the difference of the two entries' pads, and misses it too unless the pads nearly agree in all $w$ coordinates. So $I$ is not present, and a read whose cover lies at or above $I$ omits $f$ without aborting. The attacker sees whether its payment is credited. Certificates that checked the entries' proofs would prevent this, but they would be recursive proofs, which are outside our analysis.

### How the construction escapes our other lower bounds

Our [lower bounds for stateless wallets](../wallets/memoryless-wallet-barriers.md) show that several natural kinds of index cannot replace a scan. With random tags the construction is in their setting, since a payment is one message, no helper holds a secret, and no payee registers. But its index is of none of those kinds.

- Theorem 7(c) there covers indexes that place each entry in a few cells, using only that entry, its position and an independent salt. In its own notation, it says roughly that if at most $\kappa$ entries affect each cell, then a reader must look at $t$ cells with $t\kappa\ge N/2$. Here the string that an entry contributes to $D(I)$ depends on the whole node. And every entry of $I$ affects $a_0(I)$, so the largest node gives $\kappa\ge N/2$, and the inequality holds trivially.
- Theorem 9 there covers readers whose probes are fixed by their key. Ours makes many adaptive probes.
- Proposition 10 there supposes that a payer can compute the payee's label on every node that contains the payment. Here, as far as we can see, it can do so only where its entry is the payee's first.

The construction also limits how far those bounds can extend. Take $k+\bar{k}$ below a fixed power of $\lambda$, and $N$ a much larger power. Under the assumptions of Section A, no bound of the form $t\ge N^{\Omega(1)}$ then holds for adaptive readers that show their rounded count, if a cell may depend on most of the ledger. With the count hidden, Corollary 11(a) gives about $N$ bits.

The tables cannot be made smaller when payees repeat, which is an analogue of Corollary 3(a) there. By Theorem 8, the probability that an efficient pruning of the tables fits in a given size is within $2\varepsilon$ of its value when all honest entries go to different seeds, with $\varepsilon$ taken at the counts of that case.

Our [reverse lookup](reverse-lookup-labels.md) also runs an encrypted search on a table, to show that a note is unspent, and its non-adaptive form also implies secret-key DEPIR. There a helper holds the search keys in the clear, and learns of each match through a lock that opens on the right key. Here no secret key leaves the wallet unencrypted, and no lock is needed.

### What Lean checks

[The Lean file](../../lean/delivery/keyless-message-detection/) proves Theorem 10 and Corollary 11(a) for uniform randomness on a finite set (`download_bound`, `hidden_count`), Lemma 5, three of the identities in the proof of Lemma 1, and those of Lemma 2. It also proves the induction over the tree in Lemma 6, given an exact leaf test and that a node is present exactly when the walk from it finds an entry. The norms and depths, the parameters and all the games are argued on this page.
