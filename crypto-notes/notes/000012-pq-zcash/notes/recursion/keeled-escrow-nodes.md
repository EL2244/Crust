# Merging at any depth with encrypted witnesses and keels

In Tachyon, anyone can merge the proofs of many transactions into one, merge the results again, and throw the old proofs away. Can hash-based proofs do this under a security theorem that holds through all the levels?

The obstacle is the challenge hash. A proof that verifies another normally recomputes its Fiat–Shamir challenges in a circuit, and a hash that a circuit computes is no longer a random oracle ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728)). So recursive designs [assume that witnesses can be extracted](../../07-recursion.md).

[Our construction with registered keys](registered-escrow-leaves.md), which we call the *base page*, avoids that assumption by using two hashes. Circuits compute an ordinary hash $H$. Challenges come from an oracle $G$ that no circuit calls: a prover leaves a short digest of each round on chain, and validators derive the challenges themselves, as [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) do for a proof's first challenge. But the base page merges only once, and every wallet must first register a key.

Here we remove both limits. Proofs merge at any depth, and leave 181 to 183 bytes on chain per transaction under heavy load. Given correct circuits, we prove about 100 bits of soundness for the proof system against classical attackers, the only kind that our proofs here cover. The price is that a wallet uploads about 2.6 MB, and that validators read 14 to 40 kB for every merge ever made. The sizes are computed from the specification below, and the times are estimates from measured parts.

## The idea

The security proof needs an *extractor*, an algorithm that runs the attacker, sees its queries to $G$ (the *query log*), and recovers a witness for every transaction. Ordinarily it would read each witness from the queries that built the prover's Merkle trees. But a circuit has to check our trees, so they are built with $H$ and leave nothing in the log. We force what the extractor needs into the log in two other ways.

### A sixth share

Each wallet proof encrypts its witness under a key of its own, and proves that it has done so. The extractor then needs only the ciphertext and the key.

Take the key first. Suppose that the wallet hides it as the slope of a line $\mathsf{f}$ with a random intercept. For each of many points $c$ it hashes the *share* $\mathsf{f}(c)$ under $G$ to a short *tag*, and it commits to the table of tags. The challenge picks one point, the wallet reveals that share, and the verifier checks its tag. One point of a line says nothing about its slope. But unless the wallet was lucky, it had to hash more than one share to be ready, and two points give the line. So the public sees one share, while the extractor sees two.

With a line, luck comes too easily: a cheater hashes one share and hopes that it is picked. So we make the key the leading coefficient of a polynomial of degree 5, and reveal five of 2.9 million shares. To keep a sixth out of the log, a cheater must now guess all five points, or guess the 22-bit tags of those that it missed. For a given polynomial and table, that succeeds with probability below $2^{-100}$ (Lemma 4).

The five shares take 100 bytes on chain, but most of this can be put to use. The polynomial's lower coefficients only have to look random, so they can hold an encrypted *payload* of 85 bytes. We use it for the *sender's log*, the account of a payment that a wallet leaves on chain for itself in [the registry design](../systems/registry-specification.md), one of our hash-based ledgers.

Who can decrypt a witness? The extractor exists only in the security proof, no authority holds a key, and aggregators see ciphertext. But the secret that reads the payload also gives the witness key. So someone who has been given that secret, to view the sender's log, learns the witness if they also hold the proof that the wallet uploaded. What they can learn of it from the chain alone is an open question (Section F).

### The keel

An aggregator now proves that it has seen, say, 1,024 valid wallet proofs. We call such a merge proof a *node*. The wallet proofs are then dropped, and their ciphertexts with them. How does the extractor get those?

We make the aggregator pass them through $G$. It gathers the ciphertexts and the inputs of all the hash calls that it proves, some 415 to 481 MB. It encodes them with a Reed–Solomon code of rate 1/4, and commits to the codeword with Merkle trees under $G$. A challenge opens 87 positions, and validators check those paths themselves. The node proves only that the opened values match the encoding of its data, which is a linear claim and needs no call of $G$.

If a little over half of the true codeword (33/64) went into those trees, the extractor recovers the data from the log by list decoding. If less did, all 87 opened values match with probability at most $2^{-83}$, and a proof of work on the challenge brings this to $2^{-105}$ per query. These openings are the node's *keel*, and they stay on chain with its digests. The bulk of the proof is its *body*.

Both ideas build on earlier ways to force a polynomial through an oracle. [Kondi and shelat](https://eprint.iacr.org/2022/393) use one to aggregate signatures, and [Ganesh et al.](https://eprint.iacr.org/2022/1618) put one beside a succinct proof that the polynomial encodes the witness, which is the idea behind the keel. [Badertscher et al.](https://eprint.iacr.org/2024/1549) encrypt the witness under a fresh key that is shared inside the polynomial.

### Covers

A node over wallet proofs is a *leaf node*. A *cover* is a node that proves that the bodies of other nodes are valid, after which those bodies can be deleted. Validators derive the children's challenges and check their keels, so a cover, too, has only calls of $H$ to prove. Every bit of a child's body is an input to one of these calls. So the cover's own keel puts the deleted bodies into the query log.

| Proof | What it checks | What stays on chain | What goes once it is merged |
| --- | --- | --- | --- |
| Wallet proof | one transaction | two digests and five shares, 148 bytes | the upload, 2.5–2.6 MB |
| Leaf node | 1,024 wallet proofs | digests and keel, 32–33 kB | its body, 2.5–2.8 MB |
| Cover | eight leaf nodes and an older cover | digests and keel, 17–18 kB | its body, 0.7 MB |

The extractor reads from the top down, in a single run. It is given the body of the newest cover, decodes the bodies of its children from the log, and continues until it reaches the ciphertexts. Then the sixth shares give the keys.

It remains to show that this reading rarely fails. Since trees under $H$ are merely collision resistant, that takes rewinding, and rewinding level by level would multiply the losses. Instead we look only at the first place where reading fails, which is one node, or one wallet proof and its leaf node. Everything above it was read correctly, so we hold that node's body, and can rewind the attacker to the challenges at that place. We never rewind to a cover above it, so depth enters the bound only through running time.

## What it gives and costs

Theorem 1 (Section E) says that an attacker on the ledger does little better than one who must hand over a witness for every transaction, and who is given the extractor's running time as well. We estimate the extractor's decoding at $2^{93}$ steps for the longest chain allowed. The theorem holds at any depth, even for a validator who joins late and never sees a covered body. It assumes that $G$ is a random oracle, that $H$ resists collisions and multi-collisions, and that the circuits are correct (hypothesis FC). [A companion page](../quantum-proofs/keeled-merges-quantum-game.md) treats covers with keels against quantum queries.

Our bit counts are for the *proof layer*, that is, for the gap between those two attackers. With that decoding time, our bound on the gap reaches 1/2 at about $2^{100}$ work, and $2^{-20}$ at about $2^{82}$. At $2^{60}$ queries, which honest parties alone make for $2^{37}$ wallet proofs, it is $2^{-32}$ or $2^{-40}$, depending on the form of the hash assumption.

The table compares this with *plain recursion*, in which circuits compute the challenge hash. That column is measured in Section J of the base page, except for the on-chain bytes, which are an estimate. For this page we [compute the sizes](../../code/recursion/keeled-escrow-nodes/) and estimate the times (Section H). On-chain bytes are for blocks of 8,192 transactions, which fill one cover of eight leaf nodes.

| | Plain recursion | This page |
| --- | --- | --- |
| Extraction | assumed | argued on paper, about 100 bits |
| On-chain bytes per transaction | under 1, and the sender's log | 181–183, with the sender's log |
| Newest proof | 52–182 kB | 0.7 MB, until it is covered |
| Upload | 88 kB | 2.5–2.6 MB |
| Wallet's time | 0.24 s | 1.3 s |
| Aggregator's time per transaction | 123 ms, and 3.4 ms to check the upload | 179–215 ms, and 26 ms to check the upload |
| Validator's time | 18–21 ms per proof | 25–30 ms per node, and 15 µs per transaction |

Without the 85 bytes of the sender's log, ours come to 96 to 98, and matching transactions to their places in nodes adds about 3. These figures need heavy traffic, since even one full leaf node per block is 14 transactions per second. With one such node per cover a transaction takes 192 to 195 bytes, and with nodes of 128 wallet proofs it takes 357 to 467. A full node also has the aggregator working on about 30 GB of codewords. And since keels stay, merging lets us prune, but does not make validation sublinear.

Theorem 2 (Section F) shows that wallet proofs can be simulated, if $H$ is also pseudorandom and the wallet's keys are uniform and secret. Given correct circuits, this holds even when the attacker controls the random numbers that the wallet draws for each proof, provided that no two prover programs share a build name. The witness key has 160 bits, so a quantum search for it takes about $2^{80}$ steps, and a 256-bit key costs 60 more bytes on chain. Over $2^{37}$ proofs, the key's term in our classical bound gives 91 bits before constants by a hybrid argument. It gives about 126 bits if the hash's security claim is applied to all the proofs at once and each statement is proved once. Whatever the attacker's work, two proofs under one key may derive the same polynomial. Over that many proofs this adds at most $2^{-84}$ times the largest number of proofs that share a key. Privacy of a whole ledger built on these proofs is an open problem.

Could much less stay on chain? Section G gives lower bounds for digests and keels, each in a restricted model. For example, Theorem 4 suggests that a black-box reduction to collisions or multi-collisions needs digests of 22 or 23 bytes at our parameters, against the 24 of our wallet proofs.

## A. The model, and what we take from the base page

We keep the base page's notation, its non-interactive wallet protocol (mode N there) and the interactive protocol behind its block proof. We replace its registered keys, and its way of making the block proof non-interactive. Lemmas 8 to 11, Fact M and Theorems B1, B2, D1 and F1 are always those of the base page. Its Lemmas 1 and 2 are cited with the words "of the base page", since this page has lemmas of its own with those numbers. Logarithms are to base 2.

### The two hashes

$G$ is a random oracle that is never evaluated inside a proved statement. A real instance needs a function that no circuit contains, such as BLAKE2b. Each query names a *domain* (the base page calls it a tag), and different domains give independent oracles, each uniform on its own set of answers. Every domain contains an identifier id of the network and of all parameters.

Three public strings are drawn from $G$ before the run, and validators compute them for themselves: $`\mathrm{crs}\in\{0,1\}^{512}`$, the bit matrix $\mathsf{S}$ with which the base page salts Merkle leaves, and a vector $\mathsf{u}$ of 57 elements of $GF(2^{16})$. All the other domains below are *proof domains*.

An answer that carries a challenge may begin with $b$ *zero bits*. The prover *grinds*, varying a nonce until these bits are all zero, so each attempt at a lucky challenge costs about $2^b$ queries.

$`H_{\sigma}(\mathrm{dom},\cdot)`$ is TurboSHAKE256, the sponge on twelve-round Keccak of [Bertoni et al.](https://eprint.iacr.org/2023/342), with a domain byte and cut to its first $\sigma$ bits. We measure it by two quantities, and assume them only for the explicit algorithms in our proofs.

- $`a_{\sigma}(t)`$ bounds the probability that an algorithm of strict time $t$ finds a collision of $`H_{\sigma}`$.
- $`W_{\sigma,K}`$ is the *work factor* of finding $K+1$ inputs with one $`H_{\sigma}`$ value: an algorithm of expected time $t$ succeeds with probability at most $`t/W_{\sigma,K}`$.

By Lemma 1 of the base page, Claim 1 of Bertoni et al. gives

```math
a_{\sigma}(t)\le t^2(2^{-\sigma-1}+2^{-513}),\qquad W_{\sigma,1}=\tfrac{1}{2}(2^{-\sigma}+2^{-512})^{-1/2},\qquad W_{\sigma,K}=\min\Big(2^{254},\ \frac{K+1}{2e}2^{(\sigma K-2)/(K+1)}\Big).
```

The value $2^{254}$ is safe because the claim's capacity term is below $1/4$ at time $2^{255}$. The inequality for $`a_{\sigma}`$ is the *quadratic bound*. Some parameter sets assume only the weaker *work-factor bound*, $`a_{\sigma}(t)\le t/W_{\sigma,1}`$.

Multi-collisions are what let digests be short. For a 192-bit digest the work factor of a collision is about $2^{95}$, but that of 129 inputs with one value is about $2^{195}$. So the analysis allows a prover 128 ways to open a digest, and pays a union bound over them.

### The ledger and its two games

A chain holds *parts*, one for each wallet proof, and our costs count one part to a transaction. A part $(\mathrm{cl},x^{\circ},\mathrm{stub})$ is a class, a raw statement and a *stub*, the short piece of the proof that stays on chain. Each class names a relation $`\mathcal{R}_{\mathrm{cl}}`$ that does not call $G$, and a *geometry*, the dimensions of its wallet proofs. Every witness $w$ has two special fields: the payload $\mathrm{pay}(w)$ of 680 bits, and $\mathrm{bind}(w)$ of 640 bits, which commits to the key that reads it.

The algorithm Verify takes a chain and its *evidence*, the nodes of Section D. It applies the *ledger rules*, which are the ledger's own checks on the classes and raw statements, made outside the circuit. They reject a repeated pair $(\mathrm{cl},x^{\circ})$, and allow $N\le 2^{43}$ parts. Verify also checks the evidence, and allows at most $2^{59}$ columns in all the keels' codewords together.

In the **ledger game**, an efficient challenger $\mathcal{C}$ holds the signing seeds, answers classical requests and never queries a proof domain. Its view *approves* some pairs $(\mathrm{cl},x^{\circ})$, each with a triple $`(\mathsf{k}_0,\mathrm{bind},\mathrm{pay})`$, where bind is computed from the key $`\mathsf{k}_0`$ as in Section B. The adversary holds every other secret, may learn every $`\mathsf{k}_0`$, and runs all wallets and aggregators. It outputs a chain with evidence, and wins if Verify accepts and one of two things holds:

- *Win*, which is any predicate of the classes, the raw statements and $\mathcal{C}$'s view, such as inflation, a double spend, theft or the burning of funds;
- *Lost*, which says that for some approved part on the chain, the algorithm Read of Section B does not return pay.

$\mathrm{Adv}$ is the winning probability.

The **game with given witnesses** has the same ledger, the same crs, $\mathsf{S}$ and $\mathsf{u}$, and no proof system. The adversary talks to the same $\mathcal{C}$, once, and outputs classes, raw statements and a string $w$ for each part. It wins if the ledger rules hold, every $`(x^{\circ},w)\in\mathcal{R}_{\mathrm{cl}}`$, and either Win holds or an approved part has $(\mathrm{bind}(w),\mathrm{pay}(w))$ different from the approved pair. $`\mathrm{Adv}_w(t)`$ bounds this probability at time $t$. It depends on the ledger's own design and assumptions, so we put no number on it.

### Fields, lists and pins

The fields are $`\mathbb{K}=GF(2^{16})\subset\mathbb{K}_2=GF(2^{32})\subset\mathbb{F}=GF(2^{128})\subset\mathbb{E}=GF(2^{256})`$.

In the interactive protocols a prover sends *oracles*: matrices of which the verifier reads a few columns, and whose rows should be Reed–Solomon codewords of length $n$ and dimension $D$. A dishonest oracle may be close to several tuples of codewords. Its *list* is the set of tuples that agree with it on at least $A$ columns, where the *agreement* $A$ is a little above $\sqrt{n(D-1)}$. Lemma 2 of the base page gives two facts.

- (a) The list has at most $L=\lfloor n(A-D+1)/(A^2-n(D-1))\rfloor$ members.
- (b) Split the columns into $t$ equal *strata*, and draw one uniform position in each. All of them fall in a given set of fewer than $A$ columns with probability at most $((A-1)/n)^t$.

To *pin* an oracle, the prover evaluates the multilinear extension of its data, written with a tilde, at a random point. Almost always, at most one member of the list fits the answer.

### The wallet protocol

The circuit consists of $m$ copies of one smaller circuit, called *lanes*. An assignment gives each lane $l$ its bits $w[l]$, packed into symbols $U_l[p]\in\mathbb{K}$ for $`p<k_0`$. It must satisfy quadratic *gates* $\Phi_p=\mathrm{sw}\cdot v[l,p]$ within each lane, where $\Phi_p$ and the affine form sw read $w[l]$ and the lane's public constants, and $\mathbb{K}$-linear *glue* $`\sum_{l,\,p<P}\Gamma[\rho;l,p]U_l[p]=x_{\rho}`$ for $\rho\le N_g$, which ties the lanes to each other and to the instance $x$. The array $v$ is disclosed to the verifier, and this is where the ciphertext goes. A fixed *format* says which of its entries must be zero.

The protocol has two challenges (Section B of the base page).

1. The prover sends an oracle $\pi$ of $n$ columns. It has $R$ *main rows* $U^i$ of degree below $k=k_0+t$, which include the lanes and whose top $t$ coefficients, the *tails*, are random. It also has a mask $M$, and rows $V_a$ that carry $v$. The first challenge is $(r,\theta,\gamma)$.
2. The prover sends a long message msg in the clear. The second challenge is a set $J$ of $t$ positions, one per stratum.

Check (C0) reads msg alone, and checks (C1) to (C4) compare it with the column at each $\xi\in J$. The one that we extend is (C3), which enforces the glue together with (C0). For a polynomial $g$ in msg, it says that $g(\xi)=\sum_i(\mu_i(\xi)+\gamma^i\xi^P)U^i(\xi)+\gamma^{R+1}M(\xi)$, where $\mu_i$ has degree below $P$ and the coefficients $`\sum_{\rho}\theta^{\rho}\Gamma[\rho;i,p]`$.

$\mathrm{List}(\pi)$ is the list of $\pi$ at dimension $D=k+P$ and an agreement $A\ge k+2P$, after each main row is multiplied by $\xi^P$. A member $\mathcal{T}$ defines an assignment and an array $`v_{\mathcal{T}}`$. Theorem B1 proves round-by-round soundness, and Theorem B2 proves perfect special zero knowledge. Soundness rests on [correlated agreement](../short-proofs/johnson-correlated-agreement.md): for all but $`E_{R+1}`$ values of $\gamma$, if the combination in (C3) matches a codeword on a set of at least $A$ columns, then so does each of the words that it combines. Fact M of the base page gives the count $`E_{R+1}`$, and the margin by which $A$ must exceed $\sqrt{n(D-1)}$.

### The block-proof protocol

This protocol proves that many wallet proofs pass their checks (Section D of the base page). Its data are two arrays. $`\mathcal{D}_1`$ has a *segment* for each wallet proof, which holds its Merkle roots, nonces, msg and *record*, the public values that validators derive for it. $`\mathcal{D}_2`$ has a *slot* for each segment that is actually proved. A slot is made of *units*, each the trace of one call of the permutation of $H$. Each $`\mathcal{D}_j`$ is written as a matrix $`\mathcal{M}_j`$ over $\mathbb{F}$, and encoded as an oracle $\varphi_j$.

| Steps | What happens |
| --- | --- |
| S1, S2 | The prover sends $\varphi_1$ and pins it by $`y_1=\tilde{\mathcal{M}}_1(z_1)`$. S2 then draws $t_2$ *link positions*, where each msg is compared with the wallet's commitment to it |
| S3, S4 | The prover sends $\varphi_2$ and pins it by $`y_2=\tilde{\mathcal{M}}_2(z_2)`$. S3 also sends the function $\iota$ that matches slots to segments, a class label for each slot, and the shape and root of the *record tree*, a Merkle tree over the records |
| S4 to S8 | All equations are added into one *batched sum* with random weights, and sumchecks reduce it to linear claims on the two arrays |
| S9, S10 | The claims and pins are combined with independent challenges $\chi$, and an opening proof checks the result against the oracles |

A segment is *live* if it gets a slot, and *dead* if not, as happens when its commitment cannot be opened at the link positions. $`\mathcal{D}^{*}`$ is the pair of list members that fits the pins. The weights are built from a challenge $\alpha$ for each family of equations, a challenge $\zeta_j$ for each position, and the multilinear equality polynomial $\mathrm{eq}(\tau',\cdot)$ at a random point $\tau'$.

Theorem D1 says that if the verifier accepts then, barring a few unlucky challenges, $`\mathcal{D}^{*}`$ exists and satisfies the equations. We will change the equations, so it matters that its proof uses only four facts about them, and one about the codes:

- the equations have linearly independent weights;
- the batched sum has degree at most 48 in the challenges;
- it is a sum of *terms*, each a sum over a Boolean cube of a product of tables, whose entries are $GF(2)$-affine functions of a slot's data with public coefficients in $\mathbb{E}$;
- a term has at most 31 non-public factors, and degree at most 16 in each variable of its cube;
- every code has length at most $2^{32}$ and $\mu\le 16$ in Fact M, the lists of $\varphi_1$ and $\varphi_2$ have at most $2^6$ members and the later ones at most $2^{11}$, and each $`\tilde{\mathcal{M}}_j`$ has at most 64 variables.

We call such a relation *admissible*. The base page's limits on the sizes of a slot give the second to fourth facts for its own relation, and its choice of challenges gives the first. It also limits its matrices to $2^7$ rows, but only so that $\varphi_1$ and $\varphi_2$ can be decoded, which we never do.

### The rewinding lemmas

A tree under $H$ does not give the analysis an oracle, so the analysis has to define one. Freeze the adversary just before a challenge, consider all the ways in which the run might continue, and at each node of the tree take the value that is opened most often. A run that opens anything else holds one half of a collision, and a second run may supply the other.

Lemmas 8 to 10 make this precise. Fix an event $\Phi$, of probability $`p_{\Phi}`$, that is decided within a run of strict time $T'$, the *main line*. A *fork* $s$ is a prefix of the history to which we may rewind. It is visited with probability $V(s)$, where $\sum_sV(s)\le Q_0$. Fix a rule by which a run in $\Phi$ names at most one of its forks, and call the run *useful* for that fork. The proofs use nothing else about this rule.

Each fork has $N_0$ *cells*, such as the nodes of a tree. A useful run reaches at most $w$ of them, with a value at each. It *deviates* if some value is not the *heaviest* of its cell, meaning the likeliest among the useful runs from that fork. Suppose that two runs with different values at one cell hold a collision of $`H_{\sigma}`$. In Lemma 10, let $Q_0\ge 1$ and $`0<\delta\le 1`$.

- *Lemma 9.* Deviation has probability at most $`\sqrt{Q_0N_0a_{\sigma}(2T')}`$.
- *Lemma 10(b).* If the collision can be found by tabulating hash inputs, deviation has probability at most $`\delta p_{\Phi}+2m(N_0,w)Q_0T'/(\delta W_{\sigma,1})`$, where $m(N_0,w)=4\sqrt{N_0}+4w+7$.
- *Lemma 10(a).* Suppose instead that each useful run carries one value, and that $K+1$ different values at one fork solve a problem of work factor $W$, with $K\ge 16$. Then the value is outside the $K$ heaviest with probability at most $`\delta p_{\Phi}+2KQ_0T'/(\delta W)`$.

## B. A witness key in every proof

This section builds the wallet proof. It reveals $\tau\ge 5$ shares, each of $a\ge 5$ symbols of $`\mathbb{K}_2`$. Their points come from a set $`\mathcal{I}\subset\mathbb{K}_2`$ of size $n_t$, and tags have $b_t$ bits. The default is $\tau=a=5$, $n_t=49\cdot 3^{10}$ and $b_t=22$.

Verify hashes each part's statement to $`\mathrm{dx}=G(\mathrm{dx},\mathrm{cl},x^{\circ})\in\{0,1\}^{256}`$. Here and below, a word such as dx in the first place of $G$ or $H$ is only the name of a domain. The circuit's instance $x$ consists of crs, dx and a fixed function of $x^{\circ}$, all computed by Verify. The statement $x^{\circ}$ includes the *anchor*, the ledger state that the transaction refers to, so moving to a newer anchor takes a new wallet proof.

### The polynomial and its keys

The wallet's polynomial has $a$ coordinates:

```math
\mathsf{f}(Y)=\mathrm{ek}\,Y^{\tau}+\mathsf{a}(Y)\in(\mathbb{K}_2[Y])^a,\qquad\deg\mathsf{a}<\tau.
```

Its leading coefficient, or *lead*, $`\mathrm{ek}=(\mathrm{ek}_0,\ldots,\mathrm{ek}_{a-1})`$ is the *witness key*. Whoever knows the lead can recover $\mathsf{a}$ from the $\tau$ public shares, and this is how the owner will read the payload.

There is a small puzzle here. A part may be proved more than once, and each proof needs a new polynomial, since one polynomial opened at two different sets of points gives away its lead. So the key depends on a nonce. We want the nonce to ride in $\mathsf{a}$ with the payload, but the owner needs the key to read $\mathsf{a}$. The way out is to keep one symbol of the key, $`\mathrm{ek}_0`$, independent of the nonce. It unlocks coordinate 0, which holds the nonce, and that unlocks the rest.

In detail, the owner has a *part key* $`\mathsf{k}_0`$ of 256 bits, and each proof has a nonce non of 120 bits, which the wallet derives pseudorandomly from a second secret key and all the inputs of the proof (Section F). Put

```math
\mathsf{k}_1\Vert\mathrm{ek}_0\Vert\mathrm{mask}=H_{928}(\mathrm{esc},\mathsf{k}_0),\qquad\mathrm{ek}_1\Vert\cdots\Vert\mathrm{ek}_4\Vert\mathrm{pm}=H_{808}(\mathrm{lead},\mathsf{k}_1,\mathrm{non}),
```

where $`\mathsf{k}_1`$ has 256 bits, each $`\mathrm{ek}_i`$ has 32, mask has 640 and pm has 680. The 25 coefficients of $Y^0,\ldots,Y^4$ in coordinates 0 to 4 hold the 800 bits $(\mathrm{non},\mathrm{pay}+\mathrm{pm})$, with non inside coordinate 0. If $\tau$ or $a$ is above 5, the remaining coefficients of $\mathsf{a}$ and symbols of ek are uniform.

A malicious prover should not be able to write the payload under a key that the owner does not have. So the witness commits to $`(\mathsf{k}_1,\mathrm{ek}_0)`$. Read this pair as $c\in\mathbb{K}^{18}$, and hash it linearly with the public vector $\mathsf{u}$:

```math
\mathrm{bind}_i=\mathrm{mask}_i+\sum_{j<18}\mathsf{u}_{i+j}c_j\qquad(i<40).
```

### The ciphertext, and what the circuit checks

The witness key gives a check value and a pad key of 256 bits each, $`\mathrm{chk}\Vert\mathsf{k}=H_{512}(\mathrm{kdf},\mathrm{dx},\mathrm{ek})`$. The disclosed array is $v=(\mathrm{chk},\mathrm{ct})$, where

```math
\mathrm{ct}=\mathrm{enc}(x,w)+\mathrm{pad},\qquad\mathrm{pad}=(H_{1088}(\mathrm{pad},\mathsf{k},i))_i.
```

Here enc is a fixed encoding that depends on $(x,w)$ alone, and ct fills the whole format apart from chk. Decoding is an efficient total function with $\mathrm{dec}(x,\mathrm{enc}(x,w))=w$. None of this section's keys is part of $w$.

The circuit checks the predicate $\mathrm{Ok}(x,v,\mathsf{f})$, which says that:

1. the lead of $\mathsf{f}$ gives chk and a key $\mathsf{k}$;
2. $w=\mathrm{dec}(x,\mathrm{ct}+\mathrm{pad})$ has $`(x^{\circ},w)\in\mathcal{R}_{\mathrm{cl}}`$;
3. some $`\mathsf{k}_0`$ gives $\mathrm{bind}(w)$, $`\mathrm{ek}_0,\ldots,\mathrm{ek}_4`$ and the field $\mathrm{pay}(w)+\mathrm{pm}$ as above, with non read from $\mathsf{a}$.

### Proving the shares

The points are chosen after the wallet has committed to its assignment, so the circuit cannot compute the shares to be revealed. But a share is linear in the coefficients of $\mathsf{f}$. We give each coefficient a row of its own in $\pi$, and the verifier checks a linear combination of these rows at the positions that it opens anyway.

An assignment is now a pair of lane bits and a polynomial $\mathsf{f}$. With $a\le P$, add $`F_0,\ldots,F_{\tau}\in\mathbb{K}_2[X]`$ of degree below $a+t$. Coefficient $`p<a`$ of $F_i$ is coordinate $p$ of the coefficient of $Y^i$ in $\mathsf{f}$, and the next $t$ coefficients are a uniform tail. Each $F_i$ counts as two main rows over $\mathbb{K}$, so $R=2m+143+2(\tau+1)$. The glue matrix has columns for their coefficients $`p<a`$, which it equates with lane symbols, and $\mu_i$ is defined for these rows as for lanes. Gates and glue may depend on $\mathsf{u}$.

The first challenge becomes $\rho_1=(r,\theta,\gamma,I)$, where $`I=\{c_1,\ldots,c_{\tau}\}`$ is a uniform $\tau$-subset of $\mathcal{I}$. For each $h\le\tau$, the message gains the polynomial $`\hat{F}_h=\sum_ic_h^iF_i`$, sent as its $a+t$ coefficients. The share $`\mathrm{sh}_h\in\mathbb{K}_2^a`$ is the vector of its $a$ low coefficients, so an honest prover has $`\mathrm{sh}_h=\mathsf{f}(c_h)`$. At each $\xi\in J$ the verifier makes one more check:

- (C5) $`\hat{F}_h(\xi)=\sum_ic_h^iF_i(\xi)`$ for all $h$.

Completeness is unchanged, because $\mu_i$ reads only the coefficients $`p<a`$ of a new row. For soundness, let $S(\mathrm{msg})$ be the set of positions where (C1) to (C5) hold. A member $\mathcal{T}$ of $\mathrm{List}(\pi)$ now also defines $`\mathsf{f}_{\mathcal{T}}`$, from the coefficients $P,\ldots,P+a-1$ of its polynomials for the new rows.

**Lemma 1 (soundness).** For every $(\mathrm{cl},x,\pi)$ there is a set $`\mathrm{Bad}_1`$ of triples $(r,\theta,\gamma)$, of density at most

```math
e_1=\frac{L(2m+14)}{2^{127}}+\frac{E_{R+1}+L\max(N_g,R+1)}{2^{256}-1},
```

such that outside it the following holds for every $I$. If msg passes (C0) and $|S(\mathrm{msg})|\ge A$, then some $\mathcal{T}\in\mathrm{List}(\pi)$ has $`v=v_{\mathcal{T}}`$ and $`\mathrm{sh}_h=\mathsf{f}_{\mathcal{T}}(c_h)`$ for all $h$, and satisfies gates and glue for $(x,v)$. If $`|S(\mathrm{msg})|<A`$, then $J\subseteq S(\mathrm{msg})$ with probability at most $e_2=((A-1)/n)^t$.

*Proof.* The proof of Theorem B1 uses only the degree and coefficients of $\mu_i$, as given in Section A, so it holds with glue on the new rows. It gives $\mathcal{T}$, with polynomials $`F'_i\in\mathbb{K}_2[X]`$ of degree below $D$ that equal $\xi^PF_i(\xi)$ on $S(\mathrm{msg})$. Multiply (C5) by $\xi^P$. Both $`X^P\hat{F}_h`$ and $`\sum_ic_h^iF'_i`$ have degree below $D\le A$, since $a\le k_0$, and they agree on $S(\mathrm{msg})$, so they are equal. Their coefficients $P,\ldots,P+a-1$ are $`\mathrm{sh}_h`$ and $`\mathsf{f}_{\mathcal{T}}(c_h)`$. The last claim is Lemma 2(b) of the base page. ∎

**Lemma 2 (zero knowledge).** Fix $(x,v)$, $\rho_1$, a satisfying assignment and $t$ positions. The distribution of msg and of the columns at these positions depends only on $(x,v,\rho_1,\mathrm{sh})$. A single column is uniform.

*Proof.* Theorem B2 solves for each piece of the prover's randomness in turn. We apply its step for the tails to the main rows other than the $F_i$, and treat those in one more step before the mask $M$. Given the tail of $`F_{\tau}`$, the tails of $`F_0,\ldots,F_{\tau-1}`$ map bijectively to the tails of $`\hat{F}_1,\ldots,\hat{F}_{\tau}`$, by the Vandermonde matrix $`(c_h^i)_{i<\tau}`$. The tail of $`F_{\tau}`$ maps bijectively to its values at the positions, by the matrix $(\xi^{a+i})$. So these tails and values are uniform and independent of the rest. The values of the other $F_i$ follow from (C5) by the first matrix. Then $M$ makes $g$ uniform subject to (C0). Finally, each entry of a column contains its own uniform coefficient times a nonzero power of $\xi$. ∎

These lemmas speak of gates and glue. That the gates and glue express Ok is a hypothesis of our theorems.

**Hypothesis FC (correct circuits).** For each class:

- (i) If an assignment with polynomial $\mathsf{f}$ satisfies gates and glue for $(x,v)$, then either $\mathrm{Ok}(x,v,\mathsf{f})$ holds or crs lies in the image of $`H_{512}(\mathrm{td},\cdot)`$ on 256-bit inputs.
- (ii) A satisfying assignment is efficiently computable from honest $`(w,\mathsf{k}_0,\mathsf{f})`$. One is also efficiently computable from a preimage of crs, for every $x$, formatted $v$ and $\mathsf{f}$.

The preimage is a *simulation trapdoor*, in the manner of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Whoever found one could forge proofs. But nobody generates a secret, since crs is a public constant drawn from $G$, and the event Im that it has a preimage at all has probability at most $2^{-256}$.

A circuit that meets FC needs some care. The rows $F_i$ must be glued, and the bit that selects between the two cases of (i) must not be free in any lane that expands keys. Also, in the lanes that expand keys or check the preimage, $v$ must have no entries or a constant must fix sw to 0, since a prover can otherwise use an entry to cancel a failing gate. [A toy version of our circuit](../../code/recursion/keeled-escrow-nodes/toy_key_lanes.py) accepts forgeries when this last rule is dropped.

### The non-interactive proof

A wallet commits to three things, each with a Merkle tree under $`H_{\sigma}`$. The first two are as on the base page.

- *Tree 1* is salted, and commits to the columns of $\pi$. It has root $`\mathrm{rt}_1`$ and $N_1$ nodes, of which $w_1$ lie on $t$ paths.
- *Tree 2* commits to $`\mathrm{Enc}_2(\mathrm{msg})`$, a Reed–Solomon encoding with length $n_2$, $t_2$ strata, agreement $A_2$ and list bound $L_2$. This lets an aggregator check msg, about 2 MB, at the link positions instead of hashing it all in a circuit. The tree has root $`\mathrm{rt}_2`$ and $N_2$ nodes, with $w_2$ on $t_2$ paths.
- The *tag tree* is unsalted, and commits to the tags $`\mathrm{tg}[c]=G(\mathrm{tag},\mathrm{dx},c,\mathsf{f}(c))\in\{0,1\}^{b_t}`$ for $c\in\mathcal{I}$, packed $\lfloor 1080/b_t\rfloor$ to a leaf. It has root $`\mathrm{rt}_t`$ and $N_t$ nodes, with $w_t$ on $\tau$ paths.

The two digests and their challenges are

```math
d_1=H_{\sigma_1}(\mathrm{rt}_1,\mathrm{rt}_t,\nu_1),\qquad q_1=(\mathrm{cl},x^{\circ},\mathrm{dx},d_1),\qquad G(q_1)=(0^b,\rho_1),
```

```math
d_2=H_{\sigma_2}(\mathrm{rt}_1,\mathrm{rt}_2,\nu_2),\qquad q_2=(q_1,d_2),\qquad G(q_2)=(0^b,J),
```

where the wallet takes the least nonces $\nu_1,\nu_2$ that give the zero bits. We assume, as the base page does, that each value of $\rho_1$ and of $J$ has probability at most $2^{-500}$.

The stub is $(d_1,d_2,\mathrm{sh})$. The *upload*, which goes to an aggregator, is msg, the roots and nonces, the openings of tree 1 at $J$ and of the tag tree at $I$, and the roots of subtrees of tree 2. With these and msg, the aggregator can open tree 2 for itself.

From the part alone, Verify *derives* the record. It consists of $d_1,d_2,\rho_1$, $`y=\sum\theta^{\rho}x_{\rho}`$, $J$, sh, the path directions of $J$ and $I$, the powers $c_h^i$, a one-hot vector $\mathrm{oh}[h,\cdot]$ for the place of $c_h$ in its leaf, and the tag values $`\mathrm{tv}_h=G(\mathrm{tag},\mathrm{dx},c_h,\mathrm{sh}_h)`$. This is why the shares stay on chain: Verify must hash them under $G$, so that a node has only to find the results in the tag tree.

### Reading the payload and the witness

**Read** is the owner's algorithm, and takes $`\mathsf{k}_0`$ and chain data. It computes $`\mathsf{k}_1`$, $`\mathrm{ek}_0`$ and $I$, interpolates coordinate 0 of $\mathsf{a}$ from sh, and reads non. Then it computes $`\mathrm{ek}_1,\ldots,\mathrm{ek}_4`$ and pm, interpolates coordinates 1 to 4, and removes pm.

**Lemma 3 (the payload is readable).** There is an event Unb, of probability at most $2^{-128}$ over $\mathsf{u}$, outside which the following holds. If $\mathrm{Ok}(x,v,\mathsf{f})$ and $\mathrm{sh}=\mathsf{f}(I)$, then Read returns $\mathrm{pay}(w)$ for every part key that gives $\mathrm{bind}(w)$. This is true for every function $H$.

*Proof.* Let Unb say that some two part keys have $c\ne c'$ and equal bind, where $c\in\mathbb{K}^{18}$ is again the pair $`(\mathsf{k}_1,\mathrm{ek}_0)`$. Fix two keys with $c\ne c'$, and let $j$ be the largest index with $`c_j\ne c'_j`$. Equality of $`\mathrm{bind}_i`$ fixes $`\mathsf{u}_{i+j}`$ given the entries of lower index, so all 40 equalities hold with probability $2^{-640}$. There are fewer than $2^{512}$ pairs of keys. Outside Unb, the reader's $`(\mathsf{k}_1,\mathrm{ek}_0)`$ are those of the key in Ok. Then each interpolation has the right lead and $\tau$ right values, so it returns its coordinate of $\mathsf{a}$. ∎

**Dec** is the extractor's algorithm, and takes $(x,v,I,\mathrm{sh})$ and the query log. For each logged query $(\mathrm{tag},\mathrm{dx},c,z)$ with $c\notin I$, it interpolates a polynomial of degree $\tau$ through sh and $(c,z)$, and tests whether the lead gives chk. It tests them all, and decrypts with the first lead that passed. Two different leads that pass are a collision of $`H_{256}`$, so what Dec needs is one more true share in the log.

**Lemma 4 (a further share is queried).** Fix dx, a polynomial $\mathsf{f}$, a table tg and the query log so far. Then draw $I$, and continue in any way. The probability that $G(\mathrm{tag},\mathrm{dx},c,\mathsf{f}(c))=\mathrm{tg}[c]$ for all $c\in I$, while no such point with $c\notin I$ is ever queried, is at most

```math
\varepsilon_t=\max_{0\le j\le\tau}\binom{n_t-\tau+j}{j}2^{-b_tj}\Big/\binom{n_t}{\tau},
```

which is $1/\binom{n_t}{\tau}$ if $n_t\le 2^{b_t}$.

*Proof.* Let $S$ be the set of $c$ whose point is in the fixed log. The event needs $S\subseteq I$. With $j=\tau-|S|\ge 0$, this has probability $\binom{n_t-\tau+j}{j}/\binom{n_t}{\tau}$. The values of $G$ at the other $j$ points of $I$ are uniform and independent of the log, the table and $I$, so they match the table with probability $2^{-b_tj}$. For the last claim, $\binom{n_t-\tau+j}{j}\le n_t^j$. ∎

So a tag can be as short as the index of a point. Guessing a tag is then no easier than guessing which point will be picked.

## C. The node protocol

Leaf nodes and covers run the same interactive protocol, which is the block-proof protocol with three new steps for the keel. They differ in the admissible relation $\mathcal{R}$ that they prove.

### A leaf node's relation

A leaf node takes $n_s\le 2^{13}$ segments of one geometry. For a derived record, its relation says that all hashes are valid, that checks (C0) to (C5) pass, that msg matches tree 2 at the link positions, and that the tag tree opens to $`\mathrm{tv}_h`$ at $c_h$.

It is the base page's relation $`\mathcal{R}_S`$ in mode N, with these changes. A slot has units for the $\tau$ tag paths, and the selector equations (Sel), which steer a Merkle path by its directions, also apply to them. The wiring equations (W) take in the longer record and the longer preimage of $d_1$, and equate sh in the record with the low coefficients of the $`\hat{F}_h`$. The index $l$ of the glue term and the index $i$ of (C3) also run over the new rows.

Two families of equations are new. Here $\xi_j\in J$, and $\mathrm{lf}[h,\delta,u]$ is bit $u$ of tag $\delta$ in the leaf that path $h$ absorbs.

| Equation | Weight | Summands | Cube |
| --- | --- | --- | --- |
| (C5) | $\alpha_h\zeta_j$ | $`\zeta_j\xi_j^p\hat{F}_h[p]`$; $\zeta_jc_h^iF_i(\xi_j)$ | $j,p$; $j,i$ |
| tag bit | $`\alpha\,\mathrm{eq}(\tau',(h,u))`$ | $`\mathrm{eq}\cdot\mathrm{oh}[h,\delta]\,\mathrm{lf}[h,\delta,u]`$; $`\mathrm{eq}\cdot\mathrm{bit}_u(\mathrm{tv}_h)`$ | $h,u,\delta$; $h,u$ |

The first summand has the shape of the base page's term for $V_a$. The others have degree at most 3, because the powers and the one-hot bits are read from the record. New challenges $\alpha$ keep the weights independent. We keep the base page's limits on the sizes of a slot, and Verify rejects a node whose codes are outside the limits of Section A. So $\mathcal{R}$ is admissible.

### A cover's relation

A cover's instance is a list of at most 64 strings $`\mathrm{rec}_c`$, the records of its *children*. Its relation says that each child has a body that passes the test $\mathrm{Check}(\mathrm{rec},\mathrm{body})$ of Section D. For now we need only the form of this test. It consists of calls of $H$, $GF(2)$-affine equations over $\mathbb{E}$, and equations $\phi\phi'=\phi''$ between affine functions, with shape and coefficients determined by rec. Every bit of the body is a hash input.

So all of a cover's data lie in units. It has no $`\mathcal{D}_1`$, and $`\mathcal{D}_2`$ is a single slot with the units of all children, at most $2^{22}$. It omits S1, S2 and the rounds of S6, the sumcheck over slots.

$\mathcal{R}$ has three families: correct units, the affine equations and the product equations. Each has a challenge $\alpha$, and weights $\mathrm{eq}(\tau',\cdot)$ on at most $2^{37}$ indices. Terms have degree at most 3 and the batched sum has degree at most 38. The slot has fewer than $2^{30}$ symbols, which fit in codes within the limits of Section A. So $\mathcal{R}$ is admissible. There is no verification key, since validators generate the equations from the records.

### What a node discloses

The keel need not carry whole traces, only the blocks that the sponge absorbs. A block is the difference between one unit's input state and the previous unit's final state, so it is a linear function of the data. A unit has 163 symbols of $\mathbb{F}$, and these two states start on symbol boundaries, at symbols 0 and 150.

Let $\mathsf{P}$ be the $\mathbb{F}$-linear map that outputs:

- for each unit, the first 9 symbols of its input state, added to those of the final state of the previous unit of the same hash call, if there is one;
- for each live segment, the symbols of the rows $V_a$.

If $\mathcal{D}$ satisfies $\mathcal{R}$, then the blocks in $\mathsf{P}(\mathcal{D})$ are the padded inputs of all calls of $H$. This gives the *disclosure property*. For a leaf node, $\mathsf{P}(\mathcal{D})$ shows the record tree and the records, roots, nonces, columns, salts, paths and $v$ of all live slots, with valid hashes. For a cover, it shows bodies that pass Check for all children.

We write $\mathcal{B}=\mathsf{P}(\mathcal{D})$ as 4 rows, and encode them by a Reed–Solomon code $`\mathrm{Enc}_3`$ of rate 1/4 or 1/16. It has $N_3\le 2^{32}$ points of $`\mathbb{K}_2`$ in $t_3$ strata, agreement $A_3$ and list bound $L_3\le 2^6$. $\tilde{\mathcal{B}}$ is the multilinear extension of $\mathcal{B}$ padded with zeros, in at most 36 variables.

### The keel steps

Three steps go between S4 and S5, when the data are already pinned. The prover sends $`\varphi_3=\mathrm{Enc}_3(\mathcal{B})`$ and pins that too, so that the extractor will know which member of its list to take. The verifier reads $t_3$ columns, and a sumcheck ties these columns and the pin back to the data.

| Step | Prover sends | Challenges | Error |
| --- | --- | --- | --- |
| K1 | oracle $\varphi_3$ of $N_3$ columns | $z_3$ over $\mathbb{E}$ | $2^{17}/2^{256}$ |
| K2 | $y_3=\tilde{\mathcal{B}}(z_3)$ | positions $`p_1,\ldots,p_{t_3}`$; $`\zeta'_{j,i},\alpha'\in\mathbb{E}`$ | $((A_3-1)/N_3)^{t_3}+2^{-256}$ |
| K3 | degree-2 sumcheck, ending at $z_4$; then $y_4=\tilde{\mathcal{B}}(z_4)$ | in $\mathbb{F}$ | $2/2^{128}$ per round |

The claim of K3 is

```math
\sum_{j,i}\zeta'_{j,i}\mathrm{Enc}_3(\mathcal{B})[i,p_j]+\alpha'\tilde{\mathcal{B}}(z_3)=\sum_{j,i}\zeta'_{j,i}\varphi_3[i,p_j]+\alpha'y_3.
```

The left side is a sum $\sum\omega_3\mathcal{B}$ with public weights, and the verifier checks the sumcheck's last value against $`\tilde{\omega}_3(z_4)y_4`$. Since $\mathsf{P}$ is linear, $y_4$ is one more linear claim on the data, $\langle\mathsf{P}^{\mathsf{T}}\mathrm{eq}(z_4,\cdot),\mathcal{M}\rangle=y_4$, and it joins the others in S9 with its own challenge $\chi_5$. No proximity test or fold touches $\varphi_3$, so those $t_3$ columns are all that is ever opened of it.

The verifier has to evaluate the extensions of these weights. $`\mathrm{Enc}_3`$ takes the rows of $\mathcal{B}$ as coefficients, so each position contributes a product of at most 36 factors to $`\tilde{\omega}_3(z_4)`$. In a leaf node, $\mathsf{P}$ acts alike on all slots, and we put the slot in the low bits of an index of $\mathcal{B}$. Then $\mathsf{P}^{\mathsf{T}}\mathrm{eq}(z_4,\cdot)$ is a vector over the slots times a vector over the symbols of one slot, like the weights of S8, and the work is linear in one slot plus the number of slots. In a cover it is linear in the number of units, at 18 products for each.

We make two smaller changes. The last check of S6 multiplies many factors, so in S7 the prover also sends the partial products of each term, and the verifier checks them one by one. This keeps Check quadratic.

And since each round will leave a digest on chain, we merge rounds. A round is a message followed by challenges. Challenges with no message between them share a round, and $y_4$ is sent with the first message of S5. Up to three sumcheck variables may also share a round, in which the prover sends the multivariate polynomial. It determines the messages of the separate rounds, which pass their intermediate checks, so the errors add. For a node's round $j$, let $e_j$ be the sum of its errors, before any credit for zero bits.

**Lemma 5 (node protocol).** The protocol is complete. The challenges of round $j$ have an *exceptional* set of density at most $e_j$, fixed by the instance and the transcript before them. If the verifier accepts and no challenge is exceptional, then $`\mathcal{D}^{*}`$ exists and satisfies $\mathcal{R}$, and $`\mathsf{P}(\mathcal{D}^{*})`$ is the only member of the list of $\varphi_3$ whose extension at $z_3$ is $y_3$.

The link positions of S2 have no error here. Section E charges theirs to the wallet proofs.

*Proof.* Completeness holds because every claim is an identity for the true data. The list of $\varphi_3$ has at most $2^{11}$ pairs, and two members have distinct extensions of degree at most 36. So outside the exceptional set for K1, at most one member fits $y_3$.

Suppose that the conclusion fails. We show that after S9 the combined claim is false for every tuple of list members of $\varphi_1,\varphi_2$. The analysis of S10 in Theorem D1 then gives rejection. A tuple other than $`\mathcal{D}^{*}`$ violates a pin, so its error is affine in that pin's challenge $\chi$, with a nonzero constant slope. That leaves $`\mathcal{D}^{*}`$, if it exists, and it is fixed by the message of S4.

If $`\mathcal{D}^{*}`$ violates $\mathcal{R}$, the argument of Theorem D1 for S4 to S8 applies, since $\mathcal{R}$ is admissible, and the error in S9 is a nonzero polynomial of degree 2.

Otherwise put $`\mathcal{B}^{*}=\mathsf{P}(\mathcal{D}^{*})`$. Either $`\tilde{\mathcal{B}}^{*}(z_3)\ne y_3`$, or $`\mathrm{Enc}_3(\mathcal{B}^{*})`$ agrees with $\varphi_3$ on fewer than $A_3$ columns. In the second case some opened symbol differs, except with probability $((A_3-1)/N_3)^{t_3}$. So the error in the claim of K3 is a nonzero linear form in $(\zeta',\alpha')$, which vanishes with probability $2^{-256}$. Each sumcheck round keeps the claim false except at 2 values, so if $y_4$ were true the last check would fail. Hence the error in S9 has a nonzero slope in $\chi_5$. The union bound of S9 is unchanged. ∎

## D. Keeled nodes and valid evidence

We now make the node protocol non-interactive, and split its verifier in two. Whatever calls $G$ is done by validators, from data that stay on chain. The rest is Check, which reads the body and which a cover can prove.

### Digests and challenges

The oracles $\varphi_1,\varphi_2$ and those of S10 are committed by binary $`H_{512}`$ trees of at most $N_T$ nodes, of which at most $w_T$ are opened. The top nodes of a tree are part of the message $m_j$ of its round. Messages are chained under $H$, by $`\mathrm{st}_0=0`$ and $`\mathrm{st}_j=H_{512}(\mathrm{chain},j,\mathrm{st}_{j-1},m_j)`$, and the digest $d_j$ of round $j$ is a prefix of $`\mathrm{st}_j`$.

Round $j$ has $b_j$ zero bits, and the analysis allows $K_j$ transcripts behind its digest. Most rounds are steps of a sumcheck, whose error is small enough to pay for a list of transcripts, so their digests can be short.

- A round is *wide* if it sends an oracle or draws positions: S1, S2, S3, K1, K2 and the position rounds of S10. Then $d_j$ has $\sigma_w$ bits, $b_j\ge b_w$ and $K_j=1$. Its nonce is a *clear item*, one that goes into the query as it is.
- Every other round is *listed*. Then $d_j$ has $`\sigma_{\ell}`$ bits, $`b_j=b_{\ell}`$ and $`K_j=K_{\ell}\ge 16`$. Its nonce is in $m_j$.

A node has at most $`r_{\ell}`$ listed rounds and $r_w$ wide ones, of which at most $r_T$ send a tree under $H$, and Verify refuses a descriptor that exceeds these limits or those on trees. The link positions serve all segments at once, so S2 has $b_j\ge b_0+\log_2 n_s$, for a parameter $b_0$.

The challenges of round $j$ come from a *chain query*,

```math
\mathsf{q}_j=(j,\mathrm{desc},\mathrm{lnk}_{j-1},d_j,\mathrm{clear}_j),\qquad G(\mathsf{q}_j)=(b_j\text{ bits},\mathrm{lnk}_j,\text{challenges}),
```

in which the $b_j$ bits must be zero. The *links* $`\mathrm{lnk}_j`$ have 256 bits, and $`\mathrm{lnk}_0=0`$. The descriptor desc names the kind of node and its sizes, including the number of live slots only from S3 on. It fixes the round's kind, zero bits and set of challenges. As on the base page, the prover does not choose a node's codes, numbers of positions or zero bits. The network's parameters fix them for each kind of node, geometry and size, Verify refuses a node that announces any others, and $e_N$ in Section E is a maximum over the rounds of all descriptors that Verify accepts. For a leaf node, $\iota$, the labels and the record tree's shape and root are clear items of S3. For a cover, the 256-bit values $`G(\mathrm{rec},\mathrm{rec}_c)`$ of all its children are clear items of $`\mathsf{q}_1`$.

That last rule fixes each child's whole record before the parent's challenges, and soundness needs it. If Check read a value that the parent's queries did not determine, that value would be a free constant in the parent's batched sum. A prover could choose it after the challenges, and have false statements accepted.

### The keel

The oracle $\varphi_3$ is committed by a binary forest under $G$, with values of $\sigma_G$ bits. Each query carries an *address* (desc, level, index). The roots of the forest form the *cap*, which is the message of K1, and the keel is the $t_3$ opened columns with their paths up to the cap. Because the cap belongs to the body, it can be large, which keeps the paths short. In a leaf node of 1,024 slots, $\varphi_3$ has nearly $2^{25}$ columns, but the paths have only 10 levels and the keel takes 29 kB.

From the keel, Verify recomputes the *entries* $`\mathrm{en}_1,\ldots,\mathrm{en}_{t_3}`$, the values that the cap should have above the opened positions. It also computes $`y_{\varphi}=\sum\zeta'_{j,i}\varphi_3[i,p_j]`$, the columns' contribution to the claim of K3.

### Record, body and Check

A node's *permanent data* are desc, the digests $d_j$, the clear nonces and the keel. A leaf node's also include $\iota$, the shape, the labels and a map (below), and a cover's include pointers to its children. The body is all the $m_j$ and the openings of the trees under $H$.

Verify computes the node's *record* rec from its permanent data and the records of its children. The record holds all the $`\mathsf{q}_j`$ with their answers, the entries, $`y_{\varphi}`$, and every public value that the verifier's checks use, whether a constant or an evaluated weight.

$\mathrm{Check}(\mathrm{rec},\mathrm{body})$ does four things, none of which calls $G$.

1. It recomputes the chain of messages, and compares the $d_j$.
2. It verifies the openings of the trees under $H$.
3. It tests that the cap has $`\mathrm{en}_j`$ above $p_j$, for each $j$.
4. It runs the verifier of Section C.

Given rec, all positions and challenges are constants. So the verifier's splits of sums, round checks, batches and folds, the bit transposition of S9, the cap test and the last checks of K3, S8 and S10 are all affine in the bits of the body. The last check of S6 is affine given the partial products. Hence Check has the form that Section C assumed. This holds for the body of a cover as for that of a leaf node, so covers can be covered.

### Valid evidence

A leaf node's *map* connects it to the chain, as on the base page. It marks some slots as *active*, and matches each of these to a part. The rest of the record tree is replaced by *cuts*, the 32-byte roots of subtrees. So a block can take just some of a node's transactions, with no new proving.

*Valid evidence* for a chain is a list of nodes with acyclic pointers, such that:

1. each cover has at least one child, and all its children are in the list;
2. each node has correct zero bits, and either is *open*, meaning that its body is present and passes Check, or is a child of a cover in the list;
3. for each active slot of a leaf node, the part has correct zero bits and fits the slot's label and the node's geometry, and the records that Verify derives from these parts rebuild the record tree's root, together with the cuts;
4. every part is active in some leaf node.

**Lemma 6 (covers and cuts).** (a) Whoever holds valid evidence can make a cover of up to 64 open nodes from their records and bodies alone, provided that their runs of Check fit the limits of a cover, $2^{22}$ units and $2^{37}$ equations of each family, and that its descriptor is within the limits on rounds and trees. Adding it as an open node and deleting the covered bodies gives valid evidence. If Verify accepted before, it still does while the keels stay within its bound on columns. (b) Replace some active slots by cuts that rebuild the same roots, and drop from the chain the parts that are then active in no leaf node. No node's record changes, and the evidence stays valid. If Verify accepted before, it still does whenever the parts that remain obey the ledger rules.

*Proof.* (a) The units of the runs of Check satisfy $\mathcal{R}$, and the protocol is complete by Lemma 5. The prover grinds for the zero bits of each round, and its body and keel pass the checks on digests and paths by construction. (b) The map enters rec only through the root of the record tree, which is unchanged. So conditions 1 and 2 hold as before. Verify derives a part's record from the part alone, so condition 3 holds for the slots that stay active, and condition 4 holds by the choice of parts. The keels are unchanged. ∎

At the sizes of Section H a run of Check takes at most 31,000 units, so any 64 nodes fit. Even a cover of $2^{22}$ units has at most 126 listed and 6 wide rounds, within the limits set there. Depth is limited only by that bound on columns, which has room for more than $2^{30}$ covers of the largest size.

## E. The ledger theorem

We now show that attacking the ledger is little easier than attacking it given witnesses.

### The extractor

The extractor runs the adversary with $\mathcal{C}$, and then Verify, sampling $G$ lazily. From then on it only reads the query log. It recovers what each node discloses, by a procedure that we call Vis, and then decrypts.

To read a keel's oracle from the log, start at the cap and follow downward the queries that have the right address and value. Where no query matches, or several do, take the columns below to be zero. We call this the *walk*.

**Vis** orders the nodes by the time of their first chain query $`\mathsf{q}_1`$, latest first, with ties broken by position. A cover's $`\mathsf{q}_1`$ contains hashes of its children's records, so this puts parents before children, barring coincidences that we will bound. For each node $u$ in turn, it does three things.

1. It takes the body of $u$ from what its first parent disclosed. A node with no parent must be open, and its body comes from the evidence.
2. It walks from the cap in that body, using the log as it stood before the answer to the K1 query of $u$.
3. It list-decodes the result, and lets $`\mathcal{B}_u`$ be the member that fits the pin $y_3$, if there is exactly one.

A cover is *consistent* if $`\mathcal{B}_u`$ exists and shows bodies that pass Check for all its children. A leaf node is consistent if $`\mathcal{B}_u`$ exists and shows, for every active slot, the record that Verify derives, valid preimages of $d_1$ and $d_2$, and valid paths in the three trees. Vis stops at the first node that is not consistent.

If all nodes are consistent, the extractor takes each part's array $v$ from its first active slot, and runs Dec. The part is *Good* if Dec returns $w$ with $`(x^{\circ},w)\in\mathcal{R}_{\mathrm{cl}}`$ and, in case the part is approved with $\mathrm{bind}=\mathrm{bind}(w)$, Read on the approved key returns $\mathrm{pay}(w)$.

### The bound

Let $T$ be the time of the adversary, the challenger and Verify together. Let $Q$ bound their queries to proof domains, with $2^b\le Q\le T$. We answer repeats from the log, and insert $q_1$ before any $q_2$ that contains it. There are then at most $Q$ queries $q_1$ and $q_2$ of each kind, and at most $Q$ queries to the other domains together. Put $Q'=Q2^{-b}$, which bounds the expected number of queries of either kind that pass a wallet's grinding.

The main line is this run followed by Vis, Dec and the tests for Good. It stops before Dec if two parts have the same dx, which is a hit in the sense of Step 1 below, so each tag query is tested for at most one part. We charge three units of time for each of the $Q$ queries: a lookup, an interpolation and a call of $H$ for a tag, or the inserted $q_1$ for a $q_2$. So the main line has strict time $T'\le 4T+t_E$. Here $t_E$ covers the list decoding and the work that is linear in the decoded data: the runs of Check, the tests for Good, and tabulating the hash inputs for Lemma 10(b).

The analysis allows $K\ge 16$ preimages of a wallet's first digest and $K_2\ge 16$ of its second. All classes share $b,b_0,K,K_2$, the tag parameters and the hash widths, and we take errors and sizes to be maxima over the classes. The error of the link positions, the worst error per query of a node's round, and the work factor of a listed digest are

```math
e_3=\Big(\frac{A_2-1}{n_2}\Big)^{t_2},\qquad e_N=\max_jK_j2^{-b_j}e_j,\qquad\frac{1}{W_{\ell}}=\frac{1}{W_{\sigma_{\ell},K_{\ell}}}+\frac{1}{W_{512,1}}.
```

The bound has a free parameter $`0<p\le 1`$, which acts as a guess at the answer. A smaller $p$ gives a better bound, and is allowed as long as the bound comes out below it. Treating the Merkle trees of $r$ rounds as oracles costs the smaller of what Lemmas 9 and 10(b) give:

```math
\mathrm{Tr}_{\sigma}(r,Q_0,N_0,w)=\min\Big(\sqrt{rQ_0N_0a_{\sigma}(2T')},\ \sqrt{8pr\,m(N_0,w)(Q_0+r)T'/W_{\sigma,1}}\Big).
```

Wallet proofs contribute three terms for lucky challenges, two for digests that open in too many ways, and two for trees:

```math
B_L=Q'K(e_1+L\varepsilon_t)+Q'K_2L_2e_2+Q2^{-b_0}e_3+\sqrt{8pKQ'T'/W_{\sigma_1,K}}+\sqrt{8pK_2Q'T'/W_{\sigma_2,K_2}}
```

```math
\qquad+\mathrm{Tr}_{\sigma}(1,Q',K(N_1+N_t),w_1+w_t)+\mathrm{Tr}_{\sigma}(1,Q',K_2N_2,w_2).
```

Nodes contribute one term each for lucky challenges, listed digests, wide digests and trees:

```math
B_N=Qe_N+\sqrt{8pr_{\ell}K_{\ell}(Q2^{-b_{\ell}}+r_{\ell})T'/W_{\ell}}+\sqrt{r_wQ2^{-b_w}a_{\sigma_w}(2T')}+\mathrm{Tr}_{512}(r_T,Q2^{-b_w},N_T,w_T).
```

Collisions and other coincidences make up the rest:

```math
\kappa=Q^2(2^{-\sigma_G}+2^{-249})+a_{256}(T')+2^{-127},\qquad B(p)=B_L+B_N+\kappa.
```

**Theorem 1 (ledger soundness).** Assume hypothesis FC, and that each value of $\rho_1$ and of $J$ has probability at most $2^{-500}$. For classical adversaries in the ledger game, with $T$ and $Q$ as above and with any valid evidence, at any depth,

```math
\mathrm{Adv}\le\mathrm{Adv}_w(T')+B(p)
```

for $p=1$, and for every $p$ with $`B(p)<p`$.

The numbers of parts, nodes and levels enter only through time and queries. And since valid evidence may lack the covered bodies, the theorem protects a validator that joins late. It does not say that such a validator agrees with those who rejected a block for bad evidence when it was new. That needs finality.

### The proof

We find the first place where extraction fails, and use the rewinding lemmas to turn the digests and trees at that place into fixed messages and oracles. Lemmas 1, 4 and 5 then apply. They show that extraction could not have failed there, unless one of a list of unlikely events occurred.

*Proof.* **Step 1: coincidences.** Call a fresh answer of $G$ a *hit* if it is:

- a link equal to an earlier link, to the link field of an earlier chain query, or to the last link in an earlier rec query;
- a rec value equal to an earlier one, or to a clear item of an earlier $`\mathsf{q}_1`$;
- a value dx or $\rho_1$ equal to an earlier one; or
- a value in a keel's forest equal to an earlier value at that address, or to the field for that address in an earlier query at the parent address.

A value $\rho_1$ can hit only that of an earlier $q_1$. Any other answer can hit only a target in an earlier query to a domain other than those of $q_1$ and $q_2$, which offers it at most 64 values of 256 bits or one keel value. So the event Hit, that some answer is a hit, has probability at most $Q^2(2^{-\sigma_G-1}+2^{-250})$. Without a hit, the chain queries of an accepted node were first asked in order, and their links identify them uniquely. Also, a cover's $`\mathsf{q}_1`$ comes after the rec query of each child, and hence after all of that child's chain queries.

Let Col say that the main line finds a collision of $`H_{256}`$, either between two leads in Dec, or between the record tree in some $`\mathcal{B}_u`$ and the pruned tree of that node's map. It has probability at most $`a_{256}(T')`$.

**Step 2: the first failure.** Let $\Phi$ say that Verify accepts, neither Hit nor Col occurs, and extraction fails in one of two ways.

- $\Phi_N$: some node is not consistent. We *name* the first such node.
- $\Phi_L$: all nodes are consistent, but some part is not Good. We name the first such part in chain order, and the node of its first active slot.

In both cases all earlier nodes are consistent, so the main line holds a body of the named node that passes Check. No ancestor of that node is named.

If Verify accepts and none of Hit, Col and $\Phi$ occurs, then every part is Good. So an adversary for the game with given witnesses can run our adversary once with the real $\mathcal{C}$, simulate the proof domains, run Vis and Dec, and output the witnesses. Win is unchanged. If Lost holds for an approved part, then $(\mathrm{bind}(w),\mathrm{pay}(w))$ is not the approved pair, because otherwise Good would make Read return pay. Hence

```math
\mathrm{Adv}\le\mathrm{Adv}_w(T')+\Pr[\mathrm{Hit}]+a_{256}(T')+p_{\Phi}.
```

It remains to bound $`p_{\Phi}`$. The collision finders that do so run $\mathcal{C}$ themselves, so they are free to rewind it.

**Step 3: a node's transcript.** A *node fork* $s$ is a prefix of the history that ends at a fresh chain query, just after its $b_j$ bits have come out zero and before the rest of the answer is drawn. Its *type* is the kind of the round (listed or wide) and its place among the rounds of that kind, which $j$ and desc fix. A run is useful for $s$ if $\Phi$ holds and the named node uses this query, so a run names at most one fork of each type. Let $`Q_{\vartheta}`$ be the sum of $V(s)$ over the forks of type $\vartheta$. These add up to at most $`Q2^{-b_{\ell}}`$ over the listed types, and $Q2^{-b_w}$ over the wide ones.

A useful run carries the string $(m_1,\ldots,m_j)$ from the body in hand. Call the $K_j$ heaviest strings at $s$ *heavy*.

If round $j$ sends a tree under $H$, then it is wide and has one heavy string. We build a *table* for the tree, downward from the top nodes in that string. Each tree node is a cell, and its value is its preimage. It is reached by the useful runs that carry the heavy string, open that tree node and agree with the table above it. The table takes the heaviest value, and columns that are never reached are zero. This defines an oracle $\varphi(s)$. At K1 we instead let $\varphi(s)$ be the walk from the heavy cap in the log of $s$. All of this is a function of $s$, and no algorithm has to compute it.

Now we join a fork to the earlier rounds. Suppose that the links in the log of $s=s_j$ lead uniquely to forks $`s_1,\ldots,s_{j-1}`$, and that each rec value in $`\mathsf{q}_1`$ has one preimage in that log. These fix the instance, the clear items and the earlier challenges. A *candidate* transcript is a heavy string at $s$ whose prefix, at every round $i\le j$ that sends an oracle, is the heavy string at $s_i$, and its oracles are the $\varphi(s_i)$. If the earlier queries are missing or malformed, or have descriptors that differ in a field that both hold, there is no candidate.

So a fork has at most $K_j$ candidates, all fixed before its challenges. At S2 there is at most one, and its oracle and pin define the array $`\mathcal{D}_1^{*}(s)`$.

**Step 4: node events.** Four things can go wrong at a node.

- (o) At some round, the named node's string is not heavy. All the strings at one fork chain to the same $d_j$. So $K_j+1$ of them give either $K_j+1$ different last inputs with that digest, or a collision of $`H_{512}`$, which is also one of $`H_{\sigma_w}`$. For the wide types we use Lemma 9 with one cell, and add up by Cauchy–Schwarz: $`\sum\sqrt{Q_{\vartheta}}\le\sqrt{r_wQ2^{-b_w}}`$. For the listed types we use Lemma 10(a) with $`Q_0=Q_{\vartheta}+1`$, work factor $`W_{\ell}`$, and $`\delta/r_{\ell}`$ in place of $\delta$. Their sum is at most $`\delta p_{\Phi}+2r_{\ell}K_{\ell}(Q2^{-b_{\ell}}+r_{\ell})T'/(\delta W_{\ell})`$.
- (d) The run deviates in a tree. Two runs that reach a cell have the same hash there, so different preimages are a collision of $`H_{512}`$. We take as a fork's type its place among the rounds that send a tree, and add up Lemma 9 or 10(b) over these $r_T$ types in the same way.
- (b) At some fork, the challenges are exceptional for a candidate. Each query contributes at most $2^{-b_j}K_je_j$, for a total of $Qe_N$.
- (cap) A keel query at the address of a cap entry, asked after a K1 fork, returns that entry of the fork's heavy cap. Each earlier fork offers one target, so this has probability at most $Q^22^{-\sigma_G-1}$.

*Claim A.* Suppose that $\Phi$ holds and no node event occurs, and let the named node $u$ have forks $s_j$. Then the pair $`\mathcal{D}^{*}`$ for the oracles $\varphi(s_j)$ satisfies $\mathcal{R}$, and $`\mathcal{B}_u=\mathsf{P}(\mathcal{D}^{*})`$.

Indeed, all the node's strings are heavy and there is no hit, so each prefix of its transcript is a candidate, with the verifier's instance. Its openings under $H$ equal the tables, by induction from the top nodes. As for the keel, Check equates each entry with the cap. Since (cap) does not occur, the query that returns this entry was first asked before the K1 fork. Since there is no hit, each query below it was asked before its parent, and is the only match. So the keel's columns are those of the walk, which is also the oracle that Vis decodes. The verifier of Section C therefore accepts with no exceptional challenge, and Lemma 5 gives the claim.

It follows that $\Phi_N$ implies a node event, since otherwise the named node would be consistent. For a cover, this is the disclosure property. For a leaf node, the record tree in $`\mathcal{B}_u`$ and the map's pruned tree share their root and shape, so without Col the active records are the derived ones. For such records, $\mathcal{R}$ makes all preimages and paths valid.

**Step 5: a wallet's transcript.** The *wallet forks* $s$ at $q_1$ and $s'$ at $q_2$ end after their $b$ zero bits. For each of the two kinds, the probabilities of a visit add up to at most $Q'$. A run is useful if $\Phi_L$ holds and the named part uses the query. Its values are read from $`\mathcal{B}_u`$, and are valid because $u$ is consistent.

At $s$, the heavy values are the $K$ heaviest preimages $`(\mathrm{rt}_1,\mathrm{rt}_t,\nu_1)`$ of $d_1$. We build a table below each of their roots, which gives oracles $`\pi(s,\mathrm{rt}_1)`$ and tag tables $`\mathrm{tg}(s,\mathrm{rt}_t)`$. At $s'$, the heavy values are the $K_2$ heaviest preimages of $d_2$, with tables $`\pi_2(s',\mathrm{rt}_2)`$ for tree 2.

**Step 6: wallet events.** These are the things that can go wrong at a wallet proof.

- (o') A preimage of $d_1$ or $d_2$ is not heavy. We use Lemma 10(a) for each.
- (d') The run deviates at $s$ or $s'$. We use Lemma 9 or 10(b). At a leaf of tree 1, it is two different pairs of column and salt that give the collision.
- (f1) $`(r,\theta,\gamma)\in\mathrm{Bad}_1`$ for a heavy root. This costs $Q'Ke_1$.
- (cx) The tags match but no further share is queried. That is, the event of Lemma 4 occurs for $`\mathsf{f}_{\mathcal{T}}`$ and $`\mathrm{tg}(s,\mathrm{rt}_t)`$, for some heavy preimage and some $`\mathcal{T}\in\mathrm{List}(\pi(s,\mathrm{rt}_1))`$. There are at most $KL$ such pairs, all fixed before $I$, so this costs $Q'KL\varepsilon_t$.
- (f2) The positions $J$ are lucky. The fork $s'$ extends the fork $s$ of its $q_1$. Take each heavy preimage at $s'$ whose $`\mathrm{rt}_1`$ is heavy at $s$, and the at most $L_2$ messages whose encoding agrees with its $\pi_2$ in at least $A_2$ columns. The event is that $J\subseteq S(\mathrm{msg})$ for one of these with $`|S(\mathrm{msg})|<A`$. This costs $Q'K_2L_2e_2$.
- (lk) The link positions are lucky. At an S2 fork $s''$, take the segments of $`\mathcal{D}_1^{*}(s'')`$ whose $\rho_1$ answers exactly one earlier $q_1$, whose $(q_1,d_2)$ gave an earlier fork $s'$ at which their preimage is heavy, and whose $`\mathrm{Enc}_2(\mathrm{msg})`$ agrees with $\pi_2$ in fewer than $A_2$ columns. The event is that one of them agrees at all $t_2$ positions. This costs $2^{-b_j}n_se_3\le 2^{-b_0}e_3$ per query.
- (ord) A fresh $q_2$ returns the field $J$ of a segment of $`\mathcal{D}_1^{*}(s'')`$, for an earlier S2 fork $s''$. This costs $Q^22^{13-500}$.
- (t) Im or Unb occurs. This costs $2^{-127}$.

*Claim B.* $\Phi_L$ implies a node event or a wallet event.

Suppose not. By Claim A, the record, preimages, openings and $v$ that we read from $`\mathcal{B}_u`$ are those of $`\mathcal{D}^{*}`$, whose first array is $`\mathcal{D}_1^{*}(s'')`$ for the node's S2 fork. Let msg be the message in the named part's segment, which only the analysis needs. The record is the derived one and the label is the part's class. Without (ord), $q_1$ and $q_2$ come before $s''$, and without (o') and (d'), the openings equal the tables.

So $\mathcal{R}$ tells us that (C0) holds, that $J\subseteq S(\mathrm{msg})$ against $`\pi(s,\mathrm{rt}_1)`$, that $`\mathrm{Enc}_2(\mathrm{msg})`$ agrees with $\pi_2$ at the link positions, and that $`\mathrm{tg}[c_h]=\mathrm{tv}_h`$ for all $h$. Without (lk) and (f2), we get $|S(\mathrm{msg})|\ge A$. Without (f1), Lemma 1 then gives $\mathcal{T}$ with $`v=v_{\mathcal{T}}`$ and $`\mathrm{sh}=\mathsf{f}_{\mathcal{T}}(I)`$, and without (t), FC(i) gives $`\mathrm{Ok}(x,v,\mathsf{f}_{\mathcal{T}})`$.

The tags match on $I$, so without (cx) a further point of $`\mathsf{f}_{\mathcal{T}}`$ is in the log. Interpolating through it gives the lead of $`\mathsf{f}_{\mathcal{T}}`$, which passes chk, and without Col no other lead does. So Dec returns the $w$ of Ok, and Lemma 3 gives the condition on Read. The part is Good, which is a contradiction.

**Step 7: the sum.** Each use of Lemma 10 gave a bound of the form $`\delta_ip_{\Phi}+c_i/\delta_i`$, which mentions $`p_{\Phi}`$ itself. Put $\delta_i=\sqrt{c_i/p}$, and let rest be the sum of the other terms of the events. Then $B^{\circ}=\mathrm{rest}+\sum(\delta_ip+c_i/\delta_i)$ and the bounds for Hit and Col add up to at most $B(p)$. If $`B(p)<p`$, then $`\sum\delta_i<1`$ and

```math
p_{\Phi}\Big(1-\sum\delta_i\Big)\le\mathrm{rest}+\sum c_i/\delta_i<p\Big(1-\sum\delta_i\Big).
```

So $`p_{\Phi}<p`$, and hence $`p_{\Phi}\le B^{\circ}`$. The only other case is $p=1$ with $B(1)\ge 1$, where the claim is trivial. ∎

### Admitting an upload

Soundness protects the ledger, but an aggregator has a worry of its own. It opens tree 2 with the help of subtree roots that the wallet uploaded. If it has not recomputed them all, a wrong one may turn up at a link position and leave the segment dead. Spot checks limit how much work a wallet can waste in this way.

**Lemma 7 (admission).** Let an aggregator check an upload completely, except that it recomputes from msg only $\kappa_0\ge 2$ independent samples of $t_2$ subtrees of tree 2, each sample drawn privately with one position per stratum. Suppose that the wallet cannot predict a node's link positions. Then an admitted proof needs nothing further from the wallet. Per submitted upload, the expected number of nodes in which its segment is dead before it is live is at most $`\max_{0\le\chi\le 1}\chi^{\kappa_0-1}(1-\chi)`$, which is 0.25, 0.15 and 0.105 for $\kappa_0=2,3,4$.

*Proof.* Let $\chi$ be the probability that $t_2$ positions, one per stratum, all lie in subtrees whose uploaded roots are correct. The upload is admitted with probability $\chi^{\kappa_0}$. Each node draws fresh positions and can open them with probability at least $\chi$, so the mean number of failures after admission is at most $(1-\chi)/\chi$. ∎

## F. Privacy and state

A wallet proof shows five points of a polynomial of degree 5, and a ciphertext under its lead. If the same polynomial were ever opened at a second set of points, the public would have what the extractor has. So the wallet must avoid that even when it is restored from a backup, cloned or updated, and even if its random numbers repeat.

### Deriving the randomness

Beside $`\mathsf{k}_0`$, a part has a 256-bit *randomness key* $`\mathsf{k}_c`$, which is in no circuit. Both come from a pseudorandom function of the wallet's seed, the identifier id, the transaction's shape (its numbers of inputs and outputs) and the part's public outputs. So does the pad that turns the sender's log into the payload.

For each proof the prover draws a fresh 256-bit nonce. It reads non and all its other randomness from

```math
H(\mathrm{coin},\mathsf{k}_c,\mathrm{id},\mathrm{bld},\mathrm{nonce},\mathrm{cl},x^{\circ},w).
```

It computes the assignment by a fixed rule, and takes the least $\nu_1,\nu_2$, in whatever order it searches for them. So if the nonce repeats, then either the whole proof repeats, or another input differs and the randomness is unrelated.

The string bld names the prover's *build*: its assignment rule, its search for $\nu_1,\nu_2$, and the layout by which it reads each random value from its own bits of the output. Programs that differ in any of these must have different bld. Otherwise two builds with the same seed, nonce and request could read the same non, and hence the same $\mathsf{f}$. They would commit to it under different roots and open it at different points, which gives away the key.

Gates, glue, enc and the format need no such care, since id and the class fix them. The string bld is never shown, and $`\mathsf{k}_0`$ does not depend on it, so Read still works from the seed.

### Simulation

In the **simulation game** the adversary has two requests.

- *New* draws uniform keys $`(\mathsf{k}_0,\mathsf{k}_c)`$ and returns bind.
- *Prove* takes the index of such a pair, a build that follows the rules above, a nonce, and $`(x^{\circ},w)\in\mathcal{R}_{\mathrm{cl}}`$ with that bind. The adversary chooses all of these, and gets the stub and the upload.

The simulator may program $G$. It sees only $(\mathrm{cl},x^{\circ})$, and which requests repeat an earlier one exactly, build included. Nodes need no simulation, since they are made from uploads, and the adversary can make its own proofs under keys that it knows.

No request reveals a key. If the parts whose keys will be shown are named when their keys are drawn, the adversary can draw those keys and run the prover itself, so the theorem still covers the other parts. It does not cover a key that is picked for showing after its proofs are seen.

There are $N'$ distinct requests. At most $`k_{*}`$ of them have any one key, or any one value of dx, counting across builds. $Q$ now counts the classical queries of all parties. We need $H$ to be pseudorandom in three ways.

- $`\varepsilon_{\mathrm{prg}}`$ is the advantage against $`H_{512}(\mathrm{td},\cdot)`$ as a generator.
- $`\varepsilon_{\mathrm{prf}}`$ is the multi-user advantage against $H$ as a pseudorandom function, under uniform 256-bit keys.
- $`\varepsilon_{\mathrm{kdf}}`$ is the advantage in telling $N'$ values $`H_{512}(\mathrm{kdf},\mathrm{dx},\mathrm{ek}_0,z)`$ from uniform. Each pair $`(\mathrm{dx},\mathrm{ek}_0)`$ is chosen after seeing the earlier values, and each $z$ is a fresh uniform string of $32(a-1)$ bits. If each key is used only once, $`\mathrm{ek}_0`$ counts as part of $z$.

Each is taken at the time of the game plus $`k_{*}Q`$ interpolations and calls of $H$. The salts in tree 1 add a statistical term, $`\varepsilon_{\mathrm{wi}}=\sqrt{2N'n2^{\sigma}/(2^{\sigma+256}-1)}`$, where $n$ is summed over the geometries in use.

**Theorem 2 (simulation).** Assume FC(ii). There is a simulator that a classical adversary can tell from the real prover with advantage at most

```math
\varepsilon_{\mathrm{prg}}+4\varepsilon_{\mathrm{prf}}+2\varepsilon_{\mathrm{kdf}}+3\varepsilon_{\mathrm{wi}}+k_{*}N'2^{-121}+k_{*}Q2^{-32a}+N'2^{32a-512}.
```

The idea is to switch to the simulation trapdoor, and then to take the witness key out of the tags and out of the committed polynomial. After that it serves only to encrypt, and the ciphertext can be made uniform.

*Proof.* Since bld fixes the program, a wallet proof is a function of $G$, the keys and the request. So a repeated request gets the stored answer, and we consider distinct requests.

A game with true randomness has an *ideal version*, in which the leaf values of tree 1 ignore the columns. They are drawn from the distribution $\mathcal{L}$ of Lemma 11, the hash of a uniform input, and opened salts are drawn from their conditional distribution. The proof of the base page's Theorem F1 puts the ideal version within $`\varepsilon_{\mathrm{wi}}/2`$ of the game. This holds jointly with all keys. That proof needs only that each single column is uniform given $\mathsf{S}$, the earlier proofs and the assignment, and Lemma 2 gives this because the tails are fresh. In an ideal version $`\mathrm{rt}_1`$ is independent of the prover's randomness, and by Lemma 2 the distribution of msg and the openings depends only on $(x,v,\rho_1,\mathrm{sh})$.

*Game 1.* Set $`\mathrm{crs}=H_{512}(\mathrm{td},z^{*})`$ for a uniform $`z^{*}`$, and replace the functions keyed by $`\mathsf{k}_c`$ with random ones. This costs $`\varepsilon_{\mathrm{prg}}+\varepsilon_{\mathrm{prf}}`$. Distinct requests have distinct keys or inputs, so each proof now has true randomness, and the layout no longer matters.

*Game 2.* Make the assignments from $`z^{*}`$, for the same $(x,v,\mathsf{f})$ and tags. The two ideal versions agree, so this costs $`\varepsilon_{\mathrm{wi}}`$. Now the assignment rule does not matter either.

*Game 3.* The part key now serves only as a key. Replace $`(\mathsf{k}_1,\mathrm{ek}_0,\mathrm{mask})`$ with uniform strings, so that bind is uniform and independent. Then replace the outputs under $`\mathsf{k}_1`$ with fresh uniform strings. This costs $`2\varepsilon_{\mathrm{prf}}`$, plus $`k_{*}N'2^{-121}`$ for two equal values of non under one key. Now $\mathsf{a}$ is uniform, fresh for each proof, and independent of ek.

*Game 4.* Draw the table tg uniformly. Once $I$ is known, program $G$ to agree with it only at the $\tau$ points $`(\mathrm{dx},c_h,\mathrm{sh}_h)`$. Call $(\mathrm{dx},c,\mathsf{f}(c))$, for $c\in\mathcal{I}$, the *tag inputs* of a proof. Games 3 and 4 are identical until one of two events occurs.

- Early: a new tag input was queried before, or is a tag input of an earlier proof. Each $\mathsf{f}(c)$ is uniform given the past, so this has probability at most $`k_{*}Q2^{-32a}`$.
- Late: the adversary later queries a tag input with $c\notin I$. This implies the event $\mathrm{Late}'$, that one of its queries interpolates with sh to a lead whose kdf value is that proof's $\mathrm{chk}\Vert\mathsf{k}$. We can test for $\mathrm{Late}'$ from $\mathrm{chk}\Vert\mathsf{k}$ without knowing ek, so we can bound it in a later game.

*Game 5.* Commit to $\mathsf{a}$ with lead 0, while still encrypting $v$ under ek. In both ideal versions, $`\mathrm{rt}_1`$, $`\mathrm{rt}_t`$ and $I$ are independent of $\mathsf{a}$. So sh is uniform whatever the lead, by the Vandermonde matrix, and the rest has the same distribution. This costs $`\varepsilon_{\mathrm{wi}}`$.

*Game 6.* Now ek is used only in the kdf. Replace $\mathrm{chk}\Vert\mathsf{k}$ with uniform strings, at a cost of $`\varepsilon_{\mathrm{kdf}}`$. A uniform 512-bit string is a kdf value for a given dx with probability at most $2^{32a-512}$. So, back in Game 4, $\mathrm{Late}'$ has probability at most $`\varepsilon_{\mathrm{wi}}+\varepsilon_{\mathrm{kdf}}+N'2^{32a-512}`$.

*Game 7.* Replace the pads with uniform strings. Since enc reads none of the keys of Section B, this costs $`\varepsilon_{\mathrm{prf}}`$. Now $v$ is uniform on its format and no witness is used. This game is the simulator. ∎

### What the bound gives

Take $N'=2^{37}$ proofs and $a=5$. Then $`\varepsilon_{\mathrm{wi}}=2^{-101}`$ for one geometry, and the term for equal values of non is $`k_{*}2^{-84}`$. That term is a real loss: equal non and pay under one key repeat $\mathsf{f}$, and the two stubs then give ek.

If we apply Claim 1 of [Bertoni et al.](https://eprint.iacr.org/2023/342) to keyed use, a hybrid over the proofs gives $`\varepsilon_{\mathrm{kdf}}\approx N't2^{-128}`$ at time $t$. That is 91 bits for this term, before constants and the added time in Theorem 2. It would be 123 bits if each key were used once, but proving again under a new anchor is the normal case. For $N'=2^{43}$, one proof for each part at the ledger's limit, the hybrid gives 85 bits and the term for non is $`k_{*}2^{-78}`$.

The hybrid is needed only if we assume pseudorandomness for one value at a time. Claim 1 also applies to the whole game of $`\varepsilon_{\mathrm{kdf}}`$, and then the loss is $k'$ in place of $N'$, where $`k'\le k_{*}`$ is the largest number of requests with one value of dx. A new anchor changes dx, so it does not raise $k'$. Against a random oracle, the values are uniform until two of their inputs coincide, which has probability at most $k'N'2^{-129}$, or a call hits one of these inputs. A call names dx, so it has at most $k'$ targets, each hit with probability $2^{-128}$. The claim bounds success at guessing which case holds, so its capacity term counts twice in an advantage. Hence for $t$ calls

```math
\varepsilon_{\mathrm{kdf}}\le k'(t+N')2^{-128}+(t+N')^22^{-512}.
```

A tag query also names dx, so for a game of time $T$ the test for $\mathrm{Late}'$ adds at most $k'T$ calls. Then $`2\varepsilon_{\mathrm{kdf}}`$ reaches 1 at about $T=2^{126}$ for $k'=1$, and $2^{119}$ for $k'=16$. Sets 4 and 5 of Section H keep $a=5$, so all these figures hold for them too.

For comparison, a generic search for one upload's key costs $2^{160}$, or $2^{80}$ quantum steps. The classical cost falls to $`2^{160}/k_{*}`$ for one of $`k_{*}`$ proofs with the same dx, and to $2^{128}$ once that part's $`\mathrm{ek}_0`$ is known, in which case a quantum search takes $2^{64}$ steps. Each further symbol adds 32 bits to the key and $4\tau=20$ bytes to the stub, so a 256-bit key costs 60 bytes more.

### Lost state

The adversary picks nonces and builds, and reuses keys. So the game covers provers that lose their state, or are restored, rolled back, cloned or updated, provided that no two programs share a bld. The proof system has no registration, session or counter. Each shape of transaction has one format, and $\tau$ and $a$ must be fixed for the whole network.

The theorem does take part keys to be uniform, and deriving them is the ledger's job. In [the registry design](../systems/registry-specification.md) that derivation depends on counters that the wallet keeps on its host computer. If a rollback repeats a part key with other inputs, then holders of $`\mathsf{k}_0`$ see the sum of the two logs.

### What a viewer learns

The part key may be held by a delegated prover, or by someone allowed to view an account, an epoch or a single part. Whoever holds both $`\mathsf{k}_0`$ and the upload learns the witness after $2^{32(a-5)}$ work, which by default means at once. For this reason no ledger rule may accept an upload itself as evidence: on chain, $v$ would be open to every holder of $`\mathsf{k}_0`$. Keels and open bodies show linear functions of $v$, and what a viewer can learn from these alone is an open question.

The *plain variant*, also a choice for the whole network, removes this leak. It makes all of $\mathsf{f}$ random and carries no payload. Theorems 1 and 2 hold for it without Read, Unb and Game 3, but the sender's log then takes bytes of its own.

## G. Lower bounds

Every wallet proof leaves two digests on chain, and every node leaves a keel. How much smaller could these be? We give two lower bounds for digests and one for keels, each for a restricted class of schemes. Symbols in this section are local to it.

### G1. Bits per round, for any security proof

If validators derive a proof's challenge, they have to be told where to query $G$. Suppose that this point could take only $2^{40}$ equally likely values. A cheater would pick one, learn its challenge, and then draw commitments tailored to that challenge until one landed on the same point, which takes about $2^{40}$ tries. So the point needs about as much entropy as the scheme has bits of security, and no aggregator can compress entropy away. Theorem 3 makes this precise, and shows that grinding does not help.

**The class.** $G$ is a finite table of uniform bits. A block has $n$ wallet proofs of $r$ rounds each, so $M=nr$ rounds in all. Their statements $x_1,\ldots,x_n$ are distinct, and drawn independently of $G$.

In round $i$, a wallet draws $\sigma$-bit strings $d$ independently from a distribution $\mu_i$. It stops when the point $`y=(x,d_1,\ldots,d_{i-1},d)`$ is *valid*, meaning that $G(y)=(0^b,\rho)$ for some $\rho$, or when it reaches a limit on tries. It keeps the last try, and queries no other points. $P$ bounds the mean number of tries, and $\phi$ bounds the probability that some grind in a block reaches the limit.

Aggregators are arbitrary, but *complete*. That is, for every oracle, wallet proofs that have valid points and pass some test without $G$ give a self-delimiting string $B$ that the verifier $V^G(x,B)$ accepts, making $q_V\ge M$ distinct queries. The scheme has $\lambda$ bits of security: in time $t$, a cheater makes $V$ accept a false statement with probability at most $t2^{-\lambda}$.

We also need each challenge to matter, in that knowing it early lets one cheat.

**Hypothesis (critical rounds).** For each slot $j$ and round $i$, there is a cheater for a false statement. It makes valid rounds before $i$, querying only their points. Given any $\rho$, it samples a $d$ that has distribution $\mu_i$ and is independent of everything else, in time $c\ge 1$ and without $G$. It then finishes a proof that passes whenever $G(y)=(0^b,\rho)$.

Let experiment C draw $\rho$, sample $d$, and run the rest, $V$ included, under the reprogrammed oracle $G'=G[y\mapsto(0^b,\rho)]$. The hypothesis also says that the probabilities that $V$ queries the point of $(j,i)$ in C and in the honest experiment differ by at most $\delta$, as zero knowledge for a hard language would ensure. The bound $\phi$ holds for blocks with the cheater too, and $t_0$ bounds the time of one block, with a full grind by the cheater and one more sample.

**Theorem 3 (bits per round).** For a scheme in this class with critical rounds, and $\eta=\delta+3\phi+2t_02^{-\lambda}$,

```math
\mathbb{E}|B|/M\ \ge\ \lambda-\log_2 c-(\log_2 P-b)-\log_2(eq_V/M)-2.2-\eta(\lambda+\sigma+b).
```

So for $P\approx 2^b$ and small $\eta$, a round costs at least $\lambda-4-\log_2(q_V/M)-\log_2 c$ bits. In this class, one can save only the bits that the verifier searches for, and those that a cheater must pay for in slow sampling.

*Proof.* (1) *The verifier queries the honest points.* In C, $V^{G'}$ accepts unless a grind fails, and $V^G$ acts in the same way unless it queries $y$. So $V^{G'}$ misses $y$ with probability at most $\phi+t_02^{-\lambda}$. Hence each honest point is valid and queried, except with probability $\eta$.

(2) *A kept string is unlikely.* Let the cheater grind like a wallet, with a dummy $\rho$. Its $d$ has the honest distribution, because $G$ on the points of round $i$ is independent of the earlier rounds. It reads the true $\rho$, and samples $\lceil 2^a\rceil$ times for this $\rho$. If $\mu_i(d)\ge 2^{-a}$, it meets $d$ again with probability at least $1-1/e>1/1.6$, and can then forge. So $`\Pr[\mu_i(d)\ge 2^{-a}]\le\eta+2^{a-a^{*}}`$, where $`a^{*}=\lambda-\log_2(1.6c)`$. Integrating the complement over $`0\le a\le a^{*}`$ gives

```math
\mathbb{E}[-\log_2\mu_i(d)]\ge a^{*}-\log_2 e-\eta\lambda\ge\lambda-\log_2 c-2.2-\eta\lambda.
```

(3) *The kept strings have entropy even given the oracle.* Fix $G$, $x$ and the earlier strings, and let $\beta$ be the mass of the invalid strings. A value $d$ is kept with probability at most $\mu_i(d)\sum_k\beta^k$, where $k$ runs from 0 to just below the limit. This sum is the mean number of tries. By Jensen's inequality and the chain rule, the entropy of all the kept strings given $(G,x)$ is at least $M(\lambda-\log_2 c-2.2-\eta\lambda-\log_2 P)$.

(4) *The block describes them.* Fix $x$ and the randomness of $V$. Let $Z$ be the set of indices of those queries of $V$ that are at valid honest points. We encode $G$ and the kept strings by giving $B$; the set $Z$, in $M\log_2(eq_V/M)$ bits; the answers to the queries of $V$ in order, without the $b$ zeros at $Z$; the rest of the table; and the $M-|Z|$ other strings. A point shows its slot and round, so this can be decoded. The joint entropy is therefore at most

```math
\mathbb{E}|B|+M\log_2(eq_V/M)+|G|-b\,\mathbb{E}|Z|+\sigma\,\mathbb{E}(M-|Z|).
```

By (1), $\mathbb{E}|Z|\ge M(1-\eta)$. The joint entropy is also at least $|G|$ plus the bound in (3), and the theorem follows. ∎

If a cheater can resample by changing a nonce under a random hash, then $c=1$. If each sample needs a whole new commitment, we estimate $c$ to be at most about $2^{24}$, which is our wallet's whole time (Section H) counted in grinding tries.

We have not proved that the rounds of our own wallet proof are critical. The class also leaves out queries that the verifier never sees, such as most of our tags, as well as data carried inside $x$, roots shared between proofs, and challenges drawn from $H$.

### G2. Bits per round, for reductions to collisions

Theorem 3 leaves room for digests of about $\lambda$ bits, and ours have nearly $2\lambda$. The second bound suggests that this gap is the price of assuming only that $H$ resists collisions and multi-collisions.

To get a collision, a reduction rewinds until the adversary opens the same digest again. If the adversary has $Q'$ successful grinds to choose from, that can take $Q'$ runs of time $T$. Once $Q'T$ exceeds $2^{\sigma}$, the reduction might as well have found a preimage by itself.

**The class.** Let $h$ be a random function with $\sigma$ output bits. In the *binding game*, an adversary wins by opening a digest to a message that contains the digest's own challenge. That is, it outputs $(x,\mathsf{m})$ with $G(x,h(\mathsf{m}))=(0^b,\rho)$ and $\mathsf{m}=(\rho,z)$, where $z$ has $4\sigma$ bits.

In a *pattern problem*, a challenge is drawn independently of $h$, the solver outputs distinct inputs, and the verdict depends only on the challenge and their values under $h$. Collisions, multi-collisions, near-collisions and preimages of a random value are all of this kind.

A reduction $R$ tries to solve a pattern problem using an adversary for the binding game. It queries $h$, answers the adversary's queries to $G$ as it likes, and may rewind it. It makes $q$ queries to $h$, including those of its output. It answers $q_A$ queries to $G$ in all, and never sees the adversary's queries to $h$. It completes $N_A$ runs of the adversary, with or without an output, and is charged $T$ for each. Being black-box, it must work with every adversary that makes $Q$ queries to $G$, however that adversary finds its output.

**Theorem 4 (black-box reductions).** Let $Q'=Q2^{-b}\ge 2$ and $QT\ge 2^{\sigma+b+1}$. There is an inefficient adversary $A$ that makes $Q$ queries to $G$ and wins the binding game with probability at least $1-1/e-e^{-\sigma}-\sigma^22^{-2\sigma}$, and has the following property. For every $R$, some algorithm with $q+q_A+N_AT$ queries to $h$ and no access to $A$ solves the pattern problem with the same probability as $R^A$, up to an error of $N_Ae^{-\sigma}+(q+N_A\sigma 2^{\sigma})^22^{-4\sigma}$.

*Proof.* The adversary queries random digests, and inverts one of them by brute force at the end. It takes its randomness from a random function of its *vertex*, which is its input together with all the answers so far. At a vertex $v$ of depth $`k<Q`$, it queries $(k,d_v)$ for a uniform $d_v$. An edge out of $v$ with answer $(0^b,\rho)$ is marked *good* with probability $1/Q'$. After $Q$ queries, $A$ takes the first good edge on its path. With randomness fixed by that edge, it tries up to $\sigma 2^{\sigma}$ uniform $z$ until $h(\rho,z)=d_v$, and outputs the result. Against a random $G$ each edge is good with probability $1/Q$, and distinct tries all fail with probability at most $e^{-\sigma}$. This gives the winning probability.

Now call the function that $R$ sees $h'$, and sample it lazily. Replace each search by drawing one uniform $z$ and setting $h'(\rho,z)=d_v$. Nothing changes unless a search fails, or one of its tries meets another point that is touched. This is the stated error.

We simulate this view by $h'=h\circ\pi$, for an injection $\pi$ that we build lazily. A new query of $R$ is mapped to an unused input. A new vertex reserves an unused input $u_v$ and gets $d_v=h(u_v)$, so that we know one preimage in advance. When a run is completed, we decide its undecided edges from the top until one is good. For an edge out of $v$ with answer $(0^b,\rho)$ there are two cases.

- If $u_v$ is still reserved, make the edge good with probability $1/Q'$, and if so spend $u_v$ by setting $\pi(\rho,z)=u_v$.
- If $u_v$ is spent, query $T$ unused inputs. One of them has the value $d_v$ with probability at least $1-e^{-2/Q'}\ge 1/Q'$. Discard successes at random to make this exactly $1/Q'$. On a success the edge is good, and we map $(\rho,z)$ to that input.

These decisions are independent of the view. If $u_v$ is spent, then an earlier run decided all the edges above $v$. So of the spent vertices on a path only the deepest can have an undecided edge, and a run costs at most one search of $T$ queries. Finally, $\pi$ maps the output of $R$ to distinct inputs of $h$ with the same values. ∎

So in this range a reduction of this class does no better than a generic algorithm with the cost that it is charged, $q+q_A+N_AT$. What that means for $\lambda$ bits of security depends slightly on how we count the adversary's cost.

- With $Q=T=2^{\lambda-1}$, the queries and the time add up to $2^{\lambda}$. A reduction can then prove something only if $\sigma+b\ge 2\lambda-2$.
- With $Q=T=2^{\lambda}$ and the queries counted inside $T$, the condition is $\sigma+b\ge 2\lambda$. The generic algorithm may now cost twice what the reduction is charged, which is harmless only for assumptions stated as work factors.

At $\lambda=100$ and $b=22$, these give 22 and 23 bytes per digest, against our 24. That the bound applies to our wallet proof is only a sketch. Each of its digests should contain the binding game, because a prover who knows the wallet's challenge $r$ or $J$ (Section A) before committing can forge, and the salts supply $z$.

Some routes to shorter digests lie outside the class. The verifier might search for some of a digest's bits, as [Pornin](https://eprint.iacr.org/2022/938) does for truncated signatures. Or the proof might rest on a keyed problem with two stages, or on some other assumption that is not a pattern problem.

### G3. Data or keel

Could a verifier force data into the query log by checking only a few of the prover's queries? The trouble is that a prover can make up the answers to most of its queries, and hope that the verifier looks only at those that it really asked.

Suppose that some parties, the *holders*, know a string $\mathcal{B}$ that has min-entropy $\mathsf{H}$ given $G$ and everyone else's randomness. They are the first to ask at most $M$ points of $G$, each described in $l$ bits, and all that they send has a self-delimiting encoding of $E$ bits. The verifier runs after the others have finished, and accepts honest runs under every oracle. It and any other parties who are not holders ask at most $t$ of these points between them.

**Proposition 5 (data or keel).** Let an extractor read only the evidence and the set of entries in the query log. Let $\kappa'$ bound the probability that the verifier accepts and the extractor does not return $\mathcal{B}$, for every adversary that runs the honest code but may answer that code's queries itself. Then $\kappa'\ge\psi^t/4$, where

```math
\psi=\min\Big(1,\ \frac{\mathsf{H}-E-tl-\lceil\log_2(M+1)\rceil-2}{2Ml}\Big),
```

provided that $\psi$ is positive.

*Proof.* The adversary plays all parties but the verifier. It forwards each point that a holder is first to ask to $G$ with probability $\psi$, and otherwise answers it privately. Let $G_0$ have the private answers at the points that are not forwarded, and agree with $G$ elsewhere. It is a random oracle, and the honest run under it is independent of these choices. Take those of the holders' points that anyone else asks in that run, and pad their number to $t$ with dummy choices. All of them are forwarded with probability $\psi^t$, independently of the run. Then the real run is that honest run, so the verifier accepts, and every query of a party that is not a holder is in the log.

Given this, with probability at least $1/2$ at most $2\psi M$ other points are forwarded. In that case the extractor's input is a function of $G_0$, the others' randomness and a string of $\mathsf{H}-2$ bits. So the probability that this case occurs and the extractor returns $\mathcal{B}$ is at most $1/4$, and it fails with probability at least $1/4$. ∎

So if the holders send much less than the data, each checked point lowers the error by a factor of at most about $2Ml/\mathsf{H}$. For our keel $Ml\approx 8|\mathcal{B}|$, and we want an error of $2^{-83}$ before grinding. This needs $t\ge 21$ if $\mathcal{B}$ has full entropy, or $t\ge 15$ if only the ciphertexts count. We check 957 points (87 columns, with 10 levels above each), so here the bound leaves a good deal of room. It also applies only to extractors that neither rewind nor program the oracle.

## H. Parameters and costs

We compute the sizes and bits in this section with [a parameter search](../../code/recursion/keeled-escrow-nodes/parameters.py), [a script for the bound and for covers](../../code/recursion/keeled-escrow-nodes/covers.py) and [one for the remaining figures](../../code/recursion/keeled-escrow-nodes/figures.py). A figure in bits is the $\log_2 T$ at which $B(p)$ reaches $1/2$, with $Q=T$ and $T'=4T+2^{93}$.

The $2^{93}$ is our estimate of the decoding time $t_E$. A slot has about $2^{15}$ keel columns, so $2^{43}$ parts need $2^{58}$, and Verify allows $2^{59}$. The extractor list-decodes each of the four rows, and keeps the tuples that agree on $A_3$ common columns. By Theorem 9.5 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) this takes near-linear time, and we allow the decoder $2^{32}$ steps per symbol. The count in Section I of the base page gives $2^{17.3}$ at rate 1/4 and $2^{19.2}$ at rate 1/16, before logarithmic factors. A decoder 16 times as slow as we allow would cost less than 0.1 bit. The term $4T$ counts an interpolation as one unit of time. Counting it as $c$ units would cost about $\frac{1}{2}\log_2((3+c)/4)$ bits on the digest terms.

### Wallet proofs

We size the registry design's payment with two inputs and two outputs, as the prototype of Section I compiles it, with $m=368$, $k_0=7116$ and $P=222$. That design signs with [our ladder hypertrees](../signing/ladder-hypertree-signatures.md), hash-based signatures that take 640 hash calls to check. The prototype substitutes the skip set from that page, at 656 calls per signature and about 1,800 BLAKE3 calls for the whole payment.

The table gives five sets of parameters. All have $b=22$, $n\approx 65500$ and $n_2\approx 10^6$. The tag error $\varepsilon_t$ is $2^{-100.4}$ with five shares, and $2^{-119.3}$ with six. The aggregator's time per transaction is an estimate from the base page's cost model, at about 76 µs per proved hash call. To this it adds 43 to 45 ms, of which 16 commit the segment, 14 go to the checks on columns and their sumchecks, and the rest to products at the wallet's positions, subtrees of tree 2 and grinding. The keel and cover take another 7 to 9 ms, at 1,024 slots.

| | Set 1 | Set 2 | Set 3 | Set 4 | Set 5 |
| --- | --- | --- | --- | --- | --- |
| Bits | 100.0 | 100.0 | 100.0 | 120.0 | 120.1 |
| Bound on collisions | work-factor | work-factor | quadratic | quadratic | work-factor |
| $p$ | 1 | 1/2 | 1/2 | 1/2 | 1/2 |
| First digest: $\sigma_1$, $K$ | 192, 128 | 192, 128 | 192, 128 | 240, 48 | 240, 32 |
| Second digest: $\sigma_2$, $K_2$ | 192, 128 | 192, 64 | 192, 64 | 256, 16 | 256, 16 |
| Trees and wide digests: $\sigma$, $\sigma_w$ | 512, 416 | 512, 416 | 336, 320 | 400, 400 | 512, 512 |
| Positions: $t$, $L$ | 60, 253 | 59, 251 | 59, 251 | 69, 252 | 70, 127 |
| Link positions: $t_2$, $b_0$, $L_2$ | 33, 14, 28 | 33, 14, 28 | 33, 14, 28 | 41, 13, 21 | 41, 11, 28 |
| Shares $\tau$ | 5 | 5 | 5 | 6 | 6 |
| Stub: digests + shares, bytes | 48 + 100 | 48 + 100 | 48 + 100 | 62 + 120 | 62 + 120 |
| Proved hash calls | 2,134 | 2,109 | 1,682 | 2,263 | 2,478 |
| Aggregator, ms | 215 | 213 | 179 | 228 | 244 |
| Upload, MB | 2.65 | 2.64 | 2.54 | 2.62 | 2.68 |

At 100 bits, the short digests use most of the budget. In set 2 at $T=2^{100}$, their terms are 0.122 and 0.204, the positions add 0.078, and everything else comes to 0.09.

The adversary runs the honest parties too, and they alone make about $2^{60}$ queries for $2^{37}$ parts. With the best $p$, the bound is then $2^{-32}$ in set 2 and $2^{-40}$ in set 3. At the limit of $2^{43}$ parts these become $2^{-29.5}$ and $2^{-35.9}$, and at $Q=2^{80}$ both are about $2^{-22}$.

Under the work-factor bound, and with $T'=4T+2^{93}$, $B(p)$ never falls below $2^{-34}$, because $`a_{256}(T')`$ charges the $2^{93}$ steps of decoding against a work factor of $2^{127}$. So from $2^{60}$ to $2^{80}$ queries set 5 stays at $2^{-34}$, despite its 120 bits, while set 4 goes from $2^{-61}$ to $2^{-41}$.

### Nodes

| Bits | $`\sigma_{\ell}`$ | $`K_{\ell}`$ | $`b_{\ell}`$ | $b_w$ | $\sigma_G$ | $e_N$ |
| --- | --- | --- | --- | --- | --- | --- |
| 100 | 216 | 128 | 12 | 16 | 216 | $2^{-105}$ |
| 120 | 256 | 64 | 14 | 18 | 256 | $2^{-125}$ |

A leaf node of 1,024 slots has 125 listed rounds, or 79 if each round of the degree-2 sumchecks handles three variables (Section C). The byte ranges given below cover both choices. For the bound we set $`r_{\ell}=140`$, $r_w=10$, $r_T=6$, $N_T=2^{31}$ and $w_T=2^{12}$, values that suffice for up to 8,192 slots. Each listed round has $e_j\le 128/2^{128}$; hence $`K_{\ell}2^{-b_{\ell}}e_j`$ is at most $2^{-126}$ for the first row and $2^{-129}$ for the second.

The rounds that draw positions grind more. In a leaf node, K2 has $\log_2 n_s+12$ zero bits (at least 20), and the position rounds of S10 have $\log_2 n_s+11$ (at least 18). In a cover they have 24 and 20. All of a node's codes take the agreement to be 33/32 of $\sqrt{n(D-1)}$ ($\mu=16$ in Fact M), which gives lists of 16 to 49.

### Bytes on chain

Beside its statement, a transaction leaves its stub, and a fraction of a leaf node and of a cover. At 100 bits, with eight leaf nodes of 1,024 slots under one cover, that is 148 bytes for the stub (48 of digests and 100 of shares) and 33 to 35 for the nodes.

A leaf node discloses 0.40 to 0.47 MB per slot. Its keel has columns of 64 bytes, under a cap of at most $2^{15}$ entries. The cover takes the eight leaf nodes and an older cover. It has less to disclose, and uses rate 1/16 with a cap of at most $2^{12}$ entries. So its keel has only 42 columns and takes 15.2 kB, beside 2.0 to 3.3 kB of digests. With one leaf node under it, the keel takes 11.8 kB.

| Live slots in a leaf node | Its keel, kB | Its digests, kB | Bytes per transaction, eight leaf nodes per cover | With one per cover |
| --- | --- | --- | --- | --- |
| 128 | 22.5 | 2.4–3.6 | 357–370 | 447–467 |
| 1,024 | 29.1 (87 columns) | 2.6–4.0 | 181–183 | 192–195 |
| 4,096 | 33.0 | 3.1–4.6 | 157–158 | 160–161 |
| 1,024, at 120 bits | 41.5 | 3.1–4.7 | 228–231 | 243–249 |

The map and label add about 3 bytes. Against this, the payload saves the ledger the 85 bytes of the sender's log, which brings 181–183 down to a net 96–98. The registry design's log takes 101 bytes with its authentication tag, and crediting all of them would give 80–82. But how a wallet would find its own parts without that tag is open, since Read needs a part's whole statement.

Filling nodes takes traffic. A leaf node holds only one geometry, and a ledger needs several (the registry design has three). One full node of 1,024 slots in each 75 s block is 14 transactions per second of that geometry, and eight of them are 109.

A cut costs 32 bytes, and does not remove a covered node's digests or keel. Whoever kept the uploads can prove them again in a larger node, at full cost. The old node can then go, but only if no remaining cover has it as a child.

### Bodies and covers

A leaf node of 1,024 slots has a body of 2.5 to 2.8 MB, cap included, on which Check makes 21,000 to 23,000 hash calls. A cover of eight proves 173,000 to 193,000 calls, which we estimate at 16 to 17 s of one core for each candidate block. Its own body has 0.7 MB and takes only 7,000 calls to check, so covering covers does not make them grow.

Every block is relayed with this 0.7 MB, against [17.7 kB](../../code/shared/tachyon-sizes/) for the proof of a Tachyon block. With eight leaf nodes, that adds 84 to 90 bytes per transaction until the next cover replaces it. With one leaf node, the cover takes about 3 s and its body has 0.5 MB, so the block is relayed with 650 to 690 bytes of proof per transaction in all.

### Time and memory

We [timed](../../code/recursion/keeled-escrow-nodes/rates.out) the prototype's wallet proof, and the steps that this page adds to it, on one core of a Xeon Platinum 8375C. Our timings of $G$ use a stand-in with the cost of SHAKE256.

**Wallet.** The wallet proof of the prototype takes 0.34 s. A grind takes 0.31 s on average, and 4.6 times that at the 99th percentile. The 2.9 million tags and their tree take 0.20 s, and the encoding and hashing for tree 2 take 0.15 s. With two grinds, that makes 1.3 s on average. The wallet's two encodings take 120 MB and 128 MB.

**Aggregator.** Beside the time in the table, admitting an upload takes about 26 ms: 14 ms for the checks of the wallet proof, and 12 ms to recompute two samples of subtrees (Lemma 7). A node's codewords take 29 to 34 GB at 1,024 slots, and 115 to 136 GB at 4,096. A valid upload that is sent to many aggregators costs each of them this work for a single fee, and how to price that is open.

**Validator.** We estimate 15 µs per part and 25 to 30 ms per node, which a late joiner pays for the whole history. For a part, we add the calls for dx, $q_2$, the tags and the longer record to the 11 µs in which the prototype derives a record. For a node, we take the 23 ms in which the prototype's block proof is verified, and add 0.5 ms for the keel and up to 7 ms for the weights that the node adds to its cover.

### Comparisons

Against the base page's non-interactive mode, at 100 bits and 1,024 slots, we go from 388 bytes per transaction to between 181 and 195, and drop registration.

Against recursion that assumes extraction, the theorem is expensive. In the registry design, plain recursion keeps the sender's log and an estimated 2.1 kB per block after pruning. Its upload has 88 kB, where ours is about 30 times as large. With [a wide prover](../short-proofs/wide-aggregation-level.md) it aggregates in 10 to 14 ms per transaction, where we estimate 13 to 21 times that. [A tower of hidden Keccak layers](keccak-layer-tower.md) brings its newest proof down to about 15 kB, under that page's Assumption 1 and with 0.20 to 0.36 s of verification.

[The sieve cascade](sieve-cascade-extraction.md) also proves extraction, and adds no bytes per transaction. But its extractor recovers only wallet proofs, and its block proofs cannot be merged.

### Two ideas for trimming

Both would need their own proofs. First, the tags could be a proof of work, as in [Kondi and shelat](https://eprint.iacr.org/2022/393) and [Ganesh et al.](https://eprint.iacr.org/2022/1618) After $\rho_1$, the wallet would search for five points whose tags have 20 zero bits. This should give the same $2^{-100}$ with no tag tree, saving the aggregator 55 to 81 hash calls, or 4 to 6 ms. It would cost 5.2 million queries, and about 14 bytes of indices.

Second, the sieves of the cascade force data through the oracle without any paths, in 9.6 kB for about $2^{31}$ queries. They might replace our keel of 29 kB.

## I. Code and Lean

[The code for this page](../../code/recursion/keeled-escrow-nodes/) has the scripts of Section H, the timed kernels for tags, grinding, tree 2 and the keel, and toy models of the key lanes and of the keel with Vis.

[A prototype](../../code/shared/escrow-ledger-seal/) gives us the shape of the circuit and the times of its proofs. It compiles the registry design's payment, with the ladder hypertrees' skip set in place of that design's own signature parameters. It adds the keys and encryption of Section B, and tests the circuit by fuzzing. It has no tags, so it measures costs and is not a sound system. Its aggregator uses the variant block proof in Section J of the base page, which is bit-sliced across 128 wallet proofs with shared positions, and takes 68 ms per wallet proof.

That is about a third of our estimate for a node, though for a smaller job, so it would be good to carry Theorem 1 over to this layout. The theorem uses only three things about the node protocol: Lemma 5, the form of Check and the disclosure property. Proving these for the variant is an open problem. It would first need separate positions for each wallet proof, and its own weights for K3.

The theorems of this page are argued on paper, and Lean proves some of their steps. [This page's folder](../../lean/recursion/keeled-escrow-nodes/) has the step that adds (C5) to Theorem B1 in Lemma 1 (`share_check`), the count behind Lemma 4 (`further_share`, `default_tags`) and Step 7 of Theorem 1 (`self_bound`). [The base page's folder](../../lean/recursion/registered-escrow-leaves/) has Theorem B1 for any rows, with glue on any of them and the count of Fact M as a hypothesis (`IOP.soundness_pub`). It also has Lemmas 9 and 10(a) in a finite model (`Fork.fork_deviation`, `Fork.digest_many`).

## J. Related work

The closest work is that of [Ganesh et al.](https://eprint.iacr.org/2022/1618) and [Badertscher et al.](https://eprint.iacr.org/2024/1549), who extract from succinct proofs without rewinding. Both force an encoded witness through the oracle, as our keel does, and our witness key follows Section 5.2 of the latter. [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) show that the proofs of [Micali](https://doi.org/10.1137/s0097539795284959) and of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) need no such addition, since their trees are built with the oracle. [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) force evaluations of a polynomial through the oracle in order to aggregate signatures. [Kondi and shelat](https://eprint.iacr.org/2022/393) improve that method, and bound how well such extractors can do.

Our tags follow a longer line of extraction from hashed shares or responses. As [Rotem and Tessaro](https://eprint.iacr.org/2024/1724) recount, it begins with Pass, whose prover commits to many responses and opens the one that a hash picks, and with [Fischlin](https://doi.org/10.1007/11535218_10), whose prover searches among them as a proof of work. It continues in the work of [Unruh](https://eprint.iacr.org/2014/587), of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270), and for many rounds of Rotem and Tessaro themselves. [Feneuil and Rivain](https://eprint.iacr.org/2022/1407) open a few of many threshold shares, with the same binomial error as Lemma 4. [Kosba et al.](https://eprint.iacr.org/2015/1093) and [Abdolmaleki, Glaeser, Ramacher and Slamanig](https://eprint.iacr.org/2023/097) encrypt the witness and give the simulator a trapdoor branch.

[Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) and [Chen](https://eprint.iacr.org/2025/1905) derive challenges outside the circuit from short commitments, and prove the openings later. [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737) analyze arguments with such commitments by rewinding, and [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) do so after Fiat–Shamir. Tables of most frequent answers appear in the study of Kilian's protocol by [Chiesa et al.](https://eprint.iacr.org/2024/1434), and [Bitansky, Kalai and Paneth](https://eprint.iacr.org/2017/488) study the multi-collision resistance on which our short digests rest. [Komargodski, Naor and Yogev](https://eprint.iacr.org/2017/486) and [Berman et al.](https://eprint.iacr.org/2017/489) study it concurrently for keyed hashes, and the former build succinct commitments with local openings from it.

On depth, [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) bound the security of recursion given straight-line extractors. They apply this to constructions in richer oracle models, such as the arithmetized random oracle of [Chen et al.](https://eprint.iacr.org/2023/587), which reaches any depth by proving calls of the oracle itself. Campanelli, Fiore and Pancholi ask [when arbitrary depth can be proved secure](https://eprint.iacr.org/2025/1413), and treat [unbounded depth in the algebraic group model](https://eprint.iacr.org/2025/2086). [Bünz, Mishra, Nguyen and Wang](https://eprint.iacr.org/2024/474) and [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) accumulate proofs with spot checks in place of homomorphic commitments. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) prove limits on recursion relative to a random oracle.

Step (1) of Theorem 3 is like Theorem 9 of Chalkias, Garillot, Kondi and Nikolaenko, by which the verifier of an aggregate signature must query every nonce. [Note 000001](../../../000001-threshold-ml-dsa/ideas/walls/aggregation-bounds.md) proves such counts in Lean, for aggregates of ML-DSA signatures and for trees of proofs. [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) give a conditional lower bound on the length of a single proof. The adversary of Theorem 4 follows [Seurin](https://eprint.iacr.org/2012/029). Withholding queries, as in Proposition 5, follows Kondi and shelat, and [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381).
