# Aggregating wallet proofs that encrypt their own witnesses

In Tachyon each wallet proves its own transaction, and an *aggregator* replaces many of these wallet proofs by one block proof, using recursion over elliptic curves. Hash-based proofs can be made recursive too. But in this *plain recursion* a circuit computes the hash that draws the challenges. That hash can then no longer be modeled as a random oracle, and one has to assume that witnesses can be extracted ([Chapter 7](../../07-recursion.md)). Can we aggregate with hashes, and prove that the witnesses can be had?

For one level of aggregation we can. Each wallet proof carries its own witness, encrypted under the wallet's own key. The protocol gives that key to nobody else, but a security reduction, which sees every oracle query, can read it. So the reduction decrypts the witnesses of a whole chain in one run. The price is an upload of about 2.5 MB for each transaction, against under 90 kB for plain recursion, and a block proof that cannot be merged again.

## The idea

**Keep the challenges outside the circuit.** Our wallet proof has only two challenges. The first is the answer of a random oracle $G$ on the statement and a digest of the wallet's commitment. That digest, as short as 24 bytes, stays on chain in the transaction's *stub*, so validators compute the challenge for themselves. They also compute the second, which picks the positions to open. The block proof says only that these challenges have accepting answers. Its circuit checks Merkle paths under an ordinary hash function $H$, and never calls $G$.

Now $G$ can stay an oracle, but the witnesses are still out of reach. The wallet built its Merkle tree with $H$, so the log of queries to $G$ does not show what it committed to. The usual remedy is to rewind the prover. An argument about a ledger needs the witness of every transaction, though, and an attacker who is rewound goes on to build a different chain.

**Decrypt the witnesses.** So each wallet encrypts its witness, and proves that the ciphertext holds a valid witness under one of the keys in a public *registry*. The registry lists only hashes of keys. To enter it, a wallet gives a proof that it cannot make without putting enough into the query log to recover its key. The aggregator, in turn, commits to all the ciphertexts with a Merkle tree built from $G$, which puts them into the log too. The reduction now has both keys and ciphertexts.

**Rewind only where decryption first fails.** Suppose that the first 99 transactions of a chain decrypt properly, and that the hundredth does not, under any registered key. Its wallet proof claims otherwise. The reduction replays the attacker from that proof's first challenge. It needs only the key that the wallet used, and the proof is built so that almost any two answers about the same committed data reveal it. That key has a Merkle path to the registry's root, and yet it is none of the registered keys. We have found a collision of $H$. However long the chain, only this one wallet proof is rewound.

## What it gives and costs

Theorem 1 (Section E) covers classical attackers, judges one chain at the end of the run, and assumes that the circuits express their relations correctly. It bounds the probability of breaking the ledger by two things. One is the probability of breaking it while handing over a valid witness for every transaction, in a game that contains no proof system. The other is an explicit error, which is the share of the *proof layer*. The reduction's time includes decoding the block proofs, which we estimate at $2^{93}$ steps for the longest chain allowed. So the game without proofs must stay hard for an attacker with that much extra time, and our bit counts allow for it too.

All our bit counts are for the proof layer alone: "100 bits" means that its error bound reaches 1/2 at $2^{100}$ work. The same bound is $2^{-20}$ at about $2^{81}$. We compute these figures with $G$ a random oracle and $H$ as strong as its designers claim, at far more calls than these figures suggest (Section A).

The second challenge can be drawn in three ways. *Mode 1* shares it across a batch, and needs a round trip between wallet and aggregator. *Mode N* is non-interactive, and has a stub of 48–62 bytes. *Mode Q* needs a round trip too, and gives each wallet its own challenge. When every block proof is in mode Q, Theorem 2 (Section H) extends the result to quantum attackers. It further assumes that $H$ is collapsing, a quantum strengthening of collision resistance, and that a table in quantum memory can be used at unit cost. Its reduction is slow, and the bound is weak. With the bounds of an ideal function taken for $H$, and $2^{35}$ wallet proofs, the error of the proof layer is just below 1/2 at $2^{60}$ quantum queries and $2^{-10}$ at $2^{53}$. The honest parties' own queries keep it from going below about $2^{-15}$, and no choice of hash widths lets the theorem reach $2^{64}$ queries.

| Per transaction | Plain recursion | Mode 1 | Mode Q |
| --- | --- | --- | --- |
| Classical bits of the proof layer | heuristic | 100–120 | 123–124 |
| Stub | none | 24–29 bytes | 48–49 bytes |
| Stub plus a share of a block proof for 1,024 | 51–178 bytes | 334–450 bytes | 637–645 bytes |
| Upload | 88 kB | 2.45–2.5 MB | 2.5–2.8 MB |
| Aggregator's time | 126 ms | 140–179 ms | 205–382 ms |

Plain recursion is measured (Section J). For the two modes we compute the bits and the sizes, and estimate the times, on one compiled payment (Section I). Mode Q's parameters give more classical bits, so the gap between the modes is only partly the price of the quantum theorem. Our prototype runs the wallet proof of mode 1 under a faster block proof, which takes 58–67 ms and which the theorems do not cover.

Block proofs cannot be merged, and each stays on chain for good. At 100 bits one takes 171 kB even for a single transaction. Because every upload holds an encrypted witness, it hides that witness only computationally, and whoever steals a prover's seed can open all its recorded uploads. Section F shows when wallet proofs can be simulated. Privacy of the whole ledger is open.

The theorems are proved on paper. Lean proves four pieces of the classical argument, each in its own model (Section J): the soundness of the wallet proof given Fact M, the step from a failed decryption to a collision, the bound on registration, and the probabilistic part of the rewinding argument for mode 1, in the form that rewinds once for the tree.

## A. Model, assumptions and games

### Two kinds of hash

The random oracle $G$ is evaluated only on bytes that a party holds, and never inside a proved statement. Its inputs carry a tag, and different tags give independent oracles. Every tag contains an identifier id of the network and of all parameters. An answer is uniform in the set named where its tag is introduced, and a long answer counts as one query. The tags of Sections C and D are the *proof tags*.

We often ask a prover to *grind*, that is, to try nonces until an answer of $G$ begins with $b$ zero bits. This costs an honest prover about $2^b$ queries once, and costs a classical attacker as much for every challenge that it tries.

The other hash is a fixed function, and circuits contain it. We write $`H_{\sigma}(\mathrm{dom},\cdot)`$ for TurboSHAKE256, the sponge on twelve-round Keccak of [Bertoni et al.](https://eprint.iacr.org/2023/342), with domain byte dom, cut to its first $\sigma$ bits of output.

Two public strings are drawn before the run: $`\mathrm{crs}=G(\mathrm{crs})\in\{0,1\}^{512}`$ and a bit matrix $\mathsf{S}=G(\mathrm{mat})$. Both serve privacy.

### What we assume of the fixed hash

A fixed function has collisions, so some algorithm prints one. Following [Rogaway](https://eprint.iacr.org/2006/281), we therefore make our assumptions only for the explicit algorithms that the proofs build. One call of the permutation takes at least one unit of time, and an algorithm's time includes checking its own output.

Let $`a_{\sigma}(t)`$ bound the probability that an algorithm of strict (worst-case) time $t$ finds a collision of $`H_{\sigma}`$. Some of our reductions are bounded only in expected time. For them, we say that a problem has *work factor* $W$ if an algorithm of expected time $t$ solves it with probability at most $t/W$. Let $`W_{\sigma,K}`$ be the work factor of finding $K+1$ inputs with the same value of $`H_{\sigma}`$.

The numbers come from TurboSHAKE's security claim, Claim 1 of its paper. An attack on TurboSHAKE256 with $t$ permutation calls is claimed to succeed with at most its probability against a random oracle, plus $1-e^{-t^2/2^{513}}$. The claim covers single-stage games that make no use of the function's compact description. We assume it, and apply it only to such games: finding collisions and multi-collisions and, in Section F, distinguishing keyed outputs.

**Lemma 1 (work factors).** (a) Take a problem with no input, such as finding a collision of a fixed function. If solutions can be checked, and no algorithm of strict time $W'$ succeeds with probability at least $1/2$, then the problem has work factor $W'/2$.

(b) TurboSHAKE's claim gives

```math
a_{\sigma}(t)\le t^2(2^{-\sigma-1}+2^{-513}),\qquad W_{\sigma,1}=\frac{1}{2}(2^{-\sigma}+2^{-512})^{-1/2}.
```

With $k=K+1$ it also gives $`W_{\sigma,K}=\frac{k}{2e}2^{(\sigma K-2)/k}`$, provided that this is below $2^{254}$.

*Proof.* (a) Take an algorithm with expected time $t$, checking included, and success probability $a>0$. Repeat it until it succeeds. The expected total time is $t/a$, so by Markov's inequality it finishes within $2t/a$ with probability at least $1/2$. Hence $2t/a>W'$.

(b) For a random oracle, $t$ queries contain $k$ equal answers with probability at most $\binom{t}{k}2^{-\sigma(k-1)}$. This is below $t^2/2^{\sigma+1}$ for $k=2$, and below $(et/k)^k2^{-\sigma K}$ in general. Add the term from the claim and solve for a total probability of $1/2$, allowing $1/4$ for each term in the general case. Then apply (a). ∎

We call the first inequality in (b) the *quadratic bound*. Some parameter sets use only the weaker *work-factor bound*, $`a_{\sigma}(t)\le t/W_{\sigma,1}`$.

Multi-collisions are the reason that a stub can be short. For a 24-byte digest, a collision has a work factor of about $2^{95}$, while 129 inputs with one value have a work factor of about $2^{195}$. Section E lets an attacker open a digest in $K$ ways, at the cost of a factor $K$ in some of its errors.

The claim is then [used](../../code/recursion/registered-escrow-leaves/margins.out) far above the bits that we state. For the first set of Section I, an attacker of time $2^{100}$ gives a finder of 129 preimages with expected time about $2^{190}$, and Lemma 1 applies the claim at $2^{196}$ calls. The 120-bit sets apply it at $2^{236}$ in mode 1 and $2^{243.5}$ in mode N, and the set with the work-factor bound applies it to collisions of $`H_{512}`$ at $2^{255.5}$. If the work factors for multi-collisions were $2^8$ times smaller, the sets of mode 1 with $K=128$ would lose 2 bits, and at $2^{16}$ times smaller about 6.

### The ledger

A chain is a sequence of blocks, and a block holds parts and block proofs. A *part* is the piece of a transaction that one wallet proof vouches for. It is a triple $(\mathrm{cl},x,\mathrm{stub})$ of a *class*, a statement and a stub. Each class names an application relation $`\mathcal{R}_{\mathrm{cl}}`$, such as that of a payment with two inputs and two outputs. This relation does not call $G$, so it cannot verify a block proof or any other proof under $G$. Two further classes, activation and renewal, put keys into the registry. These *key classes* have the trivial application relation.

The algorithm Verify checks the ledger's public rules, the key rules of Section C and the block proofs of Section D. The public rules include caps, which bound the reduction's work:

- A chain has $N\le 2^{43}$ parts and at most $2^{30}$ block proofs.
- A block proof has at most $2^{13}$ segments, one for each wallet proof in its batch.
- The registry of an era (a key's lifetime) gains at most $2^8$ entries per block, and $2^{27}$ in all.

Verify accepts a fixed list of parameter sets for the two proofs, all within the size limits of Section D, and rejects a block proof that announces any other sizes.

### Two games

In the *ledger game*, an efficient challenger $\mathcal{C}$ holds the signing seeds and answers classical requests. It never queries a proof tag, so it cannot check a block proof or a registration, and cannot make an answer wait for an accepted chain. The chain is judged once, at the end. The adversary $\mathcal{A}$ holds every other secret, and runs all wallets and aggregators. It outputs a chain, and wins if Verify accepts and $\mathrm{Win}$ holds. Here $\mathrm{Win}$ is any predicate of the classes and statements on the chain and of $\mathcal{C}$'s view. It might say that value was created, spent twice, stolen or burned. We write $\mathrm{Adv}$ for the probability of winning.

In the *game with given witnesses*, the adversary talks to the same $\mathcal{C}$, in a single run, and both have $G$ on all tags but the proof tags. At the end it outputs the classes and statements of a chain, divided into blocks, with a string $w$ for each part. It wins if the public rules on these data hold, every $(x,w)$ is in $`\mathcal{R}_{\mathrm{cl}}`$, and $\mathrm{Win}$ holds. Let $`\mathrm{Adv}_w(t)`$ bound the probability of winning in time $t$.

Our theorems bound $\mathrm{Adv}$ in terms of $`\mathrm{Adv}_w`$. How hard the second game is depends on the ledger, so we put no number on it. For [one of our ledgers](../systems/registry-specification.md), which is hash-based and has stateful wallets, Section 13 of its specification reduces a form of this game to assumptions on its hashes, signatures and signing devices. We call it the *example ledger*. Its game lacks the two key classes, and extending the reduction to them is open.

### Codes

Both proofs commit to Reed–Solomon words and open a few positions. Such a test shows at best that a word agrees with a codeword in some number $A$ of its positions, and a smaller $A$ needs fewer openings.

Fix $n$ distinct points of a field, a dimension $D$ with $2\le D\le n-1$, an integer $\mu\ge 3$, and an *agreement* $A$ with $D\le A\le n$ and

```math
A\ge\Big(1+\frac{1}{2\mu}\Big)\sqrt{n(D-1)}.
```

When $A$ is close to this limit we say that we work at the *Johnson radius*. A word is *a codeword on* a set $S$ of points if some polynomial of degree below $D$ agrees with it on $S$. An *interleaved* word is a stack of words, its *rows*, and it is a codeword on $S$ if every row is. Its values at one point form a *column*.

The next fact lets us test many words at once. For almost every $z$, wherever their combination looks like a codeword, each of them does.

**Fact M (mutual correlated agreement).** Let $u_0,\ldots,u_a$ be words, or interleaved words with the same number of rows, with $a\ge 1$. Call $z$ *bad* if $\sum_iz^iu_i$ is a codeword on some set $S$ with $|S|\ge A$ on which some $u_i$ is not. The number of bad values is less than

```math
E_a=\frac{8}{3}\cdot\frac{an^2(\mu+\frac{1}{2})^3}{D-1}.
```

The bound is that of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) (Lemma 5.3, and Theorem 5.12 for $a=1$). Parts 2 and 3 of the theorem in [our short proof of correlated agreement](../short-proofs/johnson-correlated-agreement.md) give it in this form.

**Lemma 2 (lists and strata).** (a) At most

```math
L=\Big\lfloor\frac{n(A-D+1)}{A^2-n(D-1)}\Big\rfloor
```

tuples of polynomials of degree below $D$ agree with an interleaved word on a common set of at least $A$ points. If $2A\ge n+D$, there is at most one.

(b) Split the points into $t$ equal sets, the *strata*, and draw one uniform point in each. All $t$ fall in a given set of fewer than $A$ points with probability at most $((A-1)/n)^t$.

*Proof.* (a) Take $j$ tuples, and for each a set of exactly $A$ points of agreement. Two of these sets share at most $D-1$ points. If $d_x$ is the number of sets through the point $x$, then $\sum d_x=jA$ and $\sum d_x^2\le jA+j(j-1)(D-1)$. Cauchy–Schwarz gives $(jA)^2/n\le\sum d_x^2$, and solving for $j$ gives the bound. Two sets also share at least $2A-n$ points, which gives the last claim.

(b) The probability is a product of $t$ densities whose mean is at most $(A-1)/n$. Apply the inequality of arithmetic and geometric means. ∎

The tuples in (a) are the word's *list*. When $2A\ge n+D$ we say that we work at the *unique radius*. The bound $L$ and part (b) are [proved in Lean](../../lean/recursion/registered-escrow-leaves/) (`IOP.list_boundV`, `strata`).

## B. A proof with two challenges

We first describe the wallet proof as an interactive oracle proof (IOP). It has the shape of [Ligero](https://eprint.iacr.org/2022/1608), by Ames, Hazay, Ishai and Venkitasubramaniam. The prover commits to an interleaved word, receives a challenge, answers in the clear, and opens a few columns.

The computation is laid out in *lanes*, which are copies of one circuit. Suppose that each of three lanes holds bits $a,b,c$ and should satisfy $ab+c=0$. Label the lanes by field elements $h_0,h_1,h_2$, and let $a(Y),b(Y),c(Y)$ be polynomials that take each lane's bits at its label. All three equations hold exactly when

```math
a(Y)b(Y)+c(Y)=(Y-h_0)(Y-h_1)(Y-h_2)\,Q(Y)
```

for some polynomial $Q$. So the prover commits to the bits and to $Q$, receives a random point $r$, and sends $a(r),b(r),c(r)$. That is one field element for each wire, however many lanes there are. The verifier works out what $Q(r)$ must be. All four values are linear in the committed data, so opening a few columns tests them.

One would usually combine a circuit's equations with random coefficients before taking a quotient, and that costs another challenge. We pack them sixteen at a time with a basis of $GF(2^{16})$, which needs no randomness: a combination of basis elements with coefficients 0 and 1 vanishes only if all its coefficients do. Each packed equation gets its own quotient, so everything is committed before the first challenge.

### Fields and the relation

We use the fields

```math
\mathbb{K}=GF(2^{16})\subset GF(2^{32})\subset\mathbb{F}=GF(2^{128})\subset\mathbb{E}=GF(2^{256}).
```

Let $`(\beta_u)_{u<16}`$ and $`(\epsilon_a)_{a<128}`$ be bases of $\mathbb{K}$ and $\mathbb{F}$ over $GF(2)$, with coordinates $`\mathrm{bit}_u`$ and $`\mathrm{bit}_a`$. The point $r$ will come from a set $\mathbb{F}^{\circ}\subset\mathbb{F}$, the complement of a $GF(2)$-hyperplane that contains $GF(2^{64})$. This set has $2^{127}$ elements. All of them have degree 8 over $\mathbb{K}$, because every proper subfield of $\mathbb{F}$ lies in $GF(2^{64})$.

There are $m$ lanes, with distinct labels $h_l\in\mathbb{K}$. An *assignment* gives lane $l$ its $16k_0$ wires, the bits $w[l,p,u]$ for $`p<k_0`$ and $`u<16`$. They are packed into *symbols* $U_l[p]=\sum_u\beta_uw[l,p,u]$.

The instance has two pieces. The statement $`x=(x_{\rho})_{1\le\rho\le N_g}`$ is a vector over $\mathbb{K}$, of a length fixed by the class. The *disclosed array* $v[l,p]\in\mathbb{K}$ travels with the proof, and will hold the ciphertext. The class fixes its *format*, a set of pairs $(l,p)$ where $v$ must be zero. It gives each lane public *constants* $\mathrm{con}[l,j]\in\mathbb{K}$, which tell the lane its role in the computation. The class also fixes two kinds of constraint.

- *Gates* act within a lane. They require $\Phi_p=\mathrm{sw}\cdot v[l,p]$ for all $l$ and all $`p<k_0`$. Here $`\Phi_p=\sum_{u<16}a_{pu}b_{pu}+c_p`$, where $`a_{pu},b_{pu},c_p`$ and the *switch* sw are $\mathbb{K}$-affine forms in a lane's wires and constants, the same in all lanes. Sixteen packed bit equations are the case $\Phi_p=\sum_u\beta_u(a_ub_u+c_u)$, with $GF(2)$-affine forms, when the constants that they read are bits. A lane whose switch is 0 ignores $v$, and the case $\mathrm{sw}=1$ puts $v$ alone on the right.
- *Glue* ties the lanes to each other and to the statement, through their first $P\le k_0$ symbols. For a matrix $\Gamma$, glue constraint $\rho$ requires $`\sum_{l,\,p<P}\Gamma[\rho;l,p]\,U_l[p]=x_{\rho}`$.

The wallet's key has a special place in the table of symbols $U_l[p]$. For some indices $`p<P`$, the *key columns*, the glue forces $U_l[p]=0$ outside a fixed set of 8 lanes. The bits that these 8 lanes hold there form a string $z$.

### What the prover commits to

Let $Z=\prod_l(Y-h_l)$. Let $B_l$, for $`l<m`$, be the Lagrange polynomials of the labels, and put $`B_{m+i}=ZY^i`$ for $`i<15`$. Together they are a basis for the polynomials of degree below $m+15$.

Let $t'$ be the number of points that may ever be opened, and put $k=k_0+t'$, $D=k+P$ and $R=2m+143$. The prover forms $R$ *main rows*. Each is a polynomial in $\mathbb{K}[X]$ of degree below $k$, and $[p]$ denotes its coefficient of $X^p$. The low $k_0$ coefficients hold data. The top $t'$, the row's *tail*, are uniform and will hide the openings. The main rows are the $m$ lanes $U_l$, then 128 uniform masks $`M_{i,u}`$ for $`i<8`$ and $`u<16`$, and last the quotient rows $`Q_0,\ldots,Q_{m+14}`$, which we now define.

For $`p<k`$ and $`u<16`$, the *wire polynomial* is

```math
W_{pu}(Y)=\sum_l\mathrm{bit}_u(U_l[p])B_l+\sum_{i<8,\,u'<16}\beta_{u'}\mathrm{bit}_u(M_{i,u'}[p])B_{m+i}.
```

The first sum interpolates one wire across the lanes. The second vanishes at every label, and its 128 random bits will hide the value $`W_{pu}(r)`$. The constants are interpolated too, by the public polynomials $`C_j=\sum_l\mathrm{con}[l,j]B_l`$. For $`p<k_0`$, the quotient rows hold the coordinates of the quotient for gate $p$:

```math
\sum_iQ_i[p]B_i=\frac{\Phi_p(W,C)-\mathrm{sw}(W,C)\sum_lv[l,p]B_l}{Z}.
```

This is well defined when the gates hold, because the numerator then vanishes at every $h_l$ and has degree at most $2m+14$.

There are two more kinds of row, both of degree below $D$. The mask $M\in\mathbb{E}[X]$ is uniform, except that its coefficient $P-1$ is zero. It counts as 16 rows over $\mathbb{K}$. The rows $V_a\in\mathbb{K}[X]$ carry $v$ in their coefficients $0,\ldots,D-2$, and their top coefficients are uniform. They commit the prover to $v$ before the challenge.

All rows are evaluated on a domain of $n$ nonzero points of $\mathbb{K}$, split into $t$ equal strata.

### The protocol

The glue is checked through one coefficient of a product. If we multiply a row $U$ by $`\sum_{p<P}c_pX^{P-1-p}`$, then coefficient $P-1$ of the result is $\sum_pc_pU[p]$. The polynomial $g$ below uses this to hold a random combination of the glue constraints. It also holds a random combination of all the main rows, shifted by $X^P$ to keep out of the way, which tests that they are close to codewords.

Number the main rows $U^1,\ldots,U^R$.

1. The prover sends the oracle $\pi$, which gives the column of all rows at each point of the domain.
2. The verifier sends $`\rho_1=(r,\theta,\gamma)\in\mathbb{F}^{\circ}\times\mathbb{E}\times\mathbb{E}^{*}`$. Put $\Lambda_i=B_i(r)$. If $U^i$ is the lane $U_l$, put $`\mu_i=\sum_{p<P}X^{P-1-p}\sum_{\rho}\theta^{\rho}\Gamma[\rho;l,p]`$, and for the other rows put $\mu_i=0$.
3. The prover sends a message $\mathrm{msg}$ in the clear. It consists of the wire values $`\hat{w}_{pu}=W_{pu}(r)`$ for $`p<k`$, the quotient tails $`\hat{q}_p=\sum_i\Lambda_iQ_i[p]`$ for $`k_0\le p<k`$, the polynomial $`g=\sum_{i=1}^R(\mu_i+\gamma^iX^P)U^i+\gamma^{R+1}M`$ of degree below $D$, and all the rows $V_a$.
4. The verifier draws a set $J$ of positions, one in each stratum, and reads those columns.

The wire values are what makes uploads large. There are $16k$ of them, of 16 bytes each, so at the $k\approx 7{,}300$ of Section I they come to about 1.9 MB.

The verifier reads $v$ from the $V_a$, puts $`\hat{c}_j=C_j(r)=\sum_l\mathrm{con}[l,j]\Lambda_l`$, and computes the quotient values that the gates would imply: $`\hat{q}_p=(\Phi_p(\hat{w},\hat{c})-\mathrm{sw}(\hat{w},\hat{c})\sum_lv[l,p]\Lambda_l)/Z(r)`$ for $`p<k_0`$. It gives the row $U_l$ the weight $\lambda=\Lambda_l$, and the row $`M_{i,u}`$ the weight $`\lambda=\beta_u\Lambda_{m+i}`$. Then it checks (C0) once, and (C1) to (C4) at each $\xi\in J$, with the rows' values taken from the column.

- (C0) Coefficient $P-1$ of $g$ equals $`y=\sum_{\rho}\theta^{\rho}x_{\rho}`$, and $v$ has the format.
- (C1) For all $`a<128`$, $`\sum_{p<k}\xi^p\sum_u\beta_u\mathrm{bit}_a(\hat{w}_{pu})=\sum\mathrm{bit}_a(\lambda)\,\mathrm{row}(\xi)`$, where the last sum is over the rows $U_l$ and $`M_{i,u}`$.
- (C2) $`\sum_{p<k}\xi^p\hat{q}_p=\sum_i\Lambda_iQ_i(\xi)`$.
- (C3) $g(\xi)=\sum_i(\mu_i(\xi)+\gamma^i\xi^P)U^i(\xi)+\gamma^{R+1}M(\xi)$.
- (C4) For every row $V_a$ of the message, $V_a(\xi)$ equals the column's entry.

An honest prover passes. Only (C1) is surprising, since it tests single bits against rows that hold sixteen to a symbol. It is the transposition of [Diamond and Posen](https://eprint.iacr.org/2024/504). We have $`\hat{w}_{pu}=\sum\mathrm{bit}_u(\mathrm{row}[p])\lambda`$. The map $`\mathrm{bit}_a`$ is $GF(2)$-linear, so applying it replaces $\lambda$ by $`\mathrm{bit}_a(\lambda)`$. Multiplying by $\beta_u\xi^p$ and summing then packs the bits back into $\mathrm{row}(\xi)$. For (C0), coefficient $P-1$ of $\mu_iU_l$ is $`\sum_{p,\rho}\theta^{\rho}\Gamma[\rho;l,p]U_l[p]`$, and that of $X^PU^i$ and of $M$ is zero. The other checks hold by definition.

### Soundness

A malicious oracle need not consist of codewords, but it is close to only a few, and they are fixed before the challenge. We show that a convincing message almost always describes one of them, and that this one satisfies the constraints.

Let the agreement $A\ge k+2P$ meet the conditions of Section A. For any oracle $\pi$, let $\mathrm{List}(\pi)$ be the set of tuples $\mathcal{T}=(f_1,\ldots,f_R,M,(V_a))$ of polynomials of degree below $D$, with $f_i$ and $V_a$ over $\mathbb{K}$, that equal $(\xi^PU^i(\xi),M(\xi),V_a(\xi))$, as read from $\pi$, on a common set of at least $A$ points $\xi$. By Lemma 2 it has at most $L$ members.

The *symbols* of $\mathcal{T}$ are the coefficients $P,\ldots,D-1$ of the $f_i$. They define an assignment, wire polynomials $`W_{pu}^{\mathcal{T}}`$ and quotients $Q_p^{\mathcal{T}}=\sum_iQ_i[p]B_i$. Its rows $V_a$ define an array $`v_{\mathcal{T}}`$. Let $S(\mathrm{msg})$ be the set of domain points where (C1) to (C4) hold.

**Theorem B1 (round-by-round soundness).** For every $(\mathrm{cl},x,\pi)$ there is a set $`\mathrm{Bad}_1`$ of first challenges, of density at most

```math
e_1=\frac{L(2m+14)}{2^{127}}+\frac{E_{R+1}+L\max(N_g,R+1)}{2^{256}-1},
```

with the following property. Let $`\rho_1\notin\mathrm{Bad}_1`$, and let msg satisfy (C0) and $|S(\mathrm{msg})|\ge A$. Then some $\mathcal{T}\in\mathrm{List}(\pi)$ agrees with $\pi$ on all of $S(\mathrm{msg})$, has $`v=v_{\mathcal{T}}`$ and $\hat{w}=W^{\mathcal{T}}(r)$, and satisfies the gates and the glue for $(x,v)$.

If $`|S(\mathrm{msg})|<A`$, then $J\subseteq S(\mathrm{msg})$ with probability at most $e_2=((A-1)/n)^t$.

*Proof.* Write $S=S(\mathrm{msg})$.

*Finding the tuple.* For fixed $\theta$, the right side of (C3) combines the words $u_0=\sum\mu_iU^i$, $\xi^PU^i$ and $M$ with the powers of $\gamma$ up to $R+1$. Put the bad $\gamma$ of Fact M into $`\mathrm{Bad}_1`$. For any other $\gamma$, these words agree on $S$ with polynomials $f_0$, $f_i$ and $M$ of degree below $D$. The $f_i$ with $i\ge 1$ lie in $\mathbb{K}[X]$, by interpolation. Together with $M$ and the message's rows $V_a$ they form a tuple $\mathcal{T}$. By (C4) it is in the list, and $`v=v_{\mathcal{T}}`$. Since $|S|\ge D$, we also have $g=f_0+\sum\gamma^if_i+\gamma^{R+1}M$.

*The glue.* The polynomial $X^Pf_0-\sum\mu_if_i$ has degree below $k+2P$ and vanishes on $S$, so it is zero. Its coefficient $2P-1$ gives $`f_0[P-1]=\sum_{\rho}\theta^{\rho}\sum_{l,p}\Gamma[\rho;l,p]U_l^{\mathcal{T}}[p]`$. Let $`\mathrm{err}_{\rho}`$ be the error of $\mathcal{T}$ in glue constraint $\rho$. Then (C0) says that $(\theta,\gamma)$ is a zero of

```math
\Psi_{\mathcal{T}}=\sum_{\rho}\theta^{\rho}\mathrm{err}_{\rho}+\sum_{i\ge 1}\gamma^if_i[P-1]+\gamma^{R+1}M[P-1].
```

If the glue fails, this is a nonzero polynomial of degree at most $\max(N_g,R+1)$, fixed by $(x,\mathcal{T})$. Put its zeros into $`\mathrm{Bad}_1`$, and count them by the Schwartz–Zippel lemma.

*The wire values.* Multiply (C1), for each $a$, and (C2) by $\xi^P$. The two sides are then polynomials of degree below $D$ that agree on $S$, so their coefficients $P+p$ agree. Taking $\beta$-coordinates in (C1) gives $`\mathrm{bit}_a(\hat{w}_{pu})=\sum\mathrm{bit}_a(\lambda)\mathrm{bit}_u(\mathrm{row}^{\mathcal{T}}[p])`$, which says that $\hat{w}=W^{\mathcal{T}}(r)$. From (C2) we get $`\hat{q}_p=Q_p^{\mathcal{T}}(r)`$.

*The gates.* By the verifier's definition of $`\hat{q}_p`$, the point $r$ is now a root of $`\Phi_p(W^{\mathcal{T}},C)-\mathrm{sw}(W^{\mathcal{T}},C)\sum_lv_{\mathcal{T}}[l,p]B_l-ZQ_p^{\mathcal{T}}`$ for every $`p<k_0`$. This polynomial is fixed by $\mathcal{T}$, has degree at most $2m+14$, and is nonzero at $h_l$ if gate $p$ fails in lane $l$. For each $\mathcal{T}$, put the roots for its first failing gate into $`\mathrm{Bad}_1`$.

The list does not depend on the challenge, so a union bound gives $e_1$. The last claim is Lemma 2(b). ∎

Completeness and this theorem are proved in Lean, with the count of Fact M as a hypothesis (`honest` with `IOP.complete`, and `soundness_page`). There a gate is any quadratic polynomial in a lane's wires and in public values that the class and the rows $V_a$ determine, and the gates above are of this kind (`switched_gates`, `switched_deg`). The two errors add up: whatever message the prover sends, the verifier accepts it without a satisfying tuple in the list with probability at most $e_1+e_2$ (`IOP.accept_bound`). If the rows are combined with a tensor of ten independent challenges in place of the powers of $\gamma$, Lean needs no hypothesis on correlated agreement, and gives $`e_1<2^{-108}`$ for the first set of Section I (`first_set_tensor`).

### One answer hides the assignment, and two give the key

**Theorem B2 (perfect special zero knowledge).** Fix $(x,v)$, a challenge $\rho_1$ and a set of at most $t'$ domain points. The joint distribution of msg and the columns at these points is the same for all satisfying assignments, and can be sampled efficiently from $(x,v,\rho_1)$. Any single column is uniform.

*Proof.* Take exactly $t'$ points, since fewer give a marginal. We match the prover's randomness, piece by piece, with what the verifier sees.

For $`p<k_0`$ and each $u$, the 128 bits $`\mathrm{bit}_u(M_{i,u'}[p])`$ map bijectively to $`\hat{w}_{pu}`$. This is because $r$ has degree 8, so the elements $`Z(r)r^i\beta_{u'}`$ are a basis of $\mathbb{F}$ over $GF(2)$. All $Q_i[p]$ with $`p<k_0`$ are then fixed. Next, the tail of each main row maps bijectively to its values at the $t'$ points, since the matrix $(\xi^{k_0+i})$ is invertible for distinct nonzero $\xi$. Last, as $\gamma\ne 0$, the mask $M$ maps bijectively to the polynomials $g$ that satisfy (C0).

So these values, and the top coefficients of the $V_a$, are uniform and independent. The checks determine the rest. The tails of $\hat{w}$ and $\hat{q}$ follow from (C1) and (C2) by the same matrix, $M(\xi)$ follows from (C3), and $V_a(\xi)$ from (C4). In a single column, each entry contains an independent uniform coefficient times a power of $\xi\ne 0$. ∎

The sampler draws the uniform values and solves the checks for the rest, which are linear systems of size $t'$. Lean proves that two satisfying assignments give the same distribution at exactly $t'$ points (`equal_views_inst`). It does so in the same two halves: the values are uniform for every satisfying assignment (`IOP.Honest.free`), and the checks determine the rest (`IOP.determined`). It leaves out the rows $V_a$, which do not depend on the assignment.

The masks are just large enough for one value of each wire polynomial. In a key column only 8 lanes are unknown, so a second value gives the whole polynomial away.

**Lemma 3 (two responses give the key).** Let $\mathcal{T}$ satisfy the glue, and let $r,r'\in\mathbb{F}^{\circ}$ be not conjugate over $\mathbb{K}$. Then the string $z$ of $\mathcal{T}$ can be computed efficiently from $W^{\mathcal{T}}(r)$ and $W^{\mathcal{T}}(r')$.

*Proof.* For a wire of a key column, $`W_{pu}^{\mathcal{T}}`$ has degree below $m+8$ and vanishes at $m-8$ known labels. So it equals $Z_1I$, where $Z_1$ is known and $I\in\mathbb{K}[Y]$ has degree below 16. Since $Z_1(r)\ne 0$ we know $I(r)$, and hence $I$ modulo the minimal polynomial of $r$. The same holds for $r'$. The two minimal polynomials are coprime and have degree 8, so $I$ follows by the Chinese remainder theorem. The bits of $z$ are the values of $Z_1I$ at the other 8 labels. ∎

Lean proves that the two values determine $z$ (`two_point_unique_inst`), and the prototype of Section J computes it.

This is what the reduction will use, and what an honest wallet must never allow. A wallet answers only one first challenge for each oracle, and opens at most $t'$ points of it.

## C. Registered keys and encrypted witnesses

We want every ciphertext to be under a key that the query log reveals. A wallet proof cannot say that a key came from $G$, since circuits do not call $G$. So we show it once, outside the circuit, in a *registration* of 3.2 to 3.8 kB. From then on, circuits refer to the key only through its hash under $H$.

Write $`\mathsf{W}=H_{512}`$. The names era, ep, reg, node, empty, td, key, pad, seed and coin stand for distinct domain bytes.

### Keys and the registry

An *epoch* is 4,096 blocks. An *era* is 127 epochs, numbered $e=0,\ldots,126$, and lasts about fifteen months. For era $j$ a wallet has a 256-bit *era key* ek. It expands into 128 keys $s_e$ of 256 bits, four at a time, and each of these has a hash $a_e$:

```math
s_{4i}\Vert\cdots\Vert s_{4i+3}=H_{1024}(\mathrm{era},j,i,\mathrm{ek}),\qquad a_e=\mathsf{W}(\mathrm{ep},e,s_e).
```

The key $s_e$ encrypts the witnesses of epoch $e$. The spare key $`s_{127}`$ encrypts the next era's key, so a wallet that renews in time never has to register again.

The wallet's *entry* is $\mathrm{Tree}(\mathrm{ek})$, the root of the binary $\mathsf{W}(\mathrm{node},\cdot)$ tree over $`a_0,\ldots,a_{127}`$, with the era read from the statement. Computing it takes 287 hash calls. The *registry* of an era is an append-only binary $\mathsf{W}(\mathrm{node},\cdot)$ tree of entries. It has depth 33, its unused leaves hold $\mathsf{W}(\mathrm{empty})$, and validators maintain it outside any circuit.

### Registration

Registration is a cut-and-choose proof. The wallet draws 4,096 secrets from $G$, and commits to their hashes under $H$. A challenge picks a few of them, say nine, to stay secret. The wallet opens all the others, and validators check that they did come from $G$. A cheater who wants none of the nine in the log must have cheated on exactly those nine, and so must have guessed the challenge. [Katz, Kolesnikov and Wang](https://eprint.iacr.org/2018/475) likewise open all but a few of many seeded instances, and derive the seeds from a binary tree to keep the openings short, as we do.

In detail, let $u'$ be the number of unopened secrets and $g$ the number of grinding bits.

1. Draw a salt and a root seed, of 256 bits each. Expand the root into $2^{12}$ seeds $`\mathrm{sd}_i`$ by a binary tree, in which node $\alpha$ with seed sd has the children $G(\mathrm{ggm},\mathrm{salt},\alpha,\mathrm{sd})$.
2. Derive a secret and a commitment, $`(s'_i,c_i)=G(\mathrm{L},\mathrm{salt},i,\mathrm{sd}_i)`$, of 256 bits each. From the secret derive a 512-bit hash and a pad, $`a'_i\Vert\mathrm{pad}'_i=H_{768}(\mathrm{reg},\mathrm{salt},i,s'_i)`$.
3. Commit to the whole table by the 256-bit digest $`d=G(\mathrm{D},\mathrm{salt},(c_i,a'_i)_i)`$.
4. Take the least nonce $\nu$ for which $G(\mathrm{C},d,\nu)$ consists of $g$ zero bits and $u'$ distinct indices. These form the set $I$. Verify accepts any such $\nu$.
5. Publish the *evidence*: the salt, $d$, $\nu$, the tree's seeds that open all $i\notin I$, and $`(c_i,a'_i)`$ for $i\in I$. Verify recomputes $d$ from it.

An index $i$ is *good* for a query log if the log has an entry $G(\mathrm{L},\mathrm{salt},i,\mathrm{sd})=(s',c_i)$ with $`\mathsf{W}(\mathrm{reg},\mathrm{salt},i,s')=a'_i`$. One try at step 4 hits a given set with probability at most

```math
e_{\mathrm{reg}}=u'!\,2^{-12u'-g},
```

which is $2^{-105.5}$ for nine secrets and 16 grinding bits. Lemma 5 turns this into a bound on all registrations.

### What a wallet proves

A wallet proof asserts a predicate $\mathrm{Ok}(x,v,z)$ of its statement $x$, its disclosed array $v$ and the string $z$ in its key columns. Roughly, Ok says that $z$ is a proper key and that it decrypts $v$ to something valid. Every part has an *anchor*, an earlier block whose state it refers to.

An *activation* turns a registration into an entry $a$. It encrypts the era key under each of the unopened secrets, so that one good index is enough to read it. Its statement holds $a$, the salt, $I$, $`(a'_i)_{i\in I}`$, a bit app, the anchor, the transaction's signature hash and a digest of the evidence. Here $`z=(s'_i)_{i\in I}`$ and $`v=(v_i)_{i\in I}`$. Ok says that each $`s'_i`$ gives $`a'_i`$, that all the values $`v_i+\mathrm{pad}'_i`$ equal one key ek, and that $\mathrm{Tree}(\mathrm{ek})=a$ for the anchor's era.

An *ordinary part*, such as a payment, encrypts its witness under an epoch's key. Its statement includes a registry root and the epoch $e$ of its anchor. Here $v=(u_0,\mathrm{tag},\mathrm{ct})$ consists of a nonce, a tag by which the right key can be recognized, and a ciphertext. The strings $z$, $u_0$, tag and $\mathsf{k}$ have 256 bits. Ok says four things:

1. $`\mathrm{tag}\Vert\mathsf{k}=H_{512}(\mathrm{key},z,u_0)`$, which defines the one-time key $\mathsf{k}$.
2. Adding the pad $`(H_{1088}(\mathrm{pad},\mathsf{k},u_0,i))_i`$ to ct gives a pair $(w,\mathrm{path})$.
3. $`(x,w)\in\mathcal{R}_{\mathrm{cl}}`$.
4. The path leads from $\mathsf{W}(\mathrm{ep},e,z)$ to the registry root. It has 40 levels, and its lowest 7 directions spell $e$.

A *renewal* is like an ordinary part with $e=127$. Its witness is a new era key $\mathrm{ek}^{+}$, and its statement holds a new entry $a^{+}$. The third condition becomes $\mathrm{Tree}(\mathrm{ek}^{+})=a^{+}$, for the next era.

Ok does not tie the key to any note (coin). So whoever makes the proof may use its own key.

The *key rules* say how the registry grows. An activation comes with the evidence of its registration. Verify checks the evidence, and checks that it has the digest, salt, $I$ and $`(a'_i)_{i\in I}`$ of the statement. If the activation's bit app is 1, Verify appends $a$ to the registry of the anchor's era. For a renewal it appends $a^{+}$ to the registry of the next era. It allows repeated entries, and rejects a block that exceeds the caps. Verify itself supplies the root in $x$, taking that of the anchor era's registry after the anchor's block, so the root costs no bytes and leaves no choice.

The one exception is a *flagged* part, which follows an activation in the same transaction and shares its anchor. It uses the root of the tree whose only entry is that activation's $a$. Activations with app equal to 0 are not capped, so a wallet can spend this way even when the registry is full. In every case, all entries under the root in $x$ come from earlier parts.

### Correct circuits

For privacy we give the circuit a second way to be satisfied, by a preimage of crs. This is a *simulation trapdoor*, in the manner of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010) ([Chapter 8](../../08-zero-knowledge.md)). Nobody generates such a secret, since crs is a public constant, and whoever found one could forge proofs. Here, almost certainly, none exists. The preimage must have 256 bits and crs has 512, so the event $\mathrm{Im}$ that crs has such a preimage under $\mathsf{W}(\mathrm{td},\cdot)$ has probability at most $2^{-256}$. The simulator of Section F replaces crs by the hash of a secret that it knows, which goes unnoticed if such a hash is pseudorandom.

**Hypothesis FC (correct circuits).** Let crs be part of $x$, supplied by Verify itself, and let $z_1$ denote the first 256 bits of $z$. For each class, the gates, glue and format have two properties.

(i) An assignment that satisfies them for $(x,v)$ has $\mathrm{Ok}(x,v,z)$ or $\mathsf{W}(\mathrm{td},z_1)=\mathrm{crs}$.

(ii) A satisfying assignment can be computed efficiently from any $z$ with $\mathrm{Ok}(x,v,z)$. For every $x$ and every $v$ that has the format, one can also be computed efficiently from any $z_1$ with $\mathsf{W}(\mathrm{td},z_1)=\mathrm{crs}$.

We assume FC. Section J describes a compiler for a variant of this predicate, and the tests of both properties on its output.

### Refutations

When decryption fails, the reduction holds a certificate that the wallet's claim ought to be false. We call it a *refutation* of $(x,v)$.

- For an activation, it is one of the unopened secrets that decrypts to the wrong key. That is, it is a pair $(i,s')$ with $i\in I$, $`\mathsf{W}(\mathrm{reg},\mathrm{salt},i,s')=a'_i`$ and $\mathrm{Tree}(v_i+\mathrm{pad}'(s'))\ne a$, where $\mathrm{pad}'(s')$ is the pad that $s'$ gives.
- For any other part, it is a list of era keys whose entries, in order, rebuild the root in $x$, and none of whose keys $s_e$ has $\mathrm{Ok}(x,v,s_e)$.

Under the cap of $2^{27}$ entries, a refutation can be checked in time below $2^{40}$.

**Lemma 4 (a refuted claim gives a collision).** From a refutation of $(x,v)$ and a string $z$ with $\mathrm{Ok}(x,v,z)$, one can efficiently compute a collision of $\mathsf{W}$.

*Proof.* Take an activation first. If the secret $`s'_i`$ in $z$ were $s'$, then Ok would give $\mathrm{Tree}(v_i+\mathrm{pad}'(s'))=a$, which is false. So $`s'_i\ne s'`$, and both hash to $`a'_i`$.

For the other parts, the listed keys define the whole tree of depth 40 under the root. Walk down it along the path that $z$ decrypts. At each node the path and the tree have the same value, so their two inputs either collide or are equal, and if they are equal we go on. If we reach an unused leaf of the registry at depth 33, we have a collision between the domains empty and node. Otherwise the walk ends at $\mathsf{W}(\mathrm{ep},e,z)=\mathsf{W}(\mathrm{ep},e,s_e)$ for a listed key. Since $s_e$ fails Ok, we have $z\ne s_e$. ∎

Lean proves both cases, for any hash and any predicate Ok that includes the path (`act_refuted`, `path_from_key`). In the second, the colliding inputs are one of those on the path and one of those that rebuild the root from the listed keys.

### Registration puts a secret in the log

It remains to show that an accepted registration almost always has a good index in $I$. We state this in a form that will also serve against quantum queries.

A *database* is a partial function from oracle inputs to answers, such as a query log. Take a property $\mathcal{P}$ of databases, a database db and an input $\xi$ outside it. The *flip fraction* is the fraction of answers $y$ for which adding $(\xi,y)$ to db changes whether $\mathcal{P}$ holds. A property with small flip fractions is hard to bring about, classically by a union bound and quantumly by Lemma 12. An L-entry is an entry with the tag L, and likewise for D and C.

**Lemma 5 (registration).** There is a property $`\mathcal{P}_{\mathrm{reg}}`$ that is false on the empty database, and has flip fraction at most $`\max(e_{\mathrm{reg}},j2^{-256})`$ at databases of $j$ entries. It holds whenever the database contains the verifier's queries for an accepted registration with no good index in $I$, or contains two L-entries with equal $(\mathrm{salt},i,c)$. So after $Q$ classical queries, the probability that either has happened is at most

```math
\kappa_{\mathrm{reg}}=Qe_{\mathrm{reg}}+Q^2/2^{257}.
```

*Proof.* Let $`\mathcal{P}_{\mathrm{reg}}`$ say that one of three things holds. Two D-entries share an answer; or two L-entries share $(\mathrm{salt},i,c)$; or some C-entry $(d,\nu)$ has its zero bits and $u'$ distinct indices, and these are exactly the indices that are not good for a D-entry with answer $d$. After a successful verification every $i\notin I$ is good, so a registration with no good index in $I$ falls under the third case.

A new C-entry never removes the property. If the property is false, then $d$ has at most one D-entry, whose set of indices that are not good is fixed, and at most a fraction $`e_{\mathrm{reg}}`$ of answers hit that set. A new D-entry matters only if its answer equals that of another D-entry, or the $d$ of a C-entry. A new L-entry at index $i$ matters only if its $c$ equals the $c_i$ of a D-entry, or the $c$ of an L-entry. In both cases each existing entry supplies at most one such value. Classically some query must make the property true, and we sum over the queries. ∎

Lean proves the bound $`\kappa_{\mathrm{reg}}`$ for registrations with no good index, over a uniform function and any deterministic algorithm of $Q$ queries (`regGood_page`).

## D. Compiling wallet proofs into a block proof

We now replace the wallet's oracle by a Merkle tree under $H$, and draw its challenges from $G$. The aggregator then proves, for a whole batch at once, that all the Merkle paths are valid and that the checks of Section B pass. Its own proof is never verified in a circuit, so its trees can use $G$. The section ends with Lemma 7, which says that the query log reveals every message and opening behind an accepted block proof.

### The wallet's commitment

*Tree 1* commits to the oracle $\pi$. All its values are outputs of $`H_{\sigma}`$, with their role in the domain byte. Split a column into a head and a remainder, which may be empty, and put $`\upsilon=(H_{\sigma}(\mathrm{head}),\mathrm{remainder})`$. The column's leaf is $`H_{\sigma}(\upsilon+\mathsf{S}s,s)`$, for a uniform nonzero salt $s$ of $\sigma+256$ bits. The term $\mathsf{S}s$ makes the leaf hiding with no assumption on $H$ (Lemma 11). It is binding as long as $H$ resists collisions. If two different pairs (column, salt) have the same leaf, then either the outer inputs collide, or $s$ and $\upsilon$ agree and the heads collide. The leaf is a variant of the commitment of [Halevi and Micali](https://doi.org/10.1007/3-540-68697-5_16), with one matrix for all leaves. [Unruh](https://eprint.iacr.org/2015/361) (Lemma 30) shows that theirs is collapse-binding, a quantum form of binding, if the hash is collapsing.

Over the leaves of each stratum stands a forest of fixed shape, with arities from 2 to 8 and at most 8 top nodes. The root $`\mathrm{rt}_1`$ is the hash of all the top nodes. The tree has $N_1$ nodes, of which $w_1$ lie on the $t$ paths of an opening.

The wallet hashes the root with a nonce into a short digest, and asks $G$ for the first challenge:

```math
d_1=H_{\sigma_1}(\mathrm{rt}_1,\nu_1),\qquad q_1=(\mathrm{cl},x,d_1),\qquad G(q_1)=(b\text{ bits},\rho_1).
```

It takes the least $\nu_1$ for which the $b$ bits are zero, and answers only that challenge.

### Three ways to draw the positions

The positions $J$ must be drawn after msg is fixed, and validators never see msg. The three modes differ in how they fix it. A part's class sets its *geometry*, which consists of the mode and all the sizes of the wallet proof. In each mode Verify turns a part into a *record*, which is what the block proof needs to know about it.

**Mode 1** lets the aggregator's commitment fix the messages. Each wallet sends $`(\mathrm{rt}_1,\nu_1,\mathrm{msg})`$. The aggregator commits to all of them, and draws one set $J$ for the whole batch (steps S1 and S2 below). The wallets then open those positions. We call this exchange a *session*, and take $t'=3t$, so that a wallet proof can go through three. The stub is $d_1$, and the record is $\mathrm{rec}=(d_1,\rho_1,y)$, with $y$ as in (C0).

**Mode N** has the wallet commit to its own message, and takes $t'=t$. The encoding $`\mathrm{Enc}_2(\mathrm{msg})`$ writes msg as 8 rows over $\mathbb{F}$, and encodes them on $n_2$ points of $GF(2^{32})$ in $t_2$ strata, with agreement $A_2$ and list bound $L_2$. *Tree 2* commits to this word without salts. It has root $`\mathrm{rt}_2`$ and $N_2$ nodes, of which $w_2$ lie on $t_2$ paths. The wallet takes the least $\nu_2$ for which

```math
d_2=H_{\sigma_2}(\mathrm{rt}_1,\mathrm{rt}_2,\nu_2),\qquad q_2=(q_1,d_2),\qquad G(q_2)=(0^b,J).
```

The stub is $(d_1,d_2)$, and the record adds $d_2$, $J$ and the directions of the paths to $J$. The block proof never hashes msg. It compares $`\mathrm{Enc}_2(\mathrm{msg})`$ with tree 2 at $t_2$ random positions, which the aggregator can open by itself from msg and some uploaded subtree roots.

**Mode Q** fixes the messages as mode 1 does, with $t'=3t$, but has each wallet grind its own positions. After step S1 the wallet receives that step's query $q_S$ and its own index $i$ in the batch. It takes the least 32-bit $\nu_2$ for which $q_2=(q_1,q_S,i,\nu_2)$ has $G(q_2)=(0^b,J)$, and opens $J$. The stub is $(d_1,\nu_2)$, and the record adds $J$ and its directions. Verify takes both $q_S$ and $i$ from the block proof, which says where in the batch each record belongs (by the function $\iota$ below).

### Records, maps and cuts

The instance of a block proof is the root of a binary $`H_{256}`$ tree over the hashes of its records. This *record tree* has separate domains for leaves and inner nodes, a public shape, and a public class label for each of its *slots*, the places of the records.

A block need not use every slot. It carries a *map*, which marks some slots as *active* and replaces other subtrees by their 32-byte values, the *cuts*. For each active slot, Verify derives the record from $(\mathrm{cl},x,\mathrm{stub})$, and checks the zero bits, the label and the geometry. Then it rebuilds the root. Every part must be active somewhere, and every block proof must have an active slot.

A cut changes neither the root nor the block proof. So dropping transactions, using batches that overlap, and moving a batch to another block all need no proving. In modes 1 and Q, putting a wallet proof into a new batch costs the wallet a session. A later anchor changes $x$ and $q_1$, so in every mode it needs a new wallet proof.

### What the block proof proves

The aggregator commits to its data in two stages, since in modes 1 and Q the openings arrive only after the messages are fixed.

The first table, $`\mathcal{D}_1`$, has $n_s\le 2^{13}$ *segments*, one for each wallet proof. A segment holds, as symbols of $\mathbb{F}$, the record, the roots, the nonces, msg and the values $`(\Lambda_i)_{i<m+15}`$. In mode Q, the record's positions and directions are not yet known, and go into the second table.

The second table, $`\mathcal{D}_2`$, has a block of data for each of the $n'\le n_s$ slots. An increasing function $\iota$ matches slots to segments, so a wallet that fails to answer can simply be left out. A slot holds *units*, each of which is the trace of one permutation call: its input state and its 12 round outputs. There are units for the columns, the paths, the top nodes, the digests, the record's hash and one inner node of the record tree.

Write $`\mathcal{D}_j[i,\jmath,u]`$ for bit $u$ of symbol $\jmath$ in segment or slot $i$. Each table is arranged as a matrix $`\mathcal{M}_j`$, with symbol $a2^{\kappa}+c$ of $i$ in row $a$ and column $(i,c)$. We require that $n_s2^{\kappa}\le 2^{26}$, and that the two matrices together have at most $2^7$ rows. The rows are Reed–Solomon encoded at rate 1/4, with points and basis over $GF(2^{32})$. The result is an interleaved word $\varphi_j$, with agreement $A^{(j)}$ and list bound $L^{(j)}\le 2^6$.

The relation $`\mathcal{R}_S`$ takes as public inputs the shared positions, $\iota$, and the shape, labels and root of the record tree. For every slot $i$, with its segment $\iota(i)$, it requires these families of equations.

- (K) Every unit is a correct trace of the permutation. These are bit equations $ab+c=0$, with $GF(2)$-affine $a,b,c$.
- (W) The wiring is correct. These $GF(2)$-affine equations cover the sponge's capacities and padding, the term $\mathsf{S}s$, the children's places in their parents, the equality of hash inputs with the data in $`\mathcal{D}_1`$, the digests, the edges and root of the record tree, and (C0). In mode N they also equate the opened leaves of tree 2 with $`\mathrm{Enc}_2(\mathrm{msg})`$.
- (Sel) In modes N and Q, where each wallet has its own positions, the paths of tree 1 follow the record's directions. A child's value equals $`\sum_{\delta}\mathrm{sel}_{\delta}\cdot(\text{place }\delta\text{ of the parent})`$, where $`\mathrm{sel}_{\delta}`$ is a product of at most 3 affine forms in the direction bits.
- (T) The values $\Lambda_i$ are correct: $\Lambda_l(r+h_l)Z'(h_l)=\Lambda_m$ for $`l<m`$, $`\sum_{l<m}\Lambda_l=1`$, and $`\Lambda_{m+i+1}=r\Lambda_{m+i}`$.
- Checks (C1) to (C4) hold, with these $\Lambda_i$ and with the columns read from the blocks that the units absorb. Check (C2) is multiplied by $\Lambda_m$, to clear its denominator.

Family (T) does force the right values. If $r\notin\mathbb{K}$, the identity $\sum_l1/((r+h_l)Z'(h_l))=1/Z(r)$ gives $\Lambda_m=Z(r)\ne 0$, and then $\Lambda_i=B_i(r)$ for all $i$. Lean proves that the first two conditions hold exactly for these values (`lagrange_table_forced`). So for a record that Verify derived, $`\mathcal{R}_S`$ says that all hashes are valid and that the verifier of Section B accepts.

### From the relation to one sum

The aggregator proves $`\mathcal{R}_S`$ by sumchecks. For that we combine all its equations into one random sum, and write this as a few sums of products.

Let $\mathrm{eq}(\tau,i)=\prod_c(1+\tau_c+i_c)$, the multilinear polynomial that tests two bit strings for equality. The factors of our products are *functionals*, which read every slot in the same way:

```math
\phi(i)=\phi_0+\sum\Omega_1[\jmath,u]\,\mathcal{D}_1[\iota(i),\jmath,u]+\sum\Omega_2[\jmath,u]\,\mathcal{D}_2[i,\jmath,u].
```

The coefficients are public and independent of $i$, and we put $\phi(i)=\phi_0$ for $i\ge n'$. Any $GF(2)$-affine function of a slot's data is a functional.

A *term* is a sum $`\sum_ie[i]\sum_{\mathbf{b}}\prod_c\mathsf{t}_c(i;\mathbf{b})`$. Here $\mathbf{b}$ ranges over a Boolean cube, $e$ is a public vector that vanishes for $i\ge n'$, and each entry $`\mathsf{t}_c(i;\mathbf{b})`$ is a functional. The multilinear extension of $`\mathsf{t}_c`$ in $\mathbf{b}$ is again a functional at every point, so a sumcheck over the cube leaves a claim of the same kind. Even the powers of a slot's value $y$ fit this form. We have $y^p=\prod_c(1+p_c+p_cy^{2^c})$, where the $p_c$ are the bits of $p$, and in a binary field $y^{2^c}$ is $GF(2)$-linear in $y$.

The verifier batches the equations with the following challenges, all uniform in $\mathbb{F}$ and drawn in step S4 below.

- A vector $\tau$ with $\lceil\log_2 n'\rceil$ coordinates separates the slots.
- There is one $\alpha$ for each family of equations, each row $V_a$, each side of an edge of the record tree, and the root.
- For each family, a vector $\tau'$ separates the equations within it.
- The values $\zeta_1,\ldots,\zeta_t$ separate the positions $\xi_j\in J$.
- The values $\eta_a$ separate the 128 equations of (C1). They define a $GF(2)$-linear map by $\eta(\epsilon_a)=\eta_a$.

An equation's error is its left side plus its right. The *batched sum* adds up all the errors. One in slot $i$ has weight $`\alpha\,\mathrm{eq}(\tau,i)`$, multiplied by $\mathrm{eq}(\tau',\text{index})$ in (K), (W), (Sel) and (T), by $\zeta_j\eta_a$ in (C1), and by $\zeta_j$ in (C2) to (C4). The batched sum splits into the terms of the table, where $U[\cdot,j]$ is the column at $\xi_j$. We omit the factors $\alpha$ and $e[i]$, and take every array to be zero outside its range.

| Source | Summand | Cube |
| --- | --- | --- |
| (W), (T) | $\phi$, and $\phi+r\phi'$ | none |
| (K) | $\mathrm{eq}\cdot ab$, $\mathrm{eq}\cdot c$ | unit, gate |
| (Sel) | $`\mathrm{eq}\cdot\mathrm{sel}_{\delta}\cdot\phi_{\delta}`$ | $j$, level |
| (C2) | $`\zeta_j\xi_j^pa_{pu}b_{pu}`$; $\zeta_j\xi_j^p\,\mathrm{sw}\,\Lambda_lv[l,p]$; $\zeta_j\Lambda_m\Lambda_iU[Q_i,j]$ | $j,p,u$; $j,p,l$; $j,i$ |
| The message's side of the checks | $\zeta_j\xi_j^p$ times $c_p$, $`\Lambda_m\hat{q}_p`$, $`\sum_u\beta_u\eta(\hat{w}_{pu})`$, $g[p]$, $V_a[p]$ | $j,p$ |
| The column's side of the checks | $\zeta_j\eta(\lambda)U[\mathrm{row},j]$; $\zeta_j\gamma^i\xi_j^PU[i,j]$; $\zeta_j\gamma^{R+1}U[M,j]$; $\zeta_jU[V_a,j]$ | $j$, row |
| Glue, for each label | $`\zeta_j\Gamma[\rho;l,P-1-p]\,\theta^{\rho}\xi_j^pU[l,j]`$ | $j,p,l,\rho$ |

In these terms $e[i]=\mathrm{eq}(\tau,i)$, restricted to the slots of one label if the term depends on the class. The forms $`a_{pu},b_{pu},c_p`$ and sw are evaluated at $(\hat{w},\hat{c})$. They are functionals, because $`\hat{c}_j`$ is linear in the $\Lambda_l$, with public coefficients. An edge of the record tree joins two slots, and its child's side takes the weight of the parent's slot. In mode 1 the $\xi_j$ are public, and sums over public indices are folded into the factors.

We limit the sizes to $k\le 2^{13}$, $P\le 2^{10}$, $`R<2^{11}`$, $`N_g<2^{19}`$ and $2^{12}$ units per slot. Each term then has at most 31 factors that are not public, and degree at most 16 in each variable of its cube. The batched sum has degree at most 48 in the challenges.

### The block proof's protocol

The protocol has three stages. Steps S1 to S4 commit to the two tables. A committed word may be close to several codewords, so after each commitment the prover evaluates the matrix's multilinear extension $`\tilde{\mathcal{M}}_j`$, in at most 64 variables, at a random point. This early answer, a *pin*, singles out one member of the list. Steps S5 to S8 reduce the batched sum to linear claims about the bits of the matrices. Steps S9 and S10 check those claims against the commitments.

| Step | The prover sends | Challenge | Error |
| --- | --- | --- | --- |
| S1 | $n_s$, $\kappa$, the geometry, $\varphi_1$ | $z_1$ over $\mathbb{E}$ | $2^{17}/2^{256}$ |
| S2 | $`y_1=\tilde{\mathcal{M}}_1(z_1)`$ | $b_0+\lceil\log_2 n_s\rceil$ zero bits; then $J$ in mode 1, the $t_2$ positions in mode N, and nothing in mode Q | counted in Section E |
| S3 | $\iota$, the record tree's shape, labels and root, $\varphi_2$ | $z_2$ over $\mathbb{E}$ | $2^{17}/2^{256}$ |
| S4 | $`y_2=\tilde{\mathcal{M}}_2(z_2)`$ | the batching challenges | $48/2^{128}$ |
| S5 | a value for each term, with sum 0; sumchecks over the cubes | in $\mathbb{F}$ | $16/2^{128}$ |
| S6 | after batching the claims, one sumcheck over the slot $i$, ending at $\varrho$ | in $\mathbb{F}$ | $32/2^{128}$ |
| S7 | each factor's contributions from $`\mathcal{D}_1`$ and $`\mathcal{D}_2`$ at $\varrho$, in $\mathbb{F}$-coordinates, to be batched for each table | in $\mathbb{F}$ | $1/2^{128}$ |
| S8 | for each table, a sumcheck over the symbol $\jmath$, ending at $\varsigma_j$; then $`s_{j,u}`$ for $`u<128`$ | in $\mathbb{F}$ | $2/2^{128}$ |
| S9 | nothing | $`\xi'_a,\chi_1,\ldots,\chi_4\in\mathbb{E}`$ | $(2+2^{12})/2^{256}$ |
| S10 | the opening proof | see below | see below |

The errors are for one round, before grinding, and each round over $\mathbb{F}$ also carries 8 zero bits. Claims are batched with one independent challenge for each.

After step S7, the claim about table $j$ is $`\sum_{\jmath,u}\Omega_j[\jmath,u]\sum_ie_j[i]\mathcal{D}_j[i,\jmath,u]=y`$. Here $e_2[i]=e_1[\iota(i)]=\mathrm{eq}(\varrho,i)$, and $e_1$ is zero on the other segments. Step S8 sums out $\jmath$, and leaves one claim for each bit position $u$. With $`\omega_j[i,\jmath]=e_j[i]\,\mathrm{eq}(\varsigma_j,\jmath)`$, the prover claims that $`s_{j,u}=\sum\omega_j\mathrm{bit}_u(\mathcal{M}_j)`$. The verifier checks $`\sum_u\tilde{\Omega}_j(\varsigma_j,u)s_{j,u}`$ against the sumcheck's last claim.

Step S9 turns these claims about bits into a claim about symbols, by the same transposition as in (C1). Put $`s'_{j,a}=\sum_u\epsilon_u\mathrm{bit}_a(s_{j,u})`$, and let $\xi'$ be the $GF(2)$-linear map with $`\xi'(\epsilon_a)=\xi'_a`$. For each table we now have the claim $`\langle\xi'(\omega_j),\mathcal{M}_j\rangle=\sum_a\xi'_as'_{j,a}`$ and the pin $`\tilde{\mathcal{M}}_j(z_j)=y_j`$. The verifier combines the two claims with $\chi_1,\chi_2$ and the two pins with $\chi_3,\chi_4$. It can evaluate the extension of $\xi'(\omega_j)$ as a product in $`\mathbb{F}\otimes_{GF(2)}\mathbb{E}`$, as Diamond and Posen show.

Step S10 shrinks the matrices level by level. A level starts with words $\varphi_j$, two at level 1 and one after that, padded with zero rows to $2^h$ rows. It has a linear claim $`\sum_j\langle\omega_j,\mathcal{M}_j\rangle=y`$, where $\omega_j$ now denotes the current weights.

1. Each of $h$ *row rounds* is a sumcheck step of degree 2, with a challenge $c\in\mathbb{E}$. It folds the words, matrices and weights, replacing each by $(1+c)\cdot\text{first half}+c\cdot\text{second half}$. One row $`\mathcal{M}'_j`$ of each matrix remains.
2. The prover concatenates these rows, reshapes them into a new matrix $\mathcal{M}'$, and commits to its encoding $\varphi'$. Padding has weight 0, and the list bound is $L'\le 2^{11}$.
3. The *position round* gives $g_p$ zero bits and $q_p$ uniform positions for each old word. The verifier reads those columns and folds them. It adds the linear claims that the encoding of $`\mathcal{M}'_j`$ has the resulting values.
4. Batching the claims over $\mathbb{E}$ gives the next level's claim.

At the last level $\mathcal{M}'$ is sent in the clear, so $L'=1$, and a sumcheck of degree 2 finishes the proof.

Let $N_c$ be the length of a word and $A_c$ its agreement, which must meet the conditions of Section A with $\mu\le 16$. The error per round is

```math
e_S=\max\Big(2^{-130},\ \max_{\text{levels, words}}2^{-g_p}L'\big((A_c-1)/N_c\big)^{q_p}\Big).
```

Let $`\mathcal{D}_j^{*}`$ be the member of the list of $\varphi_j$ that fits the pin $`\tilde{\mathcal{M}}_j(z_j)=y_j`$, if there is exactly one, and write $`\mathcal{D}^{*}=(\mathcal{D}_1^{*},\mathcal{D}_2^{*})`$.

**Theorem D1 (the block proof as an IOP).** The protocol is complete. Within the size limits above, each challenge has an *exceptional* set, fixed by the transcript before it, whose density is at most $e_S$ when the zero bits are included. If the verifier accepts and no challenge is exceptional, then $`\mathcal{D}_1^{*}`$ and $`\mathcal{D}_2^{*}`$ exist and satisfy $`\mathcal{R}_S`$.

*Proof.* For the true data every claim is an identity, which gives completeness. Extensions agree with their tables on the cube, and $\sum_i\mathrm{eq}(\varrho,i)=1$ takes care of the constants $\phi_0$. For soundness we suppose that the conclusion fails, and follow a false claim to the end.

*Pins.* Lists are taken over $\mathbb{E}$. At level 1 their members take values in $\mathbb{F}$, by interpolation. Two distinct members have distinct extensions, of degree at most 64, and there are at most $2^{11}$ pairs. So outside the exceptional set at most one member fits $y_j$. If some $`\mathcal{D}_j^{*}`$ does not exist, then every choice of one member from each list violates a pin, and we go on at S9. Otherwise $`\mathcal{D}^{*}`$ violates $`\mathcal{R}_S`$, and it is fixed before the challenges of S4.

*Step S4.* The weights of distinct equations are linearly independent polynomials in the challenges. Indeed the $\alpha$ separate the families, and within a family the weights are products of the basis $\mathrm{eq}(\tau,i)$ with $\mathrm{eq}(\tau',\cdot)$, $\zeta_j\eta_a$ or $\zeta_j$. So the batched sum is a nonzero polynomial over $\mathbb{E}$, and it vanishes on at most a fraction $48/2^{128}$ of the points over $\mathbb{F}$.

*Steps S5 to S8.* We keep the invariant that some pending claim is false for $`\mathcal{D}^{*}`$, and follow the first such claim. If a false sum is split, one of its pieces is false. In a sumcheck round, a polynomial that passes the check differs from the true one, and the two agree at no more points than their degree. A batch that contains a false claim is false, except with probability $2^{-128}$. After S5 each claim is a sum over $i$ of $e[i]$ times at most 31 functionals, so its extension in $i$ has degree at most 32. If all the values in S7 were true, the last check of S6 would fail. For the same reason, some $`s_{j,u}`$ is false.

*Step S9.* The map $`(s_u)\mapsto(s'_a)`$ transposes a bit matrix, so it is a bijection. It sends the true values to

```math
\sum_u\epsilon_u\sum\mathrm{bit}_a(\omega)\mathrm{bit}_u(\mathcal{M})=\sum\mathrm{bit}_a(\omega)\mathcal{M},
```

and we have $`\langle\xi'(\omega),\mathcal{M}\rangle=\sum_a\xi'_a\sum\mathrm{bit}_a(\omega)\mathcal{M}`$. So for $`\mathcal{D}^{*}`$ the error of the combined claim is a nonzero polynomial of degree 2 in $(\xi',\chi)$. Every other pair of list members violates a pin, so its error is affine in $\chi_3$ or $\chi_4$, with a nonzero constant slope. A union bound gives a new invariant: *the claim is false for every tuple of list members*.

*Row rounds.* As $c$ varies, the folded word moves along a line. If $c$ is not bad in the sense of Fact M, then a member of the folded word's list agrees with it on a set where both halves are codewords. These codewords form a member of the old list, whose fold is the given member. For each old tuple, the sumcheck step keeps the claim false for all but 2 values of $c$. So the error is at most $(2E_1+2^{13})/2^{256}$. This is below $2^{-130}$, because $`E_1<2^{80}`$ for $N_c\le 2^{32}$ and $\mu\le 16$.

*Position rounds.* Take $\mathcal{M}'$ in the list of $\varphi'$. If the encoding of every $`\mathcal{M}'_j`$ agrees with its folded word in at least $A_c$ positions, then the tuple is listed, and the old claim is false for it. Otherwise, for one of the words, all $q_p$ new claims hold with probability at most $((A_c-1)/N_c)^{q_p}$. Take a union bound over the $L'$ members, and another for the batching. At the end $\mathcal{M}'$ is explicit, the claim stays false, and the verifier rejects. ∎

### Reading a block proof from the log

We compile this IOP under $G$ with Merkle trees and Fiat–Shamir, following [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). Each word is committed by a tree with values of $\sigma_G$ bits. Each tree query carries an *address*, which names the geometry, the sizes, the word and the node. The challenges come from a chain of queries. *Chain query* $j$ holds its address, the digest of chain query $j-1$, the new root, the clear message and a nonce. Its answer is a digest of $\sigma_G$ bits, together with challenge $j$.

So the digest at an address $\alpha$ has a fixed place in the queries at the parent address, the *field* for $\alpha$. That lets us read a transcript out of a database. The *walk* from an input follows its fields downward, each time to an entry with the right address and digest. It is *ambiguous* if two entries match, and it reads a column as zero if none does. A walk from a chain query defines a partial transcript if it is unambiguous and reaches all the earlier chain addresses.

**Lemma 6 (the compiled block proof).** Let $`\mathcal{P}_S`$ be the property that two entries share their address and digest, or that the walk of some chain entry, whose address names a geometry and sizes that Verify accepts, defines a partial transcript for which its answer is exceptional. Let $e_S$ be the largest error over those.

(a) At databases of $j$ entries, the flip fraction of $`\mathcal{P}_S`$ is at most $e_S+j2^{-\sigma_G}$.

(b) Suppose that a database contains the verifier's queries for an accepted block proof, and that $`\mathcal{P}_S`$ fails. Then for the words that the walk reads, $`\mathcal{D}_1^{*}`$ and $`\mathcal{D}_2^{*}`$ exist and satisfy $`\mathcal{R}_S`$.

(c) After $Q$ classical queries, the following hold except with probability $Qe_S+Q^2/2^{\sigma_G+1}$. The property $`\mathcal{P}_S`$ fails, and the walk from each query is the same in the final log as in the log just before that query's answer.

*Proof.* Call an answer at address $\alpha$ a *hit* if its digest equals the digest of an entry at $\alpha$, or the field for $\alpha$ of an entry. Each entry supplies at most one such value.

(a) An answer that is not a hit changes no other walk and makes no collision. The walk from the new input does not read that input's own answer, so the exceptional set is fixed.

(b) The walks are unambiguous and contain the verifier's queries. So the verifier accepts the walk's transcript, and no challenge in it is exceptional. Apply Theorem D1.

(c) Without hits, no walk changes after its query. Sum the fractions of hits and of exceptional answers over the queries. ∎

The reduction's decoder, which we call *Vis*, now makes the aggregator's data visible. For every accepted block proof it reads $\varphi_1$ and $\varphi_2$ by the walk, in the log as it stood before the answers to the S1 and S3 queries. It list-decodes both words and keeps $`\mathcal{D}^{*}`$. Let $t_E$ be its running time. We say that Vis *succeeds* if no two queries $q_1$ have the same $\rho_1$, and the following hold for every block proof:

- $`\mathcal{D}^{*}`$ satisfies $`\mathcal{R}_S`$.
- The chain queries were made in order, with unique digests.
- Each active slot holds the record that Verify derived.
- In modes 1 and N, each active slot's $q_1$, and in mode N its $q_2$, was asked before the S2 query.

**Lemma 7 (the log reveals the batch).** Suppose that each value of $\rho_1$ and of $J$ has probability at most $2^{-500}$, as in all the parameter sets of Section I. In a classical run with $Q$ queries and time $T'$, Vis included, the probability that Verify accepts and Vis fails is at most

```math
\kappa_{\mathrm{vis}}=Qe_S+Q^2/2^{\sigma_G+1}+a_{256}(T')+Q^22^{-485}.
```

If Vis succeeds, then $\varphi_1$ is a function of the log before the S1 answer, and $`\mathcal{D}_1^{*}`$ is a function of the log before the S2 answer.

*Proof.* Lemma 6 gives $`\mathcal{R}_S`$ and the order of the chain queries. It gives the last sentence too, since the S2 query holds $y_1$ and names the S1 query.

The record tree in $`\mathcal{D}_2^{*}`$ and the pruned tree of the map have the same root and shape. Walking down both gives equal records in the active slots, or a collision of $`H_{256}`$. Records under cuts are never used.

Suppose that, in mode 1 or N, the query $q_1$ or $q_2$ came after the S2 query. Then its fresh answer would have to equal a value in one of $2^{13}$ records, in one of at most $Q$ words that were already fixed. Over all queries this has probability at most $Q^22^{13-500}$ for each of the two kinds. Two equal values of $\rho_1$ add $Q^22^{-501}$. ∎

## E. The classical ledger theorem

The reduction decrypts the chain from the query log, and if that succeeds it has a witness for every part. Most of this section goes into bounding the probability that it fails.

### Decrypting the chain

The *main line* runs $\mathcal{A}$ with $\mathcal{C}$, sampling $G$ lazily, and then runs Verify and Vis. Last, it tests the parts in chain order. It reads each part's $v$ from $`\mathcal{D}_1^{*}`$, at the part's first active slot, and collects era keys as it goes.

- An activation is *Good* if some good index $i\in I$, with its logged secret $s'$, has $\mathrm{Tree}(v_i+\mathrm{pad}'(s'))=a$. We store that era key.
- Any other part is Good if some entry under its root has a stored era key whose $s_e$ satisfies $\mathrm{Ok}(x,v,s_e)$. For a renewal, we store $\mathrm{ek}^{+}$.

Let $\Phi$ be the event that Verify accepts, Vis succeeds and every registration has a good index in $I$, and yet some part is not Good. Put $`p_{\Phi}=\Pr[\Phi]`$. The first such part is the *named part*. All earlier parts are Good, so all earlier entries have stored keys, and the main line holds a refutation of the named part's $(x,v)$. Lean proves this step together with Lemma 4: at the named part, every $z$ with $\mathrm{Ok}(x,v,z)$ gives a collision with an input that the main line holds (`named_collision`).

The test takes time $t_d\le N2^{40}$. If $\mathcal{A}$, $\mathcal{C}$ and Verify take time $T$, the main line takes $T'=T+t_E+t_d$. We take $T'$ to be a strict bound, which also allows for sampling $G$, for entering one wallet proof's hash inputs in a search tree that the reruns share, and for one use of Lemmas 3 and 4.

The main line keeps its whole query log, indexed by input and by digest, so $`\mathrm{Adv}_w(T')`$ is for adversaries with memory for every query to a proof tag. Section I counts a query and its look-up as one step. A logarithmic cost for a look-up raises the time in $`\mathrm{Adv}_w`$ by at most that factor, and leaves alone the terms that TurboSHAKE's claim gives, which count permutation calls.

Let $Q\ge 2^b$ bound the number of queries to proof tags that $\mathcal{A}$ and Verify make together, and put $Q'=Q2^{-b}\ge 1$. We answer repeats from the log, and before answering a query $q_2$ we ask any $q_1$ and $q_S$ that it contains. This still leaves at most $Q$ queries of each kind: $q_1$, $q_2$, the block proof's trees and chain, and registration.

**Theorem 1 (classical ledger bound).** Assume FC and the hypothesis of Lemma 7. For every classical adversary,

```math
\mathrm{Adv}\le\kappa_{\mathrm{vis}}+\kappa_{\mathrm{reg}}+p_{\Phi}+\mathrm{Adv}_w(T'),
```

where $`p_{\Phi}`$ is bounded by Theorem E1 below.

*Proof.* Suppose that Verify accepts. Outside the events of Lemmas 7 and 5, and outside $\Phi$, every part is Good. An adversary for the game with given witnesses runs the main line once, with the real $\mathcal{C}$. It samples $G$ on the proof tags itself, and passes all other queries on. It outputs the decrypted $w$ of each part. Ok gives $`(x,w)\in\mathcal{R}_{\mathrm{cl}}`$, and Win is unchanged. ∎

The guarantee is for validators who have checked every block proof and every registration. It does not depend on how wallets draw their keys and randomness, since the adversary runs them all. It also covers a wallet that makes its own block proof with $n_s=1$, which is a non-interactive use of mode 1.

### Why decryption rarely fails

We would like to apply Theorem B1 to the named part. That theorem needs an oracle $\pi$ that is fixed before the challenge, and the attacker has fixed only a digest. So we define $\pi$ by a vote. Consider all the ways in which the run could go on from that moment and end by naming this part. At each node of tree 1, take the value that the attacker opens most often.

Suppose that it opens some leaf one way in 90% of these runs, and another way in 10%. We write the first value into $\pi$, and say that the other runs *deviate*. Two runs drawn independently from the whole vote then differ at the leaf with probability 18%, and when they do, they show a collision. So if collisions are hard to find, deviations are rare.

Runs that do not deviate behave as if they had sent $\pi$. Unless their challenges were lucky, their messages describe a satisfying assignment. Two runs that describe the same one almost always give us the key (Lemma 3), and the key and the refutation give a collision (Lemma 4). The reduction never has to compute $\pi$. It only reruns the attacker and compares what it sees.

We treat the digest more leniently than the tree, and allow it its $K$ most frequent preimages, each with its own $\pi$. Here $K$ is either 1 or at least 16, and so is the corresponding number $K_2$ for the second digest of mode N. For $`0<p_0\le 1`$, the errors for a digest and for a tree are

```math
\mathrm{Dg}(\sigma',1)=\sqrt{Q'a_{\sigma'}(2T')},\qquad\mathrm{Dg}(\sigma',K)=\sqrt{8p_0KQ'T'/W_{\sigma',K}}\quad(K\ge 16),
```

```math
\mathrm{Tr}(N_0,w)=\min\Big(\sqrt{Q'N_0a_{\sigma}(2T')},\ \sqrt{8p_0(4\sqrt{N_0}+4w+7)Q'T'/W_{\sigma,1}}\Big).
```

The expressions with a collision probability come from rewinding once, and those with a work factor from rewinding many times. All modes share the error

```math
B_0=Q'K\big(e_1+8L2^{-127}\big)+\mathrm{Dg}(\sigma_1,K)+\mathrm{Tr}(KN_1,w_1)+\sqrt{Q'KL\,a_{512}(2T')}+2^{-256}.
```

Its terms pay, in order, for a lucky first challenge, a preimage of the digest outside the $K$ allowed, a deviation in tree 1, the collision of Lemma 4, and the existence of a simulation trapdoor. Each mode adds the probability of lucky positions. We put $B(p_0)=B_0+Q2^{-b_0}e_2$ in mode 1, and $B(p_0)=B_0+Q'L^{(1)}e_2$ in mode Q, where $L^{(1)}=1$ at the unique radius. Mode N also pays for the comparison with tree 2, for its second digest, and for tree 2 itself:

```math
B(p_0)=B_0+Q'K_2L_2e_2+Q2^{-b_0}\Big(\frac{A_2-1}{n_2}\Big)^{t_2}+\mathrm{Dg}(\sigma_2,K_2)+\mathrm{Tr}(K_2N_2,w_2).
```

If Verify accepts several modes, add all their extra terms. If it accepts several classes, they must share $b$, $b_0$, $K$, $K_2$ and the hash widths, and we take the largest of their errors, list sizes and node counts.

**Theorem E1 (the named part).** Assume FC. Then $`p_{\Phi}\le B(1)`$. Moreover, if $`B(p_0)<p_0`$, then $`p_{\Phi}\le B(p_0)`$.

Think of $p_0$ as a guess at $`p_{\Phi}`$. If the bound confirms a small guess, we get a better bound.

Lean proves the probabilistic part of the theorem, in a finite model of forks and reruns, for one digest and one tree with the first expression in Tr (`Fork.named_part` for $K\ge 16$ and $`B(p_0)<p_0`$, `Fork.named_part_one` for $K=1$). That is the form behind the sets of mode 1 in Section I that use the quadratic bound. The errors of the two challenges, the list bound, the conclusion of Theorem B1 for runs that agree with the table, and bounds on the success of the three finders enter as hypotheses.

We can now see why multi-collisions shorten the stub. With $K=1$ and the quadratic bound, the square of the digest's error is of order $Q'T'^2/2^{\sigma_1}$, so each further bit of security costs three bits of digest. With $K=128$, the work factors of our short digests are a little above $2^{\sigma_1}$. The square is then of order $KQ'T'/2^{\sigma_1}$, and each further bit costs about two.

### Rewinding

A *fork* $s$ is a prefix of the main line's history that ends in the middle of a fresh query $q_1$: its $b$ bits have just come up zero, and $\rho_1$ is still to be drawn. The prefix includes all randomness and answers so far, $\mathcal{C}$'s secrets, crs and $\mathsf{S}$. Our collision finders run $\mathcal{C}$ themselves, so rewinding asks nothing of a real signing device. Forks $s'$ at queries $q_2$ are defined in the same way, and the lemmas below hold for either kind.

Let $V(s)$ be the probability that the main line passes through $s$. Then $\sum_sV(s)\le Q'$, since the sum is the expected number of forks in a run. A continuation of $s$ is *useful* if $\Phi$ holds and the named part uses this query. Let $\mathrm{us}(s)$ be the probability of that, given $s$. For an event $\mathrm{Ev}\subseteq\Phi$, let $\mathrm{ev}(s)$ be the probability, given $s$, that the continuation is useful and Ev holds. Only one part is named, so $\Pr[\mathrm{Ev}]=\sum_sV(s)\mathrm{ev}(s)$.

The first lemma is the vote in the abstract. Take independent samples from one distribution. Each *reaches* at most $w$ of $N_0$ ordered cells, and has a value at each cell that it reaches. Fix a *heaviest*, or most probable, value for each cell. A sample *deviates* at a cell if it has another value there. Two samples *clash* if they have different values at one cell.

**Lemma 8 (plurality).** Let $\mu_c$ be the probability that a sample's first deviation is at $c$, and suppose that $\delta=\sum_c\mu_c>0$.

(a) With probability at least $\mu_c^2$, the first of two samples first deviates at $c$, and the second clashes with it there.

(b) If $M\ge(2\sqrt{N_0}+2w+2)/\delta$, then $2M$ samples contain a clash with probability at least $1/2$.

*Proof.* (a) Let the values at $c$ have probabilities $m_1\ge m_2\ge\cdots$. Whichever value $i$ the first sample has, the others weigh $\sum m-m_i\ge\sum m-m_1\ge\mu_c$.

(b) This is a birthday bound. We first thin out the clashes, with some extra continuous randomness, so that they all have the same probability. Put $\beta=\delta/(2N_0)$, $n_c=\lfloor\mu_c/\beta\rfloor$ and $\alpha=\beta\sum n_c\ge\delta/2$. If a sample $X$ first deviates at $c$, keep it with probability $n_c\beta/\mu_c$, and give it a uniform index $j\le n_c$. For each cell $c$ and value $i$, cut $n_c$ disjoint pieces of probability $\beta$ from the event that a sample reaches $c$ with a value other than $i$. A kept sample now names one piece, by its cell, value and index.

Split the samples into $X_1,\ldots,X_M$ and $Y_1,\ldots,Y_M$. Let $`I_{ab}`$ indicate that $X_a$ is kept and $Y_b$ lies in the piece that it names, which is a clash. Given $X_a$, the mean of $`I_{ab}`$ is $\beta$ on a set of probability $\alpha$, and 0 elsewhere. Given $Y_b$, each cell that it reaches contributes at most $\sum_i\Pr[\text{kept at }c\text{ with value }i]/n_c=\beta$, so the mean is at most $w\beta$. Hence the sum $\Sigma$ of all the $`I_{ab}`$ has mean $M^2\alpha\beta$, and variance at most $M^2\alpha\beta+M^3(1+w)\alpha\beta^2$. With $\chi=M\delta$,

```math
\frac{\mathrm{Var}\,\Sigma}{(\mathbb{E}\Sigma)^2}\le\frac{4N_0}{\chi^2}+\frac{2(1+w)}{\chi}\le\frac{2\sqrt{N_0}+2+2w}{\chi}\le 1.
```

So $\Pr[\Sigma>0]\ge(\mathbb{E}\Sigma)^2/\mathbb{E}[\Sigma^2]\ge 1/2$. ∎

**Lemma 9 (one rewind).** Let each fork have at most $N_0$ cells, reached only by its useful continuations, and let Ev be the event of a deviation. Suppose that two runs that clash can output a collision of $`H_{\sigma}`$. Then $`\Pr[\mathrm{Ev}]\le\sqrt{Q'N_0\,a_{\sigma}(2T')}`$.

*Proof.* Run the main line and, if $\Phi$ holds, rerun it once from the named part's fork. Apply Lemma 8(a) to all the continuations of $s$. The events are disjoint for different $(s,c)$, so $`a_{\sigma}(2T')\ge\sum_sV(s)\sum_c\mu_c(s)^2`$. Now apply Cauchy–Schwarz to $\Pr[\mathrm{Ev}]=\sum_sV(s)\sum_c\mu_c(s)$. ∎

One rewind cannot find $K+1$ preimages, and it pays for all $N_0$ cells where Lemma 8(b) pays for about $\sqrt{N_0}$. So we also rewind until we have many useful runs. That is slow at a fork that is seldom useful, but the main line just as seldom sends us there.

**Lemma 10 (many rewinds).** Let $`0<\delta\le 1`$, and recall that $Q'\ge 1$.

(a) Let $K\ge 16$. Suppose that each useful continuation carries a preimage under $`H_{\sigma}`$ of a digest fixed by the fork, and let Ev say that it is not among the $K$ heaviest. Then $`\Pr[\mathrm{Ev}]\le\delta p_{\Phi}+2KQ'T'/(\delta W_{\sigma,K})`$.

(b) In the setting of Lemma 9, suppose that a run reaches at most $w$ cells, and that clashes are found by tabulating hash inputs. Then $`\Pr[\mathrm{Ev}]\le\delta p_{\Phi}+2m_0Q'T'/(\delta W_{\sigma,1})`$, where $m_0=4\sqrt{N_0}+4w+7$.

*Proof.* Run the main line and, if $\Phi$ holds, draw continuations of the named part's fork until $M_0$ of them are useful. The loop at $s$ is entered with probability $V(s)\mathrm{us}(s)$, and takes $M_0/\mathrm{us}(s)$ runs on average. So the expected time is at most $T'(1+M_0Q')$.

Forks with $`\mathrm{ev}(s)<\delta\,\mathrm{us}(s)`$ contribute at most $`\delta p_{\Phi}`$ to $\Pr[\mathrm{Ev}]$. Suppose that at every other fork the loop solves a problem of work factor $W$ with probability at least $\pi_0$. Then those forks contribute at most $T'(1+M_0Q')/(\pi_0W)$.

(a) The main line gives one preimage. Any $K$ preimages miss useful continuations of probability at least $\mathrm{ev}(s)$, so until we hold $K+1$, each useful sample is new with probability at least $\delta$, whatever came before. Take $M_0=\lceil 1.5K/\delta\rceil$. The loop fails with at most the probability that $M_0$ independent trials of bias $\delta$ have fewer than $K$ successes. By Chernoff's bound this is at most $`1.5^{K-1}(1-\delta/3)^{M_0}\le 1.5^{K-1}e^{-K/2}<0.15`$, so $\pi_0=0.85$. Finally, $1+M_0Q'\le(1.5K+2)Q'/\delta\le 0.85\cdot 2KQ'/\delta$.

(b) Apply Lemma 8(b) to the useful samples, with $\pi_0=1/2$ and $M_0\le(m_0-3)/\delta+2$. ∎

Lean proves Lemma 9, with Lemma 8(a) summed over the cells (`Fork.fork_deviation`, `Fork.two_run`). It proves Lemma 10(a) in terms of the loop's probability of success (`Fork.digest_many`), and [separately](../../lean/shared/rerun-probability/) that the loops take at most $M_0Q'$ reruns on average (`total_cost`).

### Proof of Theorem E1

*The tables.* At a fork $s$, call the $K$ heaviest preimages $`(\mathrm{rt}_1,\nu_1)`$ of $d_1$ among the useful continuations *allowed*. For each allowed root, build a table from the top of the tree down. Each node is a cell. A useful continuation reaches it if it has an allowed preimage with this root, opens the node, and agrees with the table above the node. Its value is the node's preimage, or at a leaf the pair (column, salt), and the table takes the heaviest value. Columns that are never reached are zero. This defines an oracle $`\pi(s,\mathrm{rt}_1)`$, which depends only on the fork and the root. In mode N, do the same at $s'$ for $K_2$ preimages of $d_2$ and for tree 2, which gives $`\pi_2(s',\mathrm{rt}_2)`$.

We now remove events from $\Phi$ until nothing is left. A run's data are read from $`\mathcal{D}^{*}`$, at the named part's slot.

*Trapdoor, digests and trees.* The event Im costs $2^{-256}$. A preimage that is not allowed is covered by Lemma 10(a), or for $K=1$ by Lemma 9 with one cell. A deviation in a tree is covered by Lemma 9 or 10(b). Indeed two runs that reach a cell have the same hash value there, so a clash is a collision.

*A lucky first challenge.* Given $s$, the challenge $\rho_1$ is uniform. So the event that it lies in $`\mathrm{Bad}_1(\mathrm{cl},x,\pi(s,\mathrm{rt}_1))`$ for an allowed root costs at most $Q'Ke_1$.

*Lucky positions.* Call a message *far* if $`|S(\mathrm{msg})|<A`$ against $`\pi(s,\mathrm{rt}_1)`$. In each mode we find a few candidates for the message that are fixed before $J$ is drawn, and remove the event that a far one has $J\subseteq S(\mathrm{msg})$.

- In mode 1, take an S2 query. The candidates come from the segments of $`\mathcal{D}_1^{*}`$ whose $\rho_1$ is the answer at exactly one earlier fork $s$ of this geometry, and whose preimage is allowed there. Counting the zero bits, the event has probability at most $n_s2^{-b_0-\lceil\log_2 n_s\rceil}e_2$ per query.
- In mode N, take a fork $s'$, which extends the fork $s$ of its $q_1$. For each allowed preimage of $d_2$ whose $`\mathrm{rt}_1`$ is an allowed root at $s$, the candidates are the at most $L_2$ messages whose encoding has $A_2$ agreements with $\pi_2$. This costs at most $Q'K_2L_2e_2$. We must also tie the segment's message to $\pi_2$. At an S2 query, a segment's $(\rho_1,d_2)$ identifies its $s'$. Remove the event that some segment with an allowed preimage has fewer than $A_2$ agreements between $`\mathrm{Enc}_2(\mathrm{msg})`$ and $\pi_2$, and yet agrees at all $t_2$ positions. Lemma 2(b) bounds it, with the zero bits counted as in mode 1.
- In mode Q, take a fresh $q_2=(q_1,q_S,i,\nu_2)$ whose $q_1$ gave a fork $s$ and an answer $\rho_1$. Read $\varphi_1$ by the walk from $q_S$, in the log before the answer to $q_S$. The candidates come from segment $i$ of each of the at most $L^{(1)}$ members of its list, if the preimage there is allowed at $s$. Counting the zero bits, the event has probability at most $2^{-b}L^{(1)}e_2$ per query.

*Clean runs.* Call a run *clean* if it is in $\Phi$ and in none of these events. By induction from the root, it reaches every node that it opens, and agrees with the table there. Its record is the one that Verify derived and its label is its class, so $`\mathcal{R}_S`$ gives (C0), and $J\subseteq S(\mathrm{msg})$ against $`\pi(s,\mathrm{rt}_1)`$. Its message is one of the candidates. In mode Q this holds because $`\mathcal{D}_1^{*}`$ is in the list of the word read above (Lemma 7), and Verify drew $J$ from the $q_2$ that names this block proof's $q_S$ and this slot's segment. So the message is not far, and Theorem B1 gives a satisfying tuple $\mathcal{T}$.

*The key.* We hold one last vote. The cells are the at most $KL$ pairs $`(\mathrm{rt}_1,\mathcal{T})`$. Fix an order on each list. A clean run reaches the cell of its root and of the first $\mathcal{T}$ that Theorem B1 gives for its message, and its value is the conjugacy class of $r$ over $\mathbb{K}$. A class has 8 elements, so the runs that have the heaviest value cost at most $Q'KL\cdot 8/2^{127}$.

All other clean runs deviate. A clash is a pair of clean runs at the same cell, with $r$ and $r'$ not conjugate. Lemma 3 gives $z$ from their two messages. The array $`v_{\mathcal{T}}`$ is the message's $v$, which has the format by (C0). Since Im fails, FC(i) gives $`\mathrm{Ok}(x,v_{\mathcal{T}},z)`$. But the first run holds a refutation of $`(x,v_{\mathcal{T}})`$, so Lemma 4 gives a collision of $\mathsf{W}$. Apply Lemma 9.

*The sum.* Write each use of Lemma 10 as $`\delta_ip_{\Phi}+c_i/\delta_i`$, choose $\delta_i=\sqrt{c_i/p_0}$, and let rest be the sum of the other terms. Then $B(p_0)=\mathrm{rest}+\sum(\delta_ip_0+c_i/\delta_i)$. If $`B(p_0)<p_0`$, then $`\sum\delta_i<1`$ and

```math
p_{\Phi}\Big(1-\sum\delta_i\Big)\le\mathrm{rest}+\sum c_i/\delta_i<p_0\Big(1-\sum\delta_i\Big).
```

So $`p_{\Phi}<p_0`$, and substituting this back gives $`p_{\Phi}\le B(p_0)`$. That covers $p_0=1$ too, unless $B(1)\ge 1$, when there is nothing to prove. ∎

## F. Privacy of wallet proofs and registrations

What does a wallet give away, beyond its statements? A block proof is computed from the uploads, so it is enough to protect the wallet from the aggregator. We first show that a wallet proof hides which assignment it was made from. It might then as well have been made with the simulation trapdoor, and once it is, we can replace its ciphertext by random bits.

### The proof hides the assignment

Theorem B2 takes care of the message and the opened columns. The other columns show only through their leaves. A salt is 256 bits longer than a leaf, and for a random $\mathsf{S}$ this makes the leaf's distribution nearly independent of the column, whatever the hash.

**Lemma 11 (a leaf hides its column).** Let $h$ be any function with $\sigma$ output bits, let $\upsilon$ be any string, and let $s$ be uniform among the $`n_{*}=2^{\sigma+256}-1`$ nonzero salts. Let $`\mathcal{L}_{\mathsf{S}}`$ be the distribution of $h(\upsilon+\mathsf{S}s,s)$, and $\mathcal{L}$ that of $h(\upsilon',s)$ for a uniform $\upsilon'$. Over a uniform matrix $\mathsf{S}$, the mean relative entropy of $`\mathcal{L}_{\mathsf{S}}`$ to $\mathcal{L}$ is at most $`2^{\sigma}/n_{*}`$ nats.

*Proof.* Distinct nonzero $s$ and $s'$ are linearly independent over $GF(2)$, so $\mathsf{S}s$ and $\mathsf{S}s'$ are independent and uniform. For each output $o$, the probability $`\mathcal{L}_{\mathsf{S}}(o)`$ is therefore an average of $`n_{*}`$ pairwise independent indicators. It has mean $\mathcal{L}(o)$, and variance at most $`\mathcal{L}(o)/n_{*}`$. So $`\chi^2=\sum_o(\mathcal{L}_{\mathsf{S}}(o)-\mathcal{L}(o))^2/\mathcal{L}(o)`$ has mean at most $`2^{\sigma}/n_{*}`$, and the relative entropy is at most $\ln(1+\chi^2)\le\chi^2$. ∎

The proof needs only pairwise independence. One Toeplitz matrix does not give this, but two do, and our prototype uses them. Read vectors as polynomials over $GF(2)$, and define $\mathsf{S}$ by $\langle\alpha,\mathsf{S}s\rangle=\langle\alpha s,\tau_1\rangle+\langle\alpha s^2,\tau_2\rangle$, for uniform keys $\tau_1,\tau_2$. A linear dependency needs $\alpha s=\alpha's'$ and $\alpha s^2=\alpha's'^2$, so $\alpha s(s+s')=0$ and $\alpha=\alpha'=0$.

**Theorem F1 (witness indistinguishability).** Let $H$ and $G$ be arbitrary fixed functions, except that $\mathsf{S}$ is uniform. An unbounded adversary adaptively submits $N'$ instances $(x,v)$ of one geometry, each with two satisfying assignments. It receives wallet proofs made with true randomness, either all from the first assignments or all from the second, and adaptively picks at most $t'$ positions in each. Its advantage in telling which is at most

```math
\varepsilon_{\mathrm{wi}}=\sqrt{2N'n2^{\sigma}/n_{*}}.
```

If it may choose among several geometries, replace $`n2^{\sigma}/n_{*}`$ by the sum of these values over the geometries.

*Proof.* Give the adversary all the leaves of tree 1. We compare each case with an ideal world, in which the leaves are drawn from $\mathcal{L}$. In both worlds, draw an opened salt from its distribution given $\mathsf{S}$, the column and the leaf, or uniformly if no salt fits. This is exact in the real world, so the worlds differ only in how the leaves are drawn.

To bound the relative entropy between the worlds, include in both the prover's randomness other than the salts, which can only raise it. Take one wallet proof, and condition on $\mathsf{S}$ and on everything before it. Its columns have the same distribution in both worlds. Given the columns, the leaves are independent, so the relative entropy is a sum of $n$ terms, each depending on the distribution of one column alone. That column is uniform (Theorem B2), whichever assignment the adversary chose. So each term is a function of $\mathsf{S}$ that the geometry fixes, and Lemma 11 bounds its mean. If the adversary chooses the geometry after seeing $\mathsf{S}$, we bound the term by the sum of these functions. The chain rule over the $N'$ proofs gives $`N'n2^{\sigma}/n_{*}`$ in all. By Pinsker's inequality, the distance between the worlds is at most $`\varepsilon_{\mathrm{wi}}/2`$.

In the ideal world, the roots, the nonces and $\rho_1$ do not depend on the prover's randomness. The probability of a transcript is a product of the adversary's choices, the salts' probabilities, and the distribution of Theorem B2 at the points that the transcript names. None of these depends on the assignment. Tree 2, $d_2$, $\nu_2$ and the block proofs are functions of this view. Add the two distances. ∎

### A wallet's keys and randomness

A wallet must avoid three mistakes. Answering two challenges on one $\pi$ almost always reveals $z$, by Lemma 3. Opening more than $t'$ points goes beyond Theorem B2. And opening one registration's seed tree for two sets $I\ne I'$ reveals a pad, and with it the era key. The rules below prevent all three, without keeping any state between requests.

From its seed the wallet derives a 256-bit *encryption seed* es, which we take to be uniform and independent of its other keys. It hashes es under two of Section C's domain bytes, those named seed and coin. Its key for era $j$ is $`H_{256}(\mathrm{seed},\mathrm{es},\mathrm{id},j)`$, so a restored wallet can recompute its entry and find it on chain.

For each request the wallet draws a fresh uniform nonce of 256 bits. A request is for one part, except that an activation with app equal to 0 and its flagged parts are made together. Those flagged parts share the nonce, so the wallet refuses unless their statements are distinct. Otherwise two of them could get the same randomness.

Call the values that Section C has the wallet derive from its secrets, such as an entry or a registration's evidence, the *encryption fields*. The wallet reads all its remaining secrets from the output stream $H(\mathrm{coin},\mathrm{es},\mathrm{id},\text{label},\text{input},\text{nonce})$. The label names the secret, and the inputs are these.

| Secret | Input |
| --- | --- |
| The era key of an activation with app equal to 0 | The transaction, without its stubs and encryption fields |
| A registration's salt and root seed | The era and the era key |
| The nonce $u_0$ | The era key in use, and $(\mathrm{cl},x,w,\mathrm{path})$ |
| Tails, masks, top coefficients and the columns' salts | The era key in use, $(\mathrm{cl},x,v)$, and the whole assignment, computed by a fixed rule |

The wallet always takes the least $\nu$, $\nu_1$ and $\nu_2$, even when it grinds in parallel. It skips a salt that comes out zero, and reads the next. If its entry occurs more than once under a root, it takes the path to the first occurrence. In modes 1 and Q it keeps $\pi$ and its count of sessions in memory, and discards them together.

### Simulation

In the *simulation game*, an adversary drives honest wallets, with $U$ registrations and $N'$ wallet proofs in all. The keys that they create, by activation or by renewal, belong to at most $`j_{*}`$ eras, which are fixed before the run. It asks for activations, for renewals, and for ordinary parts on pairs $`(x,w)\in\mathcal{R}_{\mathrm{cl}}`$, in any order and with repeats. The root in a request must contain the wallet's entry for the anchor's era, which the wallet must already have created. The exception is a request for an activation with app equal to 0 and its flagged parts, with distinct statements, where the wallet fills in the root. The adversary acts as the aggregator, for at most three sessions per wallet proof. Since wallets keep no state between requests, the game covers those that are lost, restored or cloned between requests.

Before the run, the adversary also names some triples (wallet, era, $e$) with $e\le 126$, and receives these *disclosed* keys $s_e$, which come from the era keys derived under the name seed. It tries to tell the real wallets from a simulator, which chooses the disclosed keys, may program $G$, and sees only the following:

- the classes, and the statements without their encryption fields;
- which activations and renewals create the same entry;
- the wallet behind each activation or renewal whose new entry holds a disclosed key;
- the wallet, the witness and the registry path of each part under a disclosed key.

We assume that $H$ is pseudorandom in two senses. Let $`\varepsilon_{\mathrm{prg}}`$ be the advantage against $\mathsf{W}(\mathrm{td},\cdot)$ as a generator. Let $`\varepsilon_{\mathrm{prf}}`$ be the multi-user advantage against $H$ keyed by uniform 256-bit strings, with classical queries to the keyed functions. A query names the domain byte, the output length, and the strings that go before and after the key, so one game covers all the uses of a key in Section C. Both advantages are for distinguishers that run the whole simulation game, with $G$ simulated. If the adversary queries $G$ in superposition, they are quantum, and must simulate $G$ in superposition.

That simulation has a price. A $2Q$-wise independent function does it perfectly, as [Zhandry](https://eprint.iacr.org/2012/076) shows, but as a random polynomial it takes [about $4Q^2$ multiplications](../quantum-proofs/quantum-oracle-kit.md#k6-reductions). Count one as a call of $H$. From $Q=2^{57}$ on, this exceeds the roughly $2^{114.5}$ calls of a quantum search for one of $2^{27}$ keys whose outputs are shown, so no useful bound on $`\varepsilon_{\mathrm{prf}}`$ holds for that time. The cost is linear in $Q$ if the distinguishers keep $G$ in the store of Lemma 17 at unit cost, as Section G assumes, or if they have a random oracle of their own, as [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) observe. We take the quantum advantages for such distinguishers, as hypotheses separate from TurboSHAKE's claim.

**Theorem F2 (simulation).** Assume FC, and let all parties together make $Q$ queries to $G$.

(a) The adversary's advantage is at most

```math
\varepsilon_{\mathrm{prg}}+\varepsilon_{\mathrm{wi}}+(2+3j_{*})\varepsilon_{\mathrm{prf}}+(U^2+2N'^2)2^{-257}+\varepsilon_G.
```

Here $`\varepsilon_{\mathrm{wi}}`$ is taken over all geometries in use. For classical queries to $G$, $\varepsilon_G=(U+1)Q2^{-256}$. For quantum queries, $\varepsilon_G=1.5U\sqrt{Q2^{-256}}+4(Q+1)2^{-128}$.

(b) If all wallet proofs are in mode N, the same bound holds when the adversary chooses the requests' nonces. The simulator must then also be told which wallet proofs and registrations repeat an earlier input.

*Proof.* (a) *Step 0: true randomness.* The seeds es are used only as keys of $H$. Replace these keyed functions by random ones, and exclude equal nonces. Parts that share a request have distinct statements, and so distinct inputs. Now the era keys and all the wallets' randomness are uniform and independent. Set $`\mathrm{crs}=\mathsf{W}(\mathrm{td},z^{*})`$ before the run, for a uniform $`z^{*}`$.

*Step 1: prove with the trapdoor.* Make every wallet proof from $`z^{*}`$, by FC(ii), for the same $(x,v)$. Theorem F1 applies.

*Step 2: fix the registrations in advance.* For each registration, draw $d$ first, and program $G$ to return it on the input with tag D. Fix $G$ on the other tags. The input contains the fresh salt, so each of its values has probability at most $2^{-256}$. Classically, it was queried before with probability at most $Q2^{-256}$, for each of the $U$ registrations. For quantum queries, use the reprogramming bound of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) (Theorem 1). Now the salts, seeds, $d$, $\nu$ and $I$ can all be drawn before the run, with $I$ independent of the seeds. Exclude equal salts.

*Step 3: hide the unopened secrets.* The *hidden* inputs of $G$ are those of the seed tree above $I$, and those with tag L at the indices in $I$. Draw a uniform function $G'$ and, independently, the root seeds and the wallets' answers at the hidden inputs. The function that gives these answers there, and agrees with $G'$ elsewhere, is distributed as $G$. Now give the adversary $G'$ in its place. Both games keep the answers $d$ at the inputs programmed in Step 2, which the published evidence determines. Condition on the salts and the sets $I$. In the new game the hidden seeds are uniform, and independent of $G'$ and of all that the wallets output. An input names one salt and one node, so it is hidden with probability at most $2^{-256}$. Classically the two games agree until a hidden input is queried, which costs $Q2^{-256}$. For quantum queries the step costs $2\sqrt{(Q+1)4Q2^{-256}}$, by Theorem 1 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) with their Corollary 1 applied in the new game.

*Step 4: random ciphertexts.* Exclude equal values of $u_0$, and replace keyed outputs by uniform strings, one layer of keys at a time. Start with the hidden $`s'_i`$. An era key that no activation or renewal creates serves only for disclosed keys, and joins the first era. Then, era by era, take the era keys, the keys $s_e$ that are not disclosed, and the keys $\mathsf{k}$ under these. When its turn comes, a key is uniform, and appears elsewhere only under uniform pads. For an era key these are the independent pads of its registrations, and those of its renewals, whose key $`s_{127}`$ belongs to the era before and is never disclosed.

At the end the disclosed keys are uniform. The simulator draws them, and encrypts under them as the wallet would. Every other $v$ is uniform, subject to its format. Each entry is the root of a tree over uniform values and the $a_e$ of disclosed keys. No other witness is used.

(b) After Step 0, different inputs give independent outputs. In place of equal nonces, exclude equal values among the independent era keys that activations and renewals create, of which there are at most $N'$. Every input but the first in the table contains an era key, and that key, the nonce and the request fix the rest of it. So the requests determine which inputs repeat.

A repeated registration input gives the same salt, $d$, least $\nu$, evidence and $v$, and we count it as one registration. The simulator draws one $v$ for it, and uses this in every activation on that registration. A wallet proof's input is its wallet, era key, class, $x$, $w$, path and nonce. If that repeats, then so do $u_0$, $v$, the assignment and the randomness. In mode N these determine the whole proof, so the simulator repeats its answer. Any other wallet proof has new inputs for its $u_0$, if it has one, and for its randomness, because the nonce enters both, and $v$ and the assignment determine $w$ and the path. Run Steps 1 to 4 on the distinct wallet proofs. ∎

### What stays exposed

**Stolen keys.** Every upload holds the whole witness, under a 256-bit key. Whoever has recorded a wallet's uploads can open one epoch's with $s_e$. An era key opens its whole era, and either it or $`s_{127}`$ opens all later eras through recorded renewals. The seed es opens every era, so there is no forward secrecy against theft of the seed. Theorem F2 covers only epoch keys named in advance.

**Delegation.** A delegated prover can use its own registered key, whose theft then opens the recorded uploads of all its clients. Or it can be given the wallet's $s_e$ and path, and then it learns the wallet's entry and can open that epoch's uploads.

**Guessing among many keys.** A ciphertext's tag and pad are salted by $u_0$, and a registration's secrets by its salt. Era keys and es have no salt, so one guess, at about $2^8$ hash calls, can be tested against all the entries of an era. For an ideal $H$ and $2^{27}$ entries, $t$ calls find one of our keys with probability about $t2^{-237}$, and generic quantum search takes about $2^{122}$ calls. Activations with app equal to 0 add further targets.

The game behind $`\varepsilon_{\mathrm{prf}}`$ shows keyed outputs directly, so for $2^{27}$ keys each layer of Theorem F2 costs about $t2^{-229}$. A layer of epoch keys has up to 128 times as many keys as the era has era keys, and a layer of one-time keys has up to one for each wallet proof. But $e$ or $u_0$ enters each input, so one call still tests at most $2^{27}$ of them. If $H$ is queried in superposition, the bound of Step 3 gives $4(t+1)2^{-114.5}$ for each layer. Ten eras, or about twelve years, make 32 layers. With at most $2^{27}$ seeds in all and $2^{27}$ era keys in each era, they [cost](../../code/recursion/registered-escrow-leaves/margins.out) at most about $t2^{-224}$ classically and $(t+1)2^{-107.5}$ quantumly, which is $2^{-43.5}$ at $t=2^{64}$.

**Live sessions.** Part (b) fails in modes 1 and Q. Cloning or rolling back a wallet with a live session resets its count of sessions, and so does repeating a nonce.

**What the chain shows.** Activations, renewals, flags, classes and modes are all visible, and so are the labels of slots under a cut. Two clones that activate or renew at the same time publish the same entry.

The game leaves out how a wallet fetches its registry path. Privacy of the whole ledger would also need its integrity to hold online, while the game is still running, and we leave that open.

## G. Quantum tools

A quantum attacker queries $G$ in superposition, so there is no log to read. Its state cannot be copied, so there is no fork to return to. This section builds replacements, which Section H assembles. A compressed oracle takes the place of the log, and a test on the run's final state takes the place of the fork. A repair procedure then lets us measure that one state many times.

Letters defined in Sections G and H are local to them. We identify a predicate on basis states with its diagonal projector, and call the squared norm of a vector its *weight*. Measurements and random choices are purified unless we say otherwise.

### Compressed oracles

Give each input $\xi$, with answer set $Y$, a *cell* $\mathbb{C}^Y$ that starts in the uniform superposition $|+\rangle$. A query is a unitary $O$, controlled on the input register and on the value of that input's cell. Now add a basis vector $|\bot\rangle$, meaning "not asked", on which $O$ does nothing. Let $`C=1-zz^{*}`$ for $z=|+\rangle-|\bot\rangle$. This reflection swaps $|+\rangle$ and $|\bot\rangle$. In the *compressed picture* of [Zhandry](https://eprint.iacr.org/2018/276), every cell starts in $|\bot\rangle$, and a query acts as $COC$ on its cell. The basis states of the cells are then databases, and the other registers have the same state as before.

A property with small flip fractions is hard to bring about here too, as [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) show. We need the following form.

**Lemma 12 (compressed queries).** (a) Let $\Xi$ project a cell on a set of answers of density $I$. Then $`O'=\Xi\,COC\,\Xi+(1-\Xi)COC(1-\Xi)`$ is a contraction, and $\Vert COC-O'\Vert\le\sqrt{8I}$. The same holds for the inverse query.

(b) Let $\mathcal{P}$ be false on the empty database, with flip fraction at most $I_j$ at fewer than $j$ entries. After $q$ queries, it holds with probability at most $`(\sum_{j\le q}\sqrt{8I_j})^2`$.

(c) Let $q'$ of the queries be classical, with their records kept to the end, and let $|Y|\ge 2^{\sigma}$. The database contains all of them, with their answers, except with probability $2q'2^{-\sigma}$.

*Proof.* (a) The query $O$ commutes with $\Xi$, and $`\Vert\Xi zz^{*}\Vert\le\sqrt{2I}`$. So the corner

```math
\Xi\,COC(1-\Xi)=-O\,\Xi zz^{*}(1-\Xi)-\Xi zz^{*}OC(1-\Xi)
```

has norm at most $2\sqrt{2I}$. The other corner is the adjoint of this expression for $`O^{*}`$, and the two have orthogonal ranges and supports.

(b) A query is a direct sum over the input and the database elsewhere. On each summand $\mathcal{P}$ is $\Xi$ or $1-\Xi$, for the set of answers that flip it. So query $j$ adds at most $\sqrt{8I_j}$ to the norm on $\mathcal{P}$.

(c) Queries use a cell only as a control. So given the recorded answer $y$, the cell is $C|y\rangle$, in product with the rest, and $\langle y|C|y\rangle^2\ge 1-2/|Y|$. ∎

### Collapsing

We will want to measure preimages of $H$ that the attacker holds in superposition. A hash is *collapsing*, in the sense of [Unruh](https://eprint.iacr.org/2015/361), if this goes unnoticed. In the game, an algorithm outputs a classical digest $d$ and a register supported on preimages of $d$. It gets the register back, measured or not, and outputs a bit. Let $`c_{\sigma}(t)`$ bound the difference between its two probabilities of 1, for $`H_{\sigma}`$ and total time $t$. Let $`a_{\sigma}^q(t)`$ bound the probability that a quantum algorithm of time $t$ finds a collision.

The unit of time is one hash call or simulated query. Other gates are converted at the gate count of one call, and quantum random-access memory is allowed. Section H takes bounds on $`c_{\sigma}`$ and $`a_{\sigma}^q`$ as hypotheses, separate from TurboSHAKE's claim. For an ideal function we can prove such bounds.

**Lemma 13 (an ideal function).** Replace $`H_{\sigma}`$ by a quantum random oracle, and put $\varpi=2^{-\sigma}$. (The output bits beyond the first $\sigma$ form an independent oracle, which we may fix in advance.) Then

```math
c_{\sigma}(t)\le 4(t+2)^3\varpi+12(t+1)\sqrt{\varpi},\qquad a_{\sigma}^q(t)\le 4(t+3)^3\varpi+4\varpi.
```

*Proof.* Having a collision has flip fraction at most $j\varpi$. By Lemma 12(b), its amplitude after $t$ queries is at most $\frac{2}{3}\sqrt{8\varpi}(t+1)^{3/2}$. With Lemma 12(c), this gives the second bound.

In the collapsing game, the submitted register is supported on preimages of $d$. So in the branch where it holds $x$, the cell of $x$ is $|d\rangle$ before compression, and $C|d\rangle$ after. Replace it by $|d\rangle$ in every branch, which moves the state by $\sqrt{2\varpi}$. Replace each later query, at any input, by $O'$ with $\Xi=|d\rangle\langle d|$. Each of the two experiments moves by at most $(t+1)\sqrt{8\varpi}$ in norm, and twice that in probability. The new experiments never change the set of entries with answer $d$, so the output weights add over that set. If it has one element, the measurement does nothing. The other sets have weight at most $(\frac{2}{3}\sqrt{8\varpi}(t+1)^{3/2}+\sqrt{2\varpi})^2\le 4(t+2)^3\varpi$. ∎

### Forking on one state

A classical fork is a moment when the challenge is still undrawn. We can look for such a moment in a quantum run too. Run the attacker backward to a random time, and test whether the challenge's cell is still in uniform superposition. Running backward never changes a cell's value, so a state whose challenge lies in a fixed rare set seldom passes. We will show that the state of a successful attacker passes often enough to be told apart from these.

Let $`\mathcal{A}'=U_{\Delta}O\cdots U_1OU_0`$ be a unitary circuit with final state $\phi$. It makes $q$ queries of the kinds $q_1$ and $q_2$, in $\Delta$ parallel layers. The cell $`\mathsf{H}_y`$ of such an input $y$ stays uncompressed, and serves only as a control. Let $\Pi$ be a predicate on the registers and these cells, which stands for success. It must imply that the registers name two inputs $y_1$ and $y_2$, one for each round, that $y_2$ contains $y_1$, and that both cells have their $b$ zero bits. Let $\Pi_y$ add that $y$ is one of the two. Its tag tells which round an input $y$ belongs to.

For an operator $X$, let $X^{(i)}$ run $\mathcal{A}'$ backward to just after $U_i$, apply $X$, and run it forward again. On the cell $`\mathsf{H}_y`$, let $P_y=|+\rangle\langle+|$, and let $`P'_y`$ project on the uniform superposition of the answers that have their zero bits. Our basic test has the accepting operator

```math
M_y=\frac{1}{\Delta+1}\sum_{i=0}^{\Delta}\Pi_y\,(P'_y)^{(i)}\,\Pi_y.
```

**Lemma 14 (small eigenvalues are rare).** Put $C_0=4(\Delta+1)(q+2)2^{-b}$. The weights of $\Pi_y\phi$ on the eigenvalues of $M_y$ up to $\lambda$, summed over $y$, come to at most $C_0\lambda$.

*Proof.* Fix $y$, and let $\psi$ be this component of $\Pi_y\phi$. For $`i<\Delta`$, let $X_i$ say that some query of layer $i+1$ is at $y$, and let $`X_{\Delta}`$ say that the output names $y$. The cell starts uniform, so

```math
\phi=P^{(0)}\phi=P^{(\Delta)}\phi+\sum_{i<\Delta}\big(P^{(i)}-P^{(i+1)}\big)\phi.
```

Outside $X_i$ the layer does not touch $`\mathsf{H}_y`$, so $P^{(i)}-P^{(i+1)}=(P^{(i)}-P^{(i+1)})X_i^{(i)}$. Also $`\psi=X_{\Delta}\psi`$, and $`X_{\Delta}`$ commutes with $P$. With $m_y=\sum_i\Vert X_i^{(i)}\phi\Vert^2$, Cauchy–Schwarz gives $\Vert\psi\Vert^2=\langle\psi|\phi\rangle\le 2(m_y\sum_i\Vert P^{(i)}\psi\Vert^2)^{1/2}$.

The projector $V$ on the zero bits commutes with $\mathcal{A}'$, and satisfies $VPV=2^{-b}P'$ and $\psi=V\psi$. So $\sum_i\Vert P^{(i)}\psi\Vert^2\le(\Delta+1)2^{-b}\lambda\Vert\psi\Vert^2$, and hence $\Vert\psi\Vert^2\le 4(\Delta+1)2^{-b}\lambda m_y$. Finally, $\sum_ym_y\le q+2$. ∎

Since $C_0$ is large, the eigenvalues may still be tiny, and we amplify them. Any two projectors split the space into invariant *Jordan blocks*, of dimension at most 2. A block's *overlap* is the probability that its vector in the first projector passes the second.

**Fact Y (fixed-point search; [Yoder, Low and Chuang](https://arxiv.org/abs/1409.3305)).** Take two projectors, an odd $\ell$ and $a_0>0$. There is a sequence of $(\ell-1)/2$ pairs of phase shifts about the projectors, after which a vector of the first, in a Jordan block of overlap $\lambda$, passes the second with probability

```math
\mathrm{acc}(\lambda)=1-\beta_0\mathrm{T}_{\ell}\big(\cosh(a_0/\ell)\sqrt{1-\lambda}\big)^2.
```

Here $`\mathrm{T}_{\ell}`$ is the Chebyshev polynomial, and $\beta_0=\cosh^{-2}a_0$.

We take $a_0=3.1$ and $\ell\ge 101$. Our first projector is $\Pi_y$ with a uniform index register, and our second is $`\sum_i|i\rangle\langle i|\otimes(P'_y)^{(i)}`$, so the overlaps are the eigenvalues of $M_y$. The amplified test accepts with probability over 99% once $\lambda\ge 10/\ell^2$. To shift a phase about the second projector, run $\mathcal{A}'$ backward to its start, act on $`\mathsf{H}_y`$ at time $i$ under the control of the index, and run it forward again. The final measurement needs only the backward run, so a test makes $\ell$ passes through $\mathcal{A}'$ or its inverse.

The test for round $j$ copies $y_j$, and runs the amplified test there. Its accepting operator is $T_j=\bigoplus_y\mathrm{acc}(M_y)$, over the inputs $y$ of that round. We will also need to hold the prover's messages fixed. Let them be in registers $\mu_1$ and $\mu_2$, with $\mu_2$ containing $\mu_1$. A test that copies $\mu_j$ as well has the accepting operator $`\tilde{T}_j=\sum_{\mu}\Pi_{\mu}T_j\Pi_{\mu}`$, where $`\Pi_{\mu}`$ says that $\mu_j=\mu$. The failure operators are $F_j=\Pi-T_j$ and $`\tilde{F}_j=\Pi-\tilde{T}_j`$.

Put $`p_{\Pi}=\Vert\Pi\phi\Vert^2`$, and let $`\phi_1=\Pi\phi/\sqrt{p_{\Pi}}`$ be the state of a successful run. Part (b) of the next lemma says that, for large enough $\ell$, this state rarely fails. Part (d) says that a state that rarely fails has little weight on very rare challenges.

**Lemma 15 (the two tests).** Put $`\vartheta=0.322\,\ell^2`$.

(a) We have $\mathrm{acc}(\lambda)\le\vartheta\lambda$.

(b) If $`\ell^2\ge 32C_0/p_{\Pi}`$, then $`\langle F_1+F_2\rangle_{\phi_1}\le 0.0961`$.

(c) The operator $`\tilde{F}_1`$ is block diagonal in $(y_1,\mu_1)$, and $`\tilde{F}_2`$ in $`(y_2,\mu_2,\mathsf{H}_{y_1})`$.

(d) Let $S_j\le\Pi$ say that $`\mathsf{H}_{y_j}`$ lies in a set of density $e_j$ among the answers with zero bits, where the set is fixed by the block of $`\tilde{F}_j`$. Then every $\psi$ in the range of $\Pi$ has

```math
\Vert S_j\psi\Vert\le\langle\psi|\tilde{F}_j|\psi\rangle^{1/2}+\sqrt{\vartheta e_j}\,\Vert\psi\Vert.
```

*Proof.* Put $\alpha=a_0/\ell$ and $\varsigma=(1-\lambda)\cosh^2\alpha$.

(a) The polynomial $`\mathrm{T}_{\ell}(\sqrt{\varsigma})^2`$ in $\varsigma$ has all its roots in $[0,1)$, so it is convex for $\varsigma\ge 1$. At $\lambda=0$, the function $1-\mathrm{acc}$ has value 1 and slope $-\ell\tanh a_0/\tanh\alpha\ge-\vartheta$. If $`\varsigma<1`$, then $\lambda>\tanh^2\alpha$, and so $\vartheta\lambda>1$.

(b) For $`\varsigma<1`$ we have $1-\mathrm{acc}\le\beta_0$. For $\varsigma=\cosh^2\alpha'$ we have $1-\mathrm{acc}=\beta_0+\beta_0\sinh^2(\ell\alpha')$. The derivative of $\sinh^2\sqrt{x}$ on $[0,\alpha^2]$ is at most $\cosh^2\alpha$, so $\lambda\cosh^2\alpha=\sinh^2\alpha-\sinh^2\alpha'\le(\alpha^2-\alpha'^2)\cosh^2\alpha$. Hence $1-\mathrm{acc}\le\beta_0+f$, for the decreasing function $`f(\lambda)=\beta_0\sinh^2\sqrt{(a_0^2-\ell^2\lambda)_{+}}`$. The spectral weights of the two rounds total 2. By Lemma 14 and integration by parts, the sum is at most $`2\beta_0+(C_0/p_{\Pi})\int f`$. We compute $`\beta_0<0.00809`$ and $`\ell^2\int f<2.553`$.

(c) The operator $M_y$ commutes with the value of any other cell, $y_2$ fixes $y_1$, and the sum over $\mu$ adds the blocks in $\mu_j$.

(d) We have $\Vert S\psi\Vert^2=\langle S\psi|\tilde{F}\psi\rangle+\langle\tilde{T}S\psi|\psi\rangle$. The first term is at most $\Vert S\psi\Vert\langle\psi|\tilde{F}|\psi\rangle^{1/2}$, as $\tilde{F}^2\le\tilde{F}$. The second is at most $\Vert S\tilde{T}S\Vert^{1/2}\Vert S\psi\Vert\Vert\psi\Vert$, as $\tilde{T}^2\le\tilde{T}$. On one block, let $\Xi$ project the cell on the set. It commutes with $\mathcal{A}'$ and $\Pi$, so $`\Xi\,\mathrm{acc}(M)\Xi\le\vartheta\,\Xi M\Xi`$ has norm at most $\vartheta\Vert\Xi P'\Xi\Vert=\vartheta e_j$. ∎

### Repairing the state

Unlike the classical reduction, that of Section H does read the wallet's oracle $\pi$. It takes the columns out of this one state, one at a time, with a budget of about two tries for each. Every try disturbs the state, which may then fail the tests. We repair it by amplifying the component that still passes them. Our filter for that component is a polynomial, which has no sharp edge. So each repair may leave the state a little worse, and we allow for this in advance.

Fix $(y_1,\mu_1)$, and let $\Pi'$ be $\Pi$ with these values. We measure failure by an angle $\Theta$, defined through

```math
\mathsf{G}=\Pi'(\tilde{F}_1+\tilde{F}_2)\Pi'=2\sin^2\Theta.
```

Let the number of columns satisfy $2^{13.7}\le n\le 2^{16}$, and allow $\bar{n}=\lceil 2.13n\rceil$ repairs. Take equally spaced notches $`\Theta_0<\cdots<\Theta_{\bar{n}+1}`$, from $2\sin^2\Theta_0=0.12$ to $`2\sin^2\Theta_{\bar{n}+1}=0.64`$. Filter $i$ will pass most of what lies below $\Theta_i$, and almost nothing above the next notch. Its degree is $`d_f=\lceil 15.7/(\Theta_1-\Theta_0)\rceil<94.53n`$, and its leak is $\delta_f=2^{-76.9}$.

**Fact N1 (the filter).** For $0\le i\le\bar{n}$ there is a real cosine polynomial $g_i$ in $2\Theta$, of degree at most $d_f$, such that $|g_i|\le 1$ for all $\Theta$, $g_i^2\ge 1/1.3$ for $\Theta\le\Theta_i$, and $g_i^2\le\delta_f$ for $`\Theta\ge\Theta_{i+1}`$.

We prove this, and Fact N2 below, at the end of the section.

Let $Z$ say that the ancillas are zero. The test that picks a round $j$ at random, and accepts if $`\tilde{T}_j`$ rejects, has the accepting operator $\sin^2\Theta$ on $Z\Pi'$. The filter $g_i$ is an even polynomial of degree at most $2d_f$ in $\sin\Theta$. So the singular value transformation of [Gilyén, Su, Low and Wiebe](https://arxiv.org/abs/1806.01838) gives a unitary $`U'_i`$ with $`Z\Pi'U'_iZ\Pi'=g_i`$, which uses this test or its inverse $2d_f$ times, and one more ancilla. The projector $`A_i=(U'_i)^{*}Z\Pi'U'_i`$ says that a state passes the filter. An *operation* is a measurement of $A_i$, or a reflection about it.

Suppose that a measurement has had the outcome $\Upsilon\le\Pi'$, and has left a state in $\Upsilon Z$. To *repair* it, we run a Grover search of unknown length for $A_i$.

1. Measure $A_i$.
2. Until it accepts, make trials $k=1,2,\ldots$. In trial $k$, draw $j$ uniformly from $1,\ldots,\lceil 1.3^k\rceil$. Apply $j$ reflections about $\Upsilon Z$, interleaved with $j-1$ about $A_i$, and measure $A_i$.
3. Apply $`U'_i`$, which cancels the last $`(U'_i)^{*}`$.

A repair with $c$ operations costs at most $4d_fc$ tests. In a Jordan block of overlap $\lambda=\sin^2\varphi$, the first measurement accepts with probability $\lambda$, and a trial with probability $\sin^2(2j\varphi)$.

**Fact N2 (the cost in one block).** In a block of overlap $\lambda>0$, we have $\mathbb{E}c\le 0.6+1.4/\sqrt{\lambda}$ and $\mathbb{E}c^2\le 7/\lambda$.

**Lemma 16 (repair).** Let the input of a repair be $\sum_r\alpha_rb_r$, where the $b_r$ are an orthonormal basis of the range of $\Upsilon Z$ and eigenvectors of $\Upsilon g_i^2\Upsilon$, with eigenvalues $\lambda_r$.

(a) The output lies in $Z\Pi'$. The distribution of $c$ is the mixture of those for the overlaps $\lambda_r$, with weights $|\alpha_r|^2$.

(b) Summed over all histories of the loop, the output's weight on $`\Theta\ge\Theta_{i+1}`$ is at most $`\delta_f\,\mathbb{E}[1+4c^2]`$. This also holds if the loop is cut short.

(c) If the input is $\Upsilon\psi$, with $\psi$ supported on $\Theta\le\Theta_i$, then $\sum_r|\alpha_r|^2/\lambda_r\le 1.3\Vert\psi\Vert^2$.

So if we measure a state that lies below $\Theta_i$, and get an outcome of probability $p$, the repair takes at most $0.6+1.6/\sqrt{p}$ operations on average.

*Proof.* (a) We have $\Upsilon ZA_i\Upsilon Z=\Upsilon g_i^2\Upsilon$, so each $b_r$ lies in its own Jordan block, of overlap $\lambda_r$. Also $`U'_iA_ib_r=g_ib_r`$. A successful history therefore outputs $g_i\sum_r\gamma_rb_r/\sqrt{\lambda_r}$, where $|\gamma_r|^2$ is that history's weight in block $r$.

(b) This output has weight at most $\delta_f\sum_r|\gamma_r|^2/\lambda_r$ on $`\Theta\ge\Theta_{i+1}`$. Sum over the histories, using $\sin^2(2j\varphi)\le 4j^2\lambda$.

(c) We can write $\psi=g_i\psi'$ with $\Vert\psi'\Vert^2\le 1.3\Vert\psi\Vert^2$. In particular $\alpha_r=0$ if $\lambda_r=0$. Let $\Sigma$ be the sum in question, and put $\omega=\sum_r\alpha_rb_r/\lambda_r$. Then $\Sigma^2=|\langle g_i\omega|\psi'\rangle|^2\le\Sigma\Vert\psi'\Vert^2$. ∎

### Storing the oracle

A reduction has to keep the database in memory, and look entries up by their digests. If the memory depended on the order of insertion, branches with the same database would no longer interfere. [Bernstein, Jeffery, Lange and Meurer](https://eprint.iacr.org/2013/199) avoid this by keeping a radix tree in uniform superposition over all its layouts. [Bonnetain, Chailloux, Schrottenloher and Shen](https://eprint.iacr.org/2022/676) (Section 5) work out exact operations on it, with the memory allocator that we use. Our *store* follows them, and adds a second index for look-ups.

Let each entry $(\xi,y)$ have a *key* $\mathrm{ky}(\xi,y)$, made of the tag of $\xi$ and a selection of the entry's bits that the tag fixes. Encode answers as nonzero strings, and pad inputs, answers and keys injectively to fixed lengths, of sum below $L$.

**Lemma 17 (the store).** Allow swaps between a register and an addressed word of memory. Allow also an exact rotation $|0\rangle\mapsto\sqrt{i/(i+j)}|0\rangle+\sqrt{j/(i+j)}|1\rangle$, controlled by two words $i,j$. Then there is an isometry $\iota$ from databases of at most $t$ entries to a memory of $O(Lt)$ words of $O(\log_2 Lt)$ bits, which sends the empty database to the zero memory. On its range, the following act exactly, with clean ancillas, in $O(L\log_2 Lt)$ operations on words.

(a) Taking out the cell of an input $\xi$ held in a register, $|\xi,\bot\rangle\iota(\mathrm{db})\mapsto|\xi,\mathrm{db}(\xi)\rangle\iota(\mathrm{db}\setminus\xi)$, and the inverse of this map on its image.

(b) Adding to a register the least entry with a given key, or the next one after a given entry, or $\bot$ if there is none.

*Proof.* *The encoding.* A database gives the set $\Sigma$ of the strings $(0,\xi,y)$ and $(1,\mathrm{ky}(\xi,y),\xi,y)$, padded to $L$ bits. Let $\mathcal{P}$ be the set of their nonempty prefixes, and let $R$ be the least power of two with $R\ge 2Lt$. A *layout* of a prefix-closed set such as $\mathcal{P}$ is an injective map ad from it to the addresses $1,\ldots,R$. The empty string has address $R+1$, and absent strings have address 0.

The memory holds $(\mathrm{ad}(p0),\mathrm{ad}(p1))$ at $\mathrm{ad}(p)$, and zeros at 0 and at unused addresses. It also counts the used addresses in each dyadic interval of $1,\ldots,R$. It determines $\mathcal{P}$ and the layout, so the uniform superpositions $|\mathcal{P}\rangle$ over layouts are orthonormal. Put $\iota(\mathrm{db})=|\mathcal{P}\rangle$.

*Reading.* We can follow addresses into registers, add a function of $\Sigma$ and our inputs to a target, and undo the reads. This leaves $|\mathcal{P}\rangle$ unchanged. To read $\mathrm{db}(\xi)$, go along $(0,\xi)$ and then follow the only child. For (b), go along $(1,\text{key})$ and then prefer child 0. For the next entry, branch at the deepest node past the key where the given entry takes child 0 and child 1 is present.

*Adding a node.* Let $p$ be present, with $\mathrm{ad}(p)$ in a register, and let its child $pb$ be absent. Choose an address bit by bit, rotating by the numbers of unused addresses in the two halves, and undoing each read. This gives the uniform superposition of the unused addresses. Add one to the counters above the address, and swap it into the empty place $b$ at $\mathrm{ad}(p)$. Every layout has $R-|\mathcal{P}|$ unused addresses, so the result is uniform over the layouts of $`\mathcal{P}\cup\{pb\}`$.

*Adding a string.* For $`x\in\{0,1\}^L`$, let $k$ be the greatest length for which $`x_1\cdots x_k\bar{x}_{k+1}`$ is present, or 0 if there is none. It is the same for $\Sigma$ and $`\Sigma\cup\{x\}`$. If $x\notin\Sigma$, its prefixes are present exactly up to length $k$. Read $k$. For $j=1,\ldots,L$, add the node $x_1\cdots x_j$ if $j>k$, and read its address. Then undo all the reads. This unitary inserts $x\notin\Sigma$, and its inverse removes $x\in\Sigma$. For (a), encode $\bot$ as zero, read $\mathrm{db}(\xi)$, and remove both strings unless it is $\bot$. ∎

To act on a cell, we take it out by (a), act, and put it back. This adds at most one entry, so $t$ can be the number of uses. A cell that the analysis treats as uncompressed is stored compressed, and we conjugate the action by $C$. For a fresh oracle, put a fresh run number in the tag. If the rotations have precision only $2^{-p}$, each moves the state by at most $2^{-p}$. Lemma 5 of [the page on a short tower of proofs](short-proof-tower.md) gives an alternative, a hashed table with a small error, and counts its gates.

**Assumption (unit-cost store).** One use of the store, for a simulated query, an operation on one cell or a look-up, is exact and costs one unit of time.

In Section H, then, $`c_{\sigma}(t)`$, $`a_{\sigma}^q(t)`$ and $`\mathrm{Adv}_w(t)`$ are for machines that have the store at this price. At $s\ge 1$ units per use, all times grow by a factor of at most $s$. Lemma 13 counts only calls of $`H_{\sigma}`$, so it does not depend on the price.

Lemma 17 is [far](../../code/recursion/registered-escrow-leaves/margins.out) from $s=1$. At the $t\approx 2^{160}$ of Section I a word has about 180 bits. Leaving out constants and the cost of addressing the memory, a use then takes about $180L$ operations on words. At 180 gates each, this is $s\approx 0.4L$ in units of one call. An input that holds a column of a block proof has up to $2^{14}$ bits at level 1, and the one that commits to a registration's table has $2^{21.6}$. With all inputs padded to that length, $s\approx 2^{20}$.

### Proofs of the two numerical facts

Both proofs end in a computation, in floating point with margins far above the rounding error. [A script](../../code/recursion/registered-escrow-leaves/repair.py) carries these out, and checks the constants of Lemma 15 and of Section H. Letters introduced in each proof are local to it.

*Proof of Fact N1.* We smooth a step function with a kernel that has one narrow peak. Put $w=2\Theta\in[0,\pi]$, $d=d_f>10^6$, $N=2d+1$, $\beta=25.5$ and $v_0=\beta/N$. Define $\chi=1/\cosh v_0=\cos(w_0/2)$, with $`0<w_0<\pi`$. Then $\chi>1-10^{-10}$ and $w_0\le 2v_0$. The kernel is $`k(w)=\mathcal{U}_{2d}(\cos(w/2)/\chi)`$, for the Chebyshev polynomial of the second kind. It is a cosine polynomial of degree $d$ in $w$. With $`w^{*}=2\Theta_{i+1}-w_0\in[0.49,1.21]`$ and $`\Gamma=\int_{-\pi}^{\pi}k`$, we get one of degree at most $d$ by putting

```math
g(w)=\frac{1}{\Gamma}\int_{w-w^{*}}^{w+w^{*}}k.
```

*Away from the peak.* Call an interval $[a,b]\subseteq[w_0,\pi]$ a *side piece*, and substitute $\cos(w/2)=\chi\cos u$ there. Then $`\int_a^bk=\int\sin(Nu)\,2\chi\,du/\sin(w/2)`$, an oscillation times a positive decreasing factor. By the second mean value theorem, its modulus is at most $4\chi/(N\sin(a/2))\le 4/\beta$. It is nonnegative if $a=w_0$.

*The peak.* On $[0,w_0]$, where $k>0$, substitute $\cos(w/2)=\chi\cosh v$. Then $\sin^2(w/2)=\chi^2(\sinh^2v_0-\sinh^2v)$, and

```math
\int_a^{w_0}k=2\int_0^{v_a}\frac{\sinh(Nv)\,dv}{\sqrt{\sinh^2v_0-\sinh^2v}}.
```

As in Lemma 15(b), $v_0^2-v^2\le\sinh^2v_0-\sinh^2v\le(v_0^2-v^2)/\chi^2$. Put $Nv=\beta\cos\theta$ and $`s(\theta)=\int_{\theta}^{\pi/2}\sinh(\beta\cos\theta')\,d\theta'`$. The integral then lies between $2\chi s(\theta_a)$ and $2s(\theta_a)$, and $\beta\sin\theta_a\ge N\sin(a/2)$. So $\Gamma\ge 4\chi s(0)$, and a side piece adds at most $\epsilon=1/(\beta\chi s(0))$ to $|g|$. We compute $`\epsilon<2^{-38.45}`$.

*The three bounds.* An arc of the circle has at most three side pieces. Applying this to the arc of $g$ and to its complement gives $-3\epsilon\le g\le 1+3\epsilon$.

Let $`w\ge 2\Theta_{i+1}`$. If $`w+w^{*}\le\pi`$, the arc is one side piece. Otherwise it folds into two that start above $`\pi-2w^{*}>0.7`$, each with an integral of modulus below $`12/N<2/\beta`$. Either way $|g|\le\epsilon$.

Let $w\le 2\Theta_i$, and take $`a=11.8/N<w_0`$, for which $\sin\theta_a\ge 5.899/\beta$. We have $`w^{*}-w\ge 31.4/d-2\beta/N>a`$, and $`\Gamma(1-g)=\int_{w^{*}-w}^{\pi}k+\int_{w^{*}+w}^{\pi}k`$. So $1-g\le s(\theta_a)/(2\chi s(0))+2\epsilon$, which we compute to be below 0.122. Since $0.878^2>0.77>1/1.3$, we can take $g_i=g/(1+3\epsilon)$. ∎

*Proof of Fact N2.* For $\lambda=1$ we have $c=1$. Otherwise, a trial depends on $\varphi$ only through $\cos^2(2j\varphi)$, so we may take $`0<\varphi\le\pi/4`$, with $\lambda$ equal to $\sin^2\varphi$ or $\cos^2\varphi$. A trial makes $j$ operations, and every rejection leaves the same vector of the block.

Let $a_k$ and $b_k$ be the mean and the mean square of the number of operations from trial $k$ on. Let $\mu_k$, $\nu_k$, $f_k$ and $h_k$ be the means of $j$, $j^2$, $\cos^2(2j\varphi)$ and $j\cos^2(2j\varphi)$ over $1\le j\le m_k=\lceil 1.3^k\rceil$. Then

```math
a_k=\mu_k+f_ka_{k+1},\qquad b_k=\nu_k+2h_ka_{k+1}+f_kb_{k+1},
```

and $\mathbb{E}c=1+(1-\lambda)a_1$ and $\mathbb{E}c^2=1+(1-\lambda)(2a_1+b_1)$. These recursions are monotone, so we may insert upper bounds. If $m_K\ge 100$ and $f_k\le 0.55$ for all $k\ge K$, geometric series give $a_K\le 3.6m_K$ and $b_K\le 200m_K^2$.

*Angles from $\varphi_0=10^{-3}$ to $\pi/4$.* Cut this range into intervals whose ends have ratio at most $1+10^{-4}$. The script bounds $f_k$ and $h_k$ on each whole interval, from their closed forms and their slopes, and runs the recursions down from $K=200$. For both values of $\lambda$, it finds $`\mathbb{E}c-1.4/\sqrt{\lambda}<0.586`$ and $`\lambda\mathbb{E}c^2<6.99`$.

*Smaller angles.* We rescale. Put $t_k=1.3^k\varphi$, and let $k_0$ be least with $`x=t_{k_0}\ge 1.3\varphi_0`$, so that $`x<1.69\varphi_0`$. Everything before trial $k_0$ takes fewer than $0.0085/\varphi$ operations. Comparing the sum with an integral gives $f_k\le\frac{1}{2}+\sin(4t_k)/(8t_k)+2\varphi_0$. Also $\varphi h_k\le\varphi\mu_k\le t_k/2+\varphi_0$ and $\varphi^2\nu_k\le(t_k+2\varphi_0)^2/3$. These bounds depend only on $x$ and $k-k_0$, and the same sweep over $x$ finds $`\varphi a_{k_0}<1.38`$ and $`\varphi^2b_{k_0}<4.9`$.

So even if the first measurement rejects, $c$ has mean below $1.4/\varphi$ and, by Minkowski's inequality, mean square below $5/\varphi^2$. For $\lambda=\sin^2\varphi\le\varphi^2$ this gives the claim. For $1-\lambda=\sin^2\varphi$ it gives $`\mathbb{E}c<2`$ and $`\mathbb{E}c^2<6`$. ∎

## H. The quantum ledger theorem

The classical proof names the first part that fails to decrypt, and replays the attacker from that part's challenge. The quantum reduction instead keeps the final state of one run, and reads the named wallet proof out of it one column at a time. After each column it repairs the state, with the tools of Section G. The repair has only to make up for learning *which* column was opened. Provided that $H$ is collapsing, reading the column's contents does no harm that a repair can notice.

Why should new columns keep coming? Suppose that the attacker opens only columns that we already hold. Then either those columns contain a satisfying assignment, which gives the wallet's key and so a collision, or one of the two challenges is among the rare ones of Theorem B1. A state in good repair can answer many challenges, so it cannot be concentrated on rare ones (Lemma 15(d)). Each step therefore has a good chance of giving a collision or a new column. There are only $n$ columns, so if $H$ is collapsing, the collision is very likely to come within a little over $2n$ steps.

### The setting

Throughout this section we assume the following.

- Every block proof in the chain's history is in mode Q. A single one in another mode puts the chain outside the theorem.
- Wallet proofs have $2^{13.7}\le n\le 2^{16}$ columns, tree nodes of $\sigma=512$ bits, and empty remainders.
- Block proofs have $\sigma_G\ge 256$, and their level 1 is at the unique radius.
- The store of Lemma 17 can be used at unit cost, as Section G assumes, and the rotations in the tests and filters are exact. At precision $2^{-p}$ each rotation moves the state by at most $2^{-p}$, so a few hundred bits make their total negligible. The term $`\mathrm{Adv}_w`$ is for quantum adversaries with such a store.

The strings crs and $\mathsf{S}$ are sampled first, classically. An algorithm $\mathcal{A}'$ then runs the quantum adversary with $\mathcal{C}$ and Verify, whose own queries are classical and recorded. As in Section G, the queries $q_1$ and $q_2$ number $q$ in all, and come in $\Delta$ layers. All other tags are compressed. They get at most $q_G$ queries, and their answers are padded to at least 256 bits. Reductions keep every cell in the store, where it is looked up by its tag, address and digest, or for an L-entry by $(\mathrm{salt},i,c)$.

When the run is over, $\mathcal{A}'$ does the work of Vis and of the test for Good parts. It makes no further query, and uses the databases only as controls.

1. *Read the ciphertexts.* From a word's root, descend through the least matching entry at each address. Let $\tau$ hold the lists of all matching entries met on the way, and read the word from $\tau$. For every block proof, decode just those rows of $`\mathcal{M}_1`$ that hold $v$.
2. *Name a part.* Test the parts in order. For an activation, look up the least L-entry for each $c_i$, and keep the indices at which its secret hashes to $`a'_i`$. For any other part, search the keys $s_e$ of the entries under its root for one that gives the tag in $v$, and check Ok. The search is that of Fact Y with $a_0=57$ and a length of its own, any odd number from $57\cdot 2^{13.5}$ up. Among at most $2^{27}$ keys, it misses with probability at most $`\cosh^{-2}57<2^{-160}`$. Name the first part that is not found Good.
3. *Lay out its wallet proof.* Decode both words of its block proof in full, and set a flag if they have $A^{(j)}$ common agreements. Write to registers the queries $y_1=q_1$ and $y_2=q_2$, the digest's preimage $`\mu_1=(\mathrm{rt}_1,\nu_1)`$, the segment $\mu_2$, all hash inputs on the $t$ paths, and the stored keys or a pair $(i,s')$.

The predicate $\Pi$ says that the registers hold an accepting wallet proof together with its refutation. In full, the flag is set, the zero bits hold, all hashes from the columns at $`J=\mathsf{H}_{y_2}`$ up to $d_1$ are valid, (C0) to (C4) hold for $`\rho_1=\mathsf{H}_{y_1}`$, and the registers hold a refutation of $(x,v)$. It reads no database. Its probability $`p_{\Pi}`$ takes the place of the classical $`p_{\Phi}`$.

During a test the cell $`\mathsf{H}_y`$ is held outside the store, and the controlled action on it adds a few thousand gates to each query $q_1$ or $q_2$. Let $T$ bound the total time of $\mathcal{A}'$ with these gates, one evaluation of $\Pi$, one of the measurement $\mathsf{D}$ defined below, and one use of FC(i) and Lemma 4 with a check of the result.

**Lemma 18 (a witness for every part, or a refutation).** We have $`\mathrm{Adv}\le p_{\Pi}+\kappa^q+\mathrm{Adv}_w(T)`$, where

```math
\kappa^q=8q_G^2\big(e_S^{1/2}+(q_G2^{-\sigma_G})^{1/2}\big)^2+8q_G^2\big(e_{\mathrm{reg}}^{1/2}+(q_G2^{-256})^{1/2}\big)^2+2q_G2^{-256}+a_{256}^q(T)+N2^{-160}.
```

*Proof.* Measure everything at the end, which gives the view of a real run. If Verify accepts and no part is named, then the decryptions are witnesses, and nothing was rewound to get them.

Now let Verify accept and a part be named. Apply Lemma 12 to the properties of Lemmas 5 and 6(a, b), using $\sqrt{x+y}\le\sqrt{x}+\sqrt{y}$. Outside the first three terms of $\kappa^q$, all walks are unambiguous, $`\mathcal{D}^{*}`$ exists and satisfies $`\mathcal{R}_S`$, and a good index is found for every registration. If a word is within the unique radius then so is any set of its rows, so step 1 read the $v$ of $`\mathcal{D}_1^{*}`$. The record is the one that Verify derived, or else the record tree shows a collision of $`H_{256}`$. Its challenges are then Verify's recorded answers, which equal the cells $`\mathsf{H}_{y_1}`$ and $`\mathsf{H}_{y_2}`$.

All earlier parts gave up their keys. If some stored key satisfies Ok, then either the search missed, or two different keys $s_e$ give the same tag. The second case is a collision of $`H_{256}`$, whose output is the first half of that of $`H_{512}`$, and which $\Pi$ finds as it runs through the keys. In all other cases $\Pi$ holds. ∎

### The theorem

We choose a target $`p^{*}\ge 2^{-200}`$ for $`p_{\Pi}`$, and ask what it takes to meet it. Let $\ell$ be the least odd number with $\ell\ge 101$ and $`\ell^2\ge 32C_0/p^{*}`$, so that $`\ell^2\approx 128\Delta q2^{-b}/p^{*}`$ at the sizes of interest. This is the number of passes through $\mathcal{A}'$ in one test of Section G. The whole reduction will take time

```math
t^{*}=625\,n^{2.5}\Big(1+\frac{22.4}{\sqrt{n}}\Big)\ell T+\frac{2^{16}T}{p^{*}}.
```

**Theorem 2 (quantum ledger bound).** In the setting above, assume FC and that

1. $`0.322\,\ell^2(e_1+e_2)\le 1/64`$,
2. $`5.7\,\ell q_G2^{-\sigma_G/2}\le 2^{-14}`$,
3. $`c_{\sigma_1}((\ell+64/p^{*})T)\le 0.02`$, and
4. $`3n\,c_{512}(t^{*})+a_{512}^q(t^{*})<0.93`$.

Then $`\mathrm{Adv}\le p^{*}+\kappa^q+\mathrm{Adv}_w(T)`$.

The four conditions ask, in turn, that the wallet proof's errors are small enough, and that the block proof's nodes, the stub's digest and the wallet's tree nodes are wide enough. The last is the demanding one, since $`t^{*}`$ is far larger than $T$. The proof takes the rest of this section, and its main step is Theorem H1.

### Holding the root and the message fixed

To *prepare*, repeat $\mathcal{A}'$ with fresh oracles, and a fresh crs and $\mathsf{S}$, and measure $\Pi$, until it holds or $`64/p^{*}`$ runs are spent. Success leaves the state $\phi_1$. The reductions run $\mathcal{C}$ themselves. All means below are also over crs and $\mathsf{S}$, for which Lemma 14 holds on average.

If $`p_{\Pi}\ge p^{*}`$, this state rarely fails the two tests of Section G. By Lemma 15(b), their failure probabilities add up to at most 0.0961. We need the same of the tests that first copy $\mu_1$ and $\mu_2$, because the root and the message must stay fixed while the challenges vary. Copying costs little.

**Lemma 19 (copying is hardly noticed).** Let $`p_{\Pi}\ge p^{*}`$, and assume conditions 2 and 3 of Theorem 2. Then $`\langle\tilde{F}_1+\tilde{F}_2\rangle_{\phi_1}\le 0.1164`$.

*Proof.* For the first round we play the collapsing game. Prepare, measure $y_1$, submit the digest $d_1$ with the register $\mu_1$, run the test, and output 1 if it rejects. Measuring $\mu_1$ turns $F_1$ into $`\tilde{F}_1`$, so $`(1-e^{-64})\langle\tilde{F}_1-F_1\rangle\le 0.02`$.

In the second round the database already determines the message. Measure $y_2$, which holds the geometry, the sizes, the root of $\varphi_1$ and the segment's index. Let $\tau$ now be the lists of step 1 for this root, as a function of the database. Fix a query's input and the database elsewhere. Then $\tau$ depends on the answer only through its equality with one target, which the higher addresses set. So replace each of the test's at most $\ell q_G$ compressed queries by the contraction of Lemma 12(a). With or without the copy, this moves the rejected vector by at most $\ell q_G\sqrt{8\cdot 2^{-\sigma_G}}$. All other steps use the database only as a control. So everything now commutes with $\tau$, and the rejected weights add over its values. On $\phi_1$, the register $\mu_2$ holds what step 3 decoded from $\tau$, so for a fixed $\tau$ copying it changes nothing. By condition 2, $`\langle\tilde{F}_2\rangle^{1/2}\le\langle F_2\rangle^{1/2}+2^{-14}`$. Add Lemma 15(b). ∎

### The extractor

Recall that the angle $\Theta$ measures how often a state fails the tests, and that each repair lets it rise by one notch, from $\Theta_i$ to $`\Theta_{i+1}`$. There are $\bar{n}=\lceil 2.13n\rceil$ steps, numbered from 1.

To start, the extractor prepares, measures $(y_1,\mu_1)$, applies $`U'_0`$ and measures $Z\Pi'$. It makes at most $2^{10}$ attempts, and goes on from the first success. From then on it keeps a table of node preimages and a set $S$ of points whose columns it has stored. Let $\pi_S$ be the oracle that has these columns and is zero elsewhere.

Step $i$ begins with a diagonal measurement $\mathsf{D}$, which has three kinds of outcome.

- *Win*, if one of two things holds. Conf says that a hash input on some path conflicts with the table, at a stored node whose ancestors agree with it. Ext says that $J\subseteq S$, that $|S(\mathrm{msg})|\ge A$ against $\pi_S$, and that the tuple interpolated from $D$ points of $S(\mathrm{msg})$ satisfies the gates and the glue for $(x,v)$. The extractor measures everything and stops.
- *Stay*, if there is no win and $J\subseteq S$.
- Otherwise, the first point $\xi$ of $J$ outside $S$. Going down the path to $\xi$, the extractor measures and stores each hash input that it lacks, and then the two inputs of the leaf. Each of these measurements is an *event*. There are at most $3n$ in all: two for each leaf, and one for each inner node and the root. To measure a hash input, the extractor copies it from whichever of the $t$ paths leads to $\xi$ into a fresh register, measures the copy, and undoes the copying.

Unless it has won, the extractor then repairs the state, with $A_i$ and the projector of the outcome of $\mathsf{D}$. The repair takes no account of the events. If $H$ is collapsing, it cannot tell whether they happened.

Repairs take a random time, while our assumptions on $H$ are for strict time, so we need a cap. Let $c_i$ be the number of operations in the repair of step $i$. Let $X_i$ be the number $n-|S|$ of missing columns if the outcome is a point, and 0 otherwise. With $a=n/\sqrt{2\bar{n}}$, the repairs so far have overrun their allowance by

```math
M_i=\sum_{i'\le i}\big(c_{i'}-0.8X_{i'}/a-0.8a-2.2\big).
```

We watch this overrun and the squared costs through one potential,

```math
V_i=\min\Big(1,\ \frac{(M_i)_{+}^2+13.35n(\bar{n}-i)}{(32n)^2}+\frac{\sum_{i'\le i}c_{i'}^2+9.1(n+2)(\bar{n}-i)}{582.4(n+2)\bar{n}}\Big).
```

The extractor gives up, with $V=1$, before any test or trial of a repair whose completion would make $V_i=1$. After a win we put $V=0$.

**Theorem H1 (filling the table).** In the setting above, assume FC, $`p_{\Pi}\ge p^{*}`$ and conditions 1 to 3 of Theorem 2. Then $`3n\,c_{512}(t^{*})+a_{512}^q(t^{*})\ge 0.93`$.

*Proof.* The extractor ends in one of four ways: it fails to start, wins, gives up, or finishes all its steps. We bound each probability, and the four add up to 1. A *history* is a sequence of all the outcomes so far, so the table, $S$ and $V_i$ are functions of it. The numerical steps use $n\ge 2^{13.7}$.

*The start.* By Lemma 15(c), both $`\tilde{F}_j`$ commute with the measurement of $(y_1,\mu_1)$. So by Lemma 19 the mean of $\mathsf{G}$ is at most $0.1164=0.97\cdot 0.12$, and a weight of at least 0.03 lies on $\Theta\le\Theta_0$. An attempt therefore succeeds with probability at least 0.023, the attempts are independent, and the start fails with probability below $10^{-10}$. The mean number of attempts is below 44, and each leaves a weight of at most $\delta_f$ above $\Theta_1$, which comes to at most $2^{-70}$. At most $2^{16}/p^{*}\le 2^{216}$ strings crs are drawn, so Im holds for one of them with probability at most $2^{-40}$.

*The time.* While $`V<1`$ we have $`M_i<32n`$. Since $\sum X_i\le n(n+1)/2$, the operations number at most $32n+0.4n(n+1)/a+\bar{n}(0.8a+2.2)$. An attempt to start costs half an operation. With these 512, the number is below $1.652n^{1.5}+37n$. Each operation costs $4d_f\ell T$, which comes to less than $624.7n^{2.5}\ell T+14000n^2\ell T$. Each operation also evaluates $\Pi'$, and comes with one reflection about $\Upsilon Z$, at most $2T$ each. These, the measurements $\mathsf{D}$, the events and the work after a win take less than $(7n^{1.5}+170n)T$, far below $0.3n^{2.5}\ell T$. Adding the preparations gives $`t^{*}`$.

*The leak.* Before step $i$, each running history leaves a vector $\psi$ in the range of $Z\Pi'$. Write $p$ for its weight, and $\omega$ for the weight that has leaked above $\Theta_i$. Let $\Omega$ be the sum of $\omega$ over all steps and histories. Events are diagonal, so they keep the state in the range of the outcome's projector, and Lemma 16(b) applies to every repair. The cap keeps $`\sum c_i^2<582.4(n+2)\bar{n}`$ in every history. Hence

```math
\Omega\le\delta_f\big(\bar{n}+2329.6(n+2)\bar{n}\big)+2^{-70}\le 2^{-32.5}.
```

*Winning.* Conf is a collision, since the path and the table give the node the same value. Ext gives one by FC(i) and Lemma 4, unless Im holds, since $v$ has the format by (C0). So the extractor wins with probability at most $`a_{512}^q(t^{*})+2^{-40}`$.

*Giving up.* The potential starts at $`V_0<0.0434`$, and we show that its mean hardly grows. It increases with $c_i$, so stopping a repair early does not change it. Once a history has won or given up, its $V$ stays as it is.

First take a step without events, from a unit vector supported on $\Theta\le\Theta_i$. Let $p'$ be the probability of a new point, let $n_0=n-|S|$, and put $c=0$ on a win. By Fact N2, Lemma 16(a, c) and Cauchy–Schwarz, an outcome of probability $p_o$ contributes at most $0.6p_o+1.4\sqrt{1.3p_o}$ to $\mathbb{E}c$, and at most $7\cdot 1.3$ to $\mathbb{E}c^2$. There are at most $n_0$ points and the outcome stay, so

```math
\mathbb{E}c\le 0.6+1.4\sqrt{1.3}\big(\sqrt{p'n_0}+1\big)\le 2.2+0.8(p'n_0/a+a),\qquad\mathbb{E}c^2\le 9.1(n+2).
```

The mean of $X_i$ is $p'n_0$, so the increment $Y$ of $M$ has $\mathbb{E}Y\le 0$. It is a difference of two nonnegative terms, and $X_i\le n$, so $\mathbb{E}Y^2\le 9.1(n+2)+(0.8n/a+0.8a+2.2)^2\le 13.35n$. Since $`(M+Y)_{+}^2\le(M_{+}+Y)^2`$ and $\min(1,\cdot)$ is concave, we get $`\mathbb{E}V_i\le V_{i-1}`$.

For a general $\psi$, the mean of $V_i$ is a quadratic form between 0 and 1, so the leak adds at most $2\sqrt{\omega p}+\omega$. Over all steps and histories this comes to $2\sqrt{\bar{n}\Omega}+\Omega\le 0.01$.

Now restore the events. The history up to the outcome of $\mathsf{D}$ fixes how many events step $i$ has. Let $`W_{i,k}`$ be the mean of $V_i$ when the extractor runs as it is up to that outcome, and then makes only the first $k$ events of the step. The real mean of $V_i$ is $`W_{i,0}+\sum_k(W_{i,k}-W_{i,k-1})`$, where a history with fewer than $k$ events adds nothing to term $k$. In each history, the pairs $(i,k)$ that occur are numbered $j=1,2,\ldots$, up to at most $3n$, and which pair has number $j$ is known before that event. Group the differences by $j$.

Collapsing game $j$ runs the extractor up to its $j$-th event, and submits the copy. When the copy comes back, the game undoes the copying, skips the step's later events, repairs, and outputs 1 with probability $V_i$. If there is no $j$-th event, it submits a fixed input and outputs 0. The digest that it submits is classical, being $`\mathrm{rt}_1`$, or a child's value in a parent already measured and stored, or computed from $\mathsf{S}$ and the leaf's measured outer input. The copy holds preimages of it, because an outcome $\xi$ implies $\Pi'$ and excludes Conf. The difference between the game's two probabilities is group $j$. So the extractor gives up with probability at most $`\mathbb{E}V_{\bar{n}}\le 0.0534+3n\,c_{512}(t^{*})`$.

*Finishing.* On a basis state with the outcome stay, the opened columns are those of $\pi_S$, so $J\subseteq S(\mathrm{msg})$. Let $S_2$ say that $\Pi$ holds, $`|S(\mathrm{msg})|<A`$ and $J\subseteq S(\mathrm{msg})$. This puts $J$ in a set of density $e_2$, fixed by $(\mu_2,\rho_1)$ and the history. Let $S_1$ say that $\Pi$ holds and $`\rho_1\in\mathrm{Bad}_1(\mathrm{cl},x,\pi_S)`$, a set of density $e_1$ fixed by $y_1$ and the history. If neither holds, Theorem B1 gives a satisfying tuple that agrees with $\pi_S$ on all of $S(\mathrm{msg})$. It is the interpolated one, so Ext holds. Thus stay implies $S_1$ or $S_2$.

By Lemma 15(d), Minkowski's inequality and condition 1, the weight of stay is at most $\Vert S_1\psi\Vert^2+\Vert S_2\psi\Vert^2\le(\langle\mathsf{G}\rangle^{1/2}+\sqrt{p}/8)^2$, where $\langle\mathsf{G}\rangle\le 2p\sin^2\Theta_i+2\omega$. This is at most

```math
(1-\varrho_i)p+2\omega+2\sqrt{2\omega p},\qquad\varrho_i=1-\Big(\sqrt{2}\sin\Theta_i+\frac{1}{8}\Big)^2.
```

So up to the leak, step $i$ makes progress with probability at least $\varrho_i$. As a function of $\Theta$, $\varrho$ decreases and has the antiderivative $\frac{1}{2}\sin 2\Theta+\frac{\sqrt{2}}{4}\cos\Theta-\frac{\Theta}{64}$. Its mean over our range is above 0.4867. Comparing the sum with the integral gives $`\sum_{i=1}^{\bar{n}}\varrho_i\ge 0.4867(\bar{n}+1)-1\ge 1.03n`$, which is more than the number of columns.

Let $h_i(s)$ be the probability that $s$, plus independent bits with means $`\varrho_i,\ldots,\varrho_{\bar{n}}`$, is at most $n$. It decreases in $s$, and $`h_i(s)=(1-\varrho_i)h_{i+1}(s)+\varrho_ih_{i+1}(s+1)`$. A new point adds one to $|S|$, and a history that wins or gives up stops running. So if stay has weight $p_0$, the histories that go on from $\psi$ contribute at most $`p_0h_{i+1}(s)+(p-p_0)h_{i+1}(s+1)`$ to the sum of $`p\,h(|S|)`$, and this exceeds $`p\,h_i(s)`$ by at most the leak terms. We always have $|S|\le n$, so after the last step the sum is the weight that has finished. At the start it is at most $h_1(0)$, which Hoeffding's inequality bounds. The weight that finishes all steps is therefore at most

```math
e^{-2(0.03n)^2/\bar{n}}+2\Omega+2\sqrt{2\bar{n}\Omega}\le 0.015.
```

The two terms in $H$ must make up the rest, and $1-0.0534-0.015-10^{-9}>0.93$. ∎

*Proof of Theorem 2.* If $`p_{\Pi}\ge p^{*}`$, then Theorem H1 contradicts condition 4. So $`p_{\Pi}<p^{*}`$, and Lemma 18 gives the bound. ∎

## I. Parameters and costs

Every figure for security here is for the proof layer, and leaves out $`\mathrm{Adv}_w`$. [One script](../../code/recursion/registered-escrow-leaves/bounds.py) computes the bounds of Theorems 1 and 2, [another](../../code/recursion/registered-escrow-leaves/costs.py) the sizes and times, and [a third](../../code/recursion/registered-escrow-leaves/margins.py) the margins and limits around them.

### What goes into the figures

**The wallet proof.** We size it for a payment of [the example ledger](../systems/registry-specification.md) with two inputs and two outputs. That ledger signs with [our ladder hypertrees](../signing/ladder-hypertree-signatures.md), hash-based signatures whose keys can sign $2^{64}$ times. We use the skip set from Section J of that page, at 656 calls per signature in place of the ledger's 640. The payment then takes about 1,800 BLAKE3 calls. That includes showing that the inputs are unspent, against Merkle trees of old nullifiers that validators build, at 100 transactions per second. At 50,000 per second the larger trees could be left to outside builders, who would certify them with recursive proofs that our theorems do not cover.

The compiler of Section J, set to the pads of Section C, [lays this out](../../code/shared/escrow-ledger-seal/leaf.out) in $m=400$ lanes. With 16 symbols added for the nonce $u_0$, it has $k_0=7{,}174$ and $P=280$, and 12 rows carry the ciphertext. A lane has nine 32-bit words of constants, which its gates read as bits. The switch is a single wire, which a constant fixes to 0 in lanes holding no ciphertext and the trapdoor of Section C turns off in the remaining lanes.

**The reduction's time.** Testing $2^{43}$ parts takes $t_d\le 2^{83}$. Vis decodes up to $2^{30}$ block proofs, each with at most $2^7$ rows of length at most $2^{28}$. If level 1 is at the unique radius, a quadratic decoder gives $t_E\le 2^{30}\cdot 2^7\cdot 2^{56}=2^{93}$. At the Johnson radius we decode row by row with the near-linear algorithm of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) (Theorem 9.5), and keep the at most $2^6$ tuples with $A^{(j)}$ common agreements. The same $2^{93}$ then allows $2^{28}$ steps per symbol, which we estimate to be enough. Level 1 has rate 1/4 and $\mu=16$, where Guruswami–Sudan interpolation needs multiplicity 16 and degree 33 in the second variable. That is $16\cdot 17/2$ conditions per symbol, and the algorithm of [Jeannerod, Neiger, Schost and Villard](https://arxiv.org/abs/1512.03503) solves them in about $34^2$ steps each, up to logarithmic factors. This makes $2^{17.3}$ steps per symbol, and leaves a factor of over $2^{10}$. A decoder 16 times as slow as we allow would cost the 100-bit sets less than 0.2 bit.

So the classical bits are $\log_2 T$ at the point where $`\kappa_{\mathrm{vis}}+\kappa_{\mathrm{reg}}+B(1)`$ reaches 1/2, with $Q=T'=T+2^{93}+2^{83}$.

**Answers from bits.** The theorems take each answer of $G$ to be uniform in its set. But a hash gives bits, and the strata of tree 1 have 125 to 1,170 points, never a power of two. So draw each position as a string with 16 more bits than its stratum's size needs, reduced modulo that size. No point is then more than $1+2^{-16}$ times as likely as under a uniform draw. The proofs use a set of answers only through its density, so they apply to the strings, with $e_2$ multiplied by at most $`(1+2^{-16})^t<1.003`$. The same holds for tree 2, and for words of the block proof whose length is not a power of two. This moves no bit count by more than 0.003, and both quantum sets still meet condition 1. For $\gamma$, draw from $\mathbb{E}$, let the wallet skip a nonce that gives $\gamma=0$, and let Verify reject it. In Section H the cell of $J$ then has up to 3,840 bits in place of 1,184. In proportion, a test's action on it takes 13,000 gates in place of 4,000, which adds about 0.1 to $\log_2T$ and no call of $H$.

**The block proof's size.** We count steps S2 to S9 with one sumcheck for each term of Section D, which gives 17 kB in mode 1 and 36 to 40 kB in the other two. For step S10 we take $g_p=20$ and $\mu=16$, let each level encode at most a quarter as many bytes as the one before, and search for the shortest proof.

**The aggregator's time.** This is an estimate for one core, and most of it goes into the proved TurboSHAKE calls. We charge 1.8 ns for each byte of a codeword, and 14 ms per wallet proof for admitting it and for checks (C1) to (C4). Both are measured on the prototype, which does much the same work. We assume 3 ns for each of the 19,200 AND gates of a call, over steps S5 to S8. A call then costs 76 µs with the commitment to its trace, about twice the prototype's whole time per call. In modes N and Q, where each wallet has its own positions, we add $t(mP+4k)$ products at an assumed 1 ns. These estimates do not cover the time to verify a block proof.

### Classical parameters

The sets below have $n\approx 65{,}500$, $D\approx 7{,}600$ and $A\approx 22{,}400$, at the Johnson radius. Unless marked, they use the quadratic bound and $b=22$. The block proof has $e_S=2^{-\mathrm{bits}-5}$, and $\sigma_G$ is 216 or 256. Registration with $(u',g)=(9,16)$ takes 3.2 kB and has $`e_{\mathrm{reg}}=2^{-105.5}`$, which serves for 100 bits. Above that we take $(11,22)$, with 3.8 kB and $2^{-128.7}$.

| Set | Bits | $\sigma_1$ | $K$ | $\sigma$ | $t$ | $b_0$ | Stub, bytes | Aggregator, ms per part | Block proof for 1,024, kB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Mode 1 | 100 | 192 | 128 | 320 | 56 | 15 | 24 | 140 | 317 |
| Mode 1, one rewind, $b=16$ | 100 | 296 | 1 | 320 | 56 | 15 | 37 | 140 | 317 |
| Mode 1, work-factor bound | 100 | 192 | 128 | 512 | 56 | 15 | 24 | 161 | 325 |
| Mode 1 | 120 | 232 | 128 | 400 | 70 | 14 | 29 | 179 | 431 |
| Mode 1 | 124 | 384 | 1 | 400 | 73 | 14 | 48 | 184 | 447 |
| Mode N | 100 | 192 | 256 | 320 | 59 | 11 | 48 | 186 | 349 |
| Mode N | 120 | 240 | 64 | 400 | 70 | 13 | 62 | 253 | 432 |

The two sets of mode N have $n_2\approx 10^6$, and $(\sigma_2,K_2,t_2)=(192,128,35)$ and $(256,16,41)$. Trees with 320-bit nodes are ternary, since three nodes fit in one call, and the others are binary. A slot has 1,260 to 1,860 proved calls in mode 1, and 1,700 to 2,410 in mode N.

The first two rows show what multi-collisions buy, a stub of 24 bytes in place of 37. The third shows that the weaker assumption on $H$ costs little here, since it widens the tree nodes and leaves the stub alone.

In the first set, at $T=2^{100}$, the positions contribute 0.30 to the error, the digest 0.09, the block proof 0.03 and registration 0.02. For smaller attackers, with the best $p_0$, the bound at first falls in proportion to the queries, to about $2^{-11}$ at $2^{90}$ and $2^{-21}$ at $2^{80}$. Further down it comes to fall only as their square root, because the reduction is still charged $2^{93}$ for decoding. The 120-bit set of mode 1 reaches $2^{-20}$ at $2^{101}$.

Honest wallets' queries count too, since the adversary runs them. A chain of $2^{37}$ parts makes about $2^{59}$, so with no attacker at all the bound is $2^{-36}$. For privacy, the error $`\varepsilon_{\mathrm{wi}}`$ of Theorem F1 is $2^{-101}$ once $2^{37}$ wallet proofs of one geometry have been shown.

A wallet encodes 127 MB, and uploads 2.45 to 2.5 MB to each aggregator that it contacts. In mode N it encodes another 128 MB, grinds twice, and uploads 2.6 MB. An aggregator holds 29 to 46 MB of codewords for each slot.

The block proof grows slowly with the batch. At 100 bits it takes 171 kB for one slot, 275 kB for 128 and 360 kB for 8,192. Putting level 1 at the unique radius brings it to 377 kB for 1,024.

### Quantum parameters

Theorem 2 needs bounds on collapsing and on quantum collision search, which the claim assumed in Section A does not give. We evaluate it with the bounds of an ideal function, so these figures are not statements about TurboSHAKE256. Nor are they a theorem with $H$ ideal, since FC needs a circuit for $H$, and the attacker and the reductions compute with that circuit. They are what follows if these algorithms do no better against $H$ than one that only calls it.

Lemma 13 also has no term for the capacity. [Another page](../quantum-proofs/sponge-collapsing-bound.md) bounds collapsing for a sponge over an ideal permutation. With 512 bits of output and of capacity, its Theorem M gives about $4.6t^3/2^{512}$ in place of $4t^3/2^{512}$. The first set below still meets conditions 3 and 4, and the left side of condition 4 goes from 0.40 to 0.47.

Cap the chain at $N=2^{35}$ parts, which is 11 years at 100 per second. We allow $2^{25}$ hash calls for making and decrypting an honest part, or $2^{60}$ in all. Grinding makes $2^{58}$ queries $q_1$ and $q_2$, in $2^{44}$ layers if every block waits for one grind, and we allow $2^{55}$ other queries. The 4,000 or so gates that a test adds to such a query are charged as 1/16 of a call, which has 76,800 XOR and AND gates. An attacker with $2^{60}$ time and queries brings this to $T=2^{61.06}$, $q=2^{60.32}$, $q_G=2^{60.04}$ and $\Delta\approx 2^{60}$.

Take $`p^{*}=0.45`$, $b=22$, $b_0=0$, $e_S=2^{-130}$, $\sigma_G=288$ and $(u',g)=(11,22)$. Then $`\kappa^q<0.03`$, so the proof layer's error stays below 1/2. A test makes $\ell=2^{53.24}$ passes, and condition 1 asks for $e_1+e_2\le 2^{-110.84}$.

Conditions 3 and 4 set the width of the digest and limit the number of columns. The table meets them under two bounds on $`c_{\sigma}(t)`$. One is our Lemma 13. The other is more cautious, and has the shape of Theorem 11 of [Czajkowski et al.](https://eprint.iacr.org/2017/771), with a constant that we assume.

| Bound on $`c_{\sigma}(t)`$ | $4t^3/2^{\sigma}$ | $(2t^3/2^{\sigma})^{1/2}$ |
| --- | --- | --- |
| $\sigma_1$; stub | 351; 48 bytes | 356; 49 bytes |
| Columns $n$, at most | $2^{16}$ | 20,776 |
| The reduction's time $`t^{*}`$ | $2^{163.7}$ | $2^{159.6}$ |
| Positions opened | 74 | 166 |
| Upload | 2.5 MB | 2.8 MB |
| Aggregator, per part | 205 ms | 382 ms |
| Block proof for 1,024 | 603 kB | 610 kB |
| Classical bits | 123 | 124 |

Both sets open as many positions as condition 1 needs. The second has fewer columns for the same rows, so its code has a higher rate and it must open more than twice as many. The classical bits come from Theorem 1 with $K=1$ and the quadratic bound. The work-factor bound gives only about 97.

A smaller target $`p^{*}`$ needs more passes. With the same sets, the error is below $2^{-5}$ up to a budget of $2^{57.6}$, and below $2^{-10}$ up to $2^{53.4}$. It cannot be brought below about $2^{-15}$, which is $`\kappa^q`$ for the honest load alone.

We can also read the second set as a reduction, with nothing idealized in $H$. An attacker within the budget who beats the bound yields one of three algorithms. The first finds collisions of $`H_{256}`$ in time $T$. The second has collapsing advantage 0.02 against $`H_{356}`$, in time $2^{114.3}$. The third takes time $2^{159.6}$, with a store of as many entries, and finds collisions of $`H_{512}`$ or has collapsing advantage about $2^{-16}$ against it.

These times are at unit cost for the store. They and the $T$ in $`\mathrm{Adv}_w(T)`$ also assume a decoder of about $N_c\log_2^2N_c$ products for a row of length $N_c$, in steps 1 and 3, and the $2^{25}$ calls have no term for it. We estimate $2^{26}$ products for an honest part, which at 12,000 gates a product adds about 0.2 to $\log_2T$. The times further assume that the attacker does not pad its block proofs with unused segments. At the caps, step 1 decodes up to $2^{30}$ symbols in each of $2^{30}$ block proofs. We estimate that at $2^{70}$ products, or $2^{88}$ with a quadratic decoder, so the three times could grow by a factor of about $2^6$ or $2^{24}$. But the bounds for an ideal function count only calls of $H$, and padding adds none. So under those bounds the table's parameters meet conditions 3 and 4 either way.

With so slow a reduction there is little to spare. If the collapsing advantage were bounded only linearly, by $t/2^{511/3}$, condition 4 would fail for every allowed $n$. And for a budget of $2^{128}$, condition 4 would call for nodes of about 900 bits, beyond the reach of this hash.

The theorem gives out much sooner than that. With its 512-bit nodes and the choices above, condition 4 fails for every allowed $n$ from a budget of $2^{64}$ under Lemma 13, and from $2^{61.3}$ under the more cautious bound. Two other limits do not depend on the hash. Section D has $e_S\ge 2^{-130}$, so $`\kappa^q\ge 1`$ once $q_G\ge 2^{63.5}$. Section B has $e_1\ge(2m+14)2^{-127}$, which is $2^{-117.3}$ at $m=400$. So with $b=22$ and $\Delta\approx q$, condition 1 fails from a budget of $2^{63.5}$ for $`p^{*}\le 1/2`$, and from $2^{64}$ for every $`p^{*}\le 1`$. No choice of hash widths or positions therefore reaches the $2^{64}$ quantum queries of [profile P1](../../conventions.md#profiles-p1-and-p2). With this proof, that needs at least more grinding or a larger field than $\mathbb{F}$.

### On-chain bytes

A transaction keeps its stub, its share of the block proof, and about 3 bytes for its label and the place of its slot. Each cut adds 32 bytes. A new or lapsed wallet adds a registration, a 64-byte entry and another stub, and a renewal adds an entry and a stub once per era. Activations and renewals each need a full wallet proof, and each geometry in use needs its own block proof.

Small batches are expensive. At 100 bits, a transaction in a batch of 128 keeps 2.2 kB. In Tachyon, [we estimate](../../code/shared/tachyon-sizes/) that a merged payment with two spends and three new notes keeps 0.6 kB of keys, signatures and other curve data, and a share of an 18 kB proof. With two new notes, as in our payment, it keeps 0.48 kB. The last two columns give the batch sizes from which our stub and share come to less than these figures. They compare only these items, and not whole transactions.

| Set | Stub plus share, for 1,024 | Batch needed for 0.6 kB | For 0.48 kB |
| --- | --- | --- | --- |
| Mode 1, 100 bits, 24-byte stub | 334–341 bytes | about 540 | about 700 |
| Mode 1, 120 bits | 450 bytes | about 730 | about 960 |
| Mode N, 100 bits | 388 bytes | about 610 | about 800 |
| Mode Q | 637–645 bytes | about 1,100 | about 1,450 |

Counting the map, the label and one registration with its activation per 100 transactions raises the batch sizes for 0.6 kB by 7 to 10%. [Our working value](../../conventions.md#working-values) for a full block is 910 payments, so against 0.6 kB these sets of modes 1 and N break even within a full block, and mode Q needs a larger one. Against 0.48 kB, with the same items counted, only the 100-bit sets do, at about 770 in mode 1 and 890 in mode N. The 120-bit set of mode 1 needs about 1,070.

The registry itself is light. Validators keep a 2.1 kB frontier for each live registry, and a 64-byte root for each admissible anchor. Before each spend a wallet refreshes its 2.1 kB path, either by following up to 16 kB of new entries per block and registry, or by a private fetch.

### Interaction and griefing

In modes 1 and Q the wallet has to stay reachable, and to hold or recompute its encoding. In mode Q a batch of 1,024 also waits for its slowest grind, which takes about 7.5 times the mean.

There is room for *griefing*, in which an attacker wastes others' resources. In modes 1 and Q a relay cannot check a wallet proof, since no position has been opened yet. In mode N, a wallet proof that passes the relay's check may still fail inside a block proof. An attacker can grind $q_1$ once and send the result to every aggregator, and each spends about 19 ms on admitting and committing it.

An attacker can also fill an era's registry, since nothing limits the renewals of one key. That takes about $2^{27}$ renewals, each with a slot, 88 bytes on chain and its share of a block proof, which is 1.1 kB if a block's 256 have a proof of their own. They are 3.4% of an era's traffic at 100 transactions per second, and with a new wallet proof for each they take about 4 core-years to prove and aggregate. Reusing one commitment under new nonces $\nu_1$ saves part of that, but the grinds and the aggregation, about 2 core-years, remain. For up to an era, wallets left outside must then add a visible activation to every spend, with its 3.3 to 3.9 kB and a second wallet proof.

These counts need a public rule that rejects a part already on the chain, since a renewal spends no note and Verify allows repeated entries. Without one, a batch of 256 can be posted again with its block proof, in every block for as long as its anchor is admissible. Both admission to a batch and places in the registry need a price, and how to set it is open.

## J. The prototype and Lean

### What we measured

[The prototype](../../code/recursion/registered-escrow-leaves/) implements the wallet proof of mode 1, registration and Lemma 3. It departs from the page in its wallet proof, its block proof and its registration.

Its wallet proof replaces the powers of Section B by weights that its block proof can check with one product each. Row $i$ has the weight $1/(\gamma+\omega_i)$, where $\omega_i$ is the $i$-th element of $\mathbb{K}$ and $\gamma$ lies outside $\mathbb{F}$. Glue constraint $256a+b$ has the weight $1/((\theta_1+\omega_a)(\theta_2+\omega_b))$, with $\theta_1,\theta_2\in\mathbb{F}\setminus\mathbb{K}$. The point $r$ is any element of $\mathbb{F}$ outside $GF(2^{64})$, and the wires are interpolated on $m+8$ labels, of which the last 8 hold the masks. The quotient rows hold the values of the numerator at $m+15$ further labels. The verifier does not test the format, and it merges (C1) to (C4) over the positions and bits by random weights, which adds an error of at most $2/2^{128}$.

On paper, the proof of Theorem B1 carries over once the denominators are cleared. Fact M keeps its count, since the numerators are another basis for the polynomials of degree at most $R+1$ in $\gamma$. The gates and the glue together contribute about $L(2m+14+N_g/256+256)/2^{128}$. With the $m$ and $L$ of the first set, this is $2^{-108.8}$ for the compiled payment's $N_g=2^{15}$, and $2^{-107.5}$ at the limit of $2^{19}$. The Lean theorems are about the powers of $\theta$, and do not cover this verifier.

The block proof differs from Section D's. It works in $\mathbb{F}$ throughout, and proves the permutation with a layered sumcheck, bit-sliced across 128 wallet proofs (compare [Hu et al.](https://eprint.iacr.org/2025/717)). That needs shared positions, so it cannot serve modes N and Q. Its round errors are computed from its parameters. Proving them is open, and our theorems do not cover it.

[A compiler](../../code/shared/escrow-ledger-seal/) lays out the payment of Section I, an activation and a renewal in 400 lanes. Its predicate is a variant of Ok, with chained epoch keys and 64 epochs, and with pads from TurboSHAKE128 or TurboSHAKE256. [A fuzzer](../../code/shared/escrow-ledger-seal/decode.out) tests FC for it by comparison with the relation computed directly, while [a second program](../../code/shared/escrow-ledger-seal/form.out) checks that its gates have the form of Section B. Keys and randomness come from test seeds. In place of list decoding, Vis tries one candidate per coset of the domain, and the activation runs on random secrets, unlinked to any registration's evidence.

The registration is the size of Section C's. Its 64-byte secrets, however, have no pads and are hashed without the salt and the index, its prover starts afresh when the indices repeat, and its tags do not contain id. The table is digested in two levels: $G$ first hashes eight chunks of 512 entries side by side, then hashes the salt, their eight digests and a context string, which can include id. Since a new chunk can now hit any of the eight digests in an earlier query, the second term of $`\kappa_{\mathrm{reg}}`$ grows to $Q^2/2^{254}$. Lean also proves the classical bound in this form (`regGood_prototype`). For 11 secrets and 22 grinding bits, at the $Q=2^{124}$ of the strongest classical set, it comes to 0.053 rather than 0.039, after rounding. The bound gives only one good index among the 11. Since the program `seal_bench` skips the activation and encrypts under a single unopened secret, the bound does not make its ciphertexts readable from the log.

Beside them we ran plain recursion, with [our BLAKE3 proof](../short-proofs/blake3-leaf-proof.md): a wallet proof of the same payment, and a tree that merges proofs of that page's main shape 16 to 1 and then twice 8 to 1. [The times](../../code/recursion/registered-escrow-leaves/timings.out) are medians of three runs on one core of a Xeon 8375C. The prototype ran at 103 bits per round with 512-bit nodes, on a batch of 128 made by repeating four wallets. We timed the second block proof of a run. Its ranges go from the TurboSHAKE128 pads to the TurboSHAKE256 pads.

| | Plain recursion | The prototype |
| --- | --- | --- |
| Upload | 88 kB | 2.1–2.5 MB |
| Wallet | 0.24 s | 0.34–0.41 s, a grind and a round trip |
| Aggregator, per transaction | 126 ms | 58–67 ms |
| Block proof | 182 kB, or 52 kB after two wraps | 248–256 kB |
| Verifying it | 18–21 ms | 23 ms, and 9 µs per transaction |
| A relay's check | 3.4 ms | none possible |

A *wrap* is a recursive step with one child, which only shrinks the proof. The 126 ms are 119 for merging, 3.4 for checking an upload and 3.6 for the wraps, in a batch of 1,024. On a Xeon 8488C, [the page on that proof](../short-proofs/blake3-leaf-proof.md) measures 73 ms for the merging.

The grind takes 0.33 s on average, and 4.6 times that at the 99th percentile. The prototype's aggregator needs 27 to 30 MB of memory for each wallet proof. Its registration takes 3.8 kB, 0.21 s of grinding and 1.3 ms to verify.

What does the theorem cost, then? The prototype's aggregator is about twice as fast as plain recursion, but by our estimates that of Section D is slower. It takes 1.1 to 2.0 times as long in modes 1 and N, and 1.6 to 3.0 times in mode Q. With its grind, a wallet in mode 1 works about 3 times as long. The main price is the upload, at 28 to 32 times plain recursion's. There is a price in privacy too. In plain recursion a wallet proof carries no ciphertext, and with true randomness it is statistically witness indistinguishable.

### What Lean proves

[The Lean files](../../lean/recursion/registered-escrow-leaves/) prove four pieces of the classical argument.

- *The wallet's IOP:* the list bound and strata of Lemma 2, completeness, Theorem B1 with the count of Fact M as a hypothesis, the equal distributions of Theorem B2 at exactly $t'$ points, and the uniqueness behind Lemma 3. The fields of Section B and the first set of Section I satisfy the hypotheses on fields and sizes, with toy gates that have a constant and a switch. The compiled gates are not written in Lean.
- *From a failed decryption to a collision:* Lemma 4, for any hash, and its use at the named part of a chain of activations, renewals and payments.
- *Registration:* the classical bound of Lemma 5 on registrations with no good index, for the digest of Section C and for the prototype's.
- *Rewinding:* Lemmas 8(a), 9 and 10(a), and their assembly into Theorem E1 for one digest and one tree, in a finite probability space. For the first set at $T=2^{100}$, the bound $B(1)$ is below 0.4.

The last piece takes what it needs from the others as hypotheses, so the pieces are composed on paper. The block proof, apart from the values that family (T) forces, the second digest and tree of mode N, Lemmas 8(b) and 10(b), all running times, and Sections F to H are proved on paper.

## K. Related work

**Encrypted witnesses.** Encrypting the witness, with a trapdoor branch for the simulator, is a well-known way to extract without rewinding. [Kosba et al.](https://eprint.iacr.org/2015/1093) build composable SNARKs with it, and [Abdolmaleki, Glaeser, Ramacher and Slamanig](https://eprint.iacr.org/2023/097) extract the decryption key itself from a proof in the random-oracle model. Both use public-key encryption. Here each wallet encrypts to itself, so a hash is enough. [Canetti](https://eprint.iacr.org/2007/475) surveys registered keys as a form of setup. Our registration is a commit-and-open proof, of the kind that [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) analyze against quantum queries. For the classical fact that such a proof can be extracted from the query log, they point to [Fischlin](https://doi.org/10.1007/11535218_10).

**An oracle for the challenges only.** [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737) analyze succinct arguments by rewinding, with commitments in the standard model. They name [Barak and Goldreich](https://eprint.iacr.org/2001/105), for Merkle trees, and [Lai and Malavolta](https://eprint.iacr.org/2018/705) as earlier analyses of Kilian's protocol. [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) (Theorem 1) add Fiat–Shamir, which is the setting of our wallet proof. The table of most frequent answers, which the reduction never computes, appears in the study of Kilian's protocol by [Chiesa et al.](https://eprint.iacr.org/2024/1434), along with a barrier to tightness that matches our square-root loss. [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) prove a barrier for extraction in strict time. It concerns extractors that see only openings, whereas Theorem 1 reads its witnesses from the query log. Our short digests rest on multi-collision resistance, which [Bitansky, Kalai and Paneth](https://eprint.iacr.org/2017/488) develop for keyless hash functions.

**Challenges outside the circuit.** [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) derive a challenge outside the circuit to make recursion cheaper, and [Chen](https://eprint.iacr.org/2025/1905) keeps Fiat–Shamir out of the proved statement in lattice folding. [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) meet the same conflict between oracle and circuit when they aggregate signatures. Our validators make a number of oracle queries that is linear in the batch. This is consistent with the result of [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) that there are no succinct arguments for computations that query the random oracle.

**The two proofs.** Section B has Ligero's shape, and Diamond and Posen's transposition. [Gvili, Scheffler and Varia](https://eprint.iacr.org/2021/121) pack Ligero's bits into a binary field, and [Frigo and shelat](https://eprint.iacr.org/2024/2010) keep its codewords in a subfield. Feneuil and Rivain evaluate all the masked wires at one point, in [threshold computation in the head](https://eprint.iacr.org/2023/1573) and in [SmallWood](https://eprint.iacr.org/2025/1085). We combine these ideas, and batch the gates by a basis so that the quotient can be committed before any challenge. Step S10 of the block proof is close to [Ligerito](https://eprint.iacr.org/2025/1187), by Novakovic and Angeris, and to [WHIR](https://eprint.iacr.org/2024/1586), by Arnon, Chiesa, Fenzi and Yogev.

**Quantum rewinding.** Measuring an answer and then repairing the prover's state is the method of [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334). It is developed further by [Lombardi, Ma and Spooner](https://eprint.iacr.org/2021/1543), by [Lai, Malavolta and Spooner](https://eprint.iacr.org/2022/889), and by [Chiesa et al.](https://eprint.iacr.org/2025/947) for IOPs. Our extractor decodes from its stored columns by erasure correction, as that of [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) does. Two of our other pages fill a table without state repair, one for [Fiat–Shamir proofs](../quantum-proofs/table-filling-extraction.md) and one for [Kilian's protocol](../quantum-proofs/quantum-kilian-rewinding.md).

**Elsewhere in these notes.** [A scheme without encrypted witnesses](native-challenge-aggregation.md) also derives its challenges outside the circuit, and extracts by rewinding. It has a 348-byte stub for 57 classical bits, and with 512-bit nodes 368 bytes for 119 bits at one level of aggregation. Mode 1 reaches 124 bits with 48 bytes, at the price of a round trip, registered keys and a far larger upload. [An extension of the present construction](keeled-escrow-nodes.md) allows merging, and replaces the registry by a fresh key in each wallet proof.
