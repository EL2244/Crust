# One proof for many blocks, without recursion

Each shielded payment starts with a *wallet proof*, and Tachyon aggregates these by recursion over curves. Hash-based proofs can recurse too, but they lose their security theorem on the way. The theorem treats the hash as a random oracle, while a recursive proof must compute that same hash in a circuit. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that succinct arguments in the random-oracle model cannot handle general computations that query their own oracle. [Chapter 7](../../07-recursion.md) has the background.

Here we ask what aggregation costs if we give up recursion and keep the theorem. One non-recursive proof, the *seal*, shows that the wallet-proof verifier accepts every transaction of $K$ consecutive blocks. The wallets' hash $H_0$ appears in it only as a circuit. The seal's own Merkle trees and challenges use a second hash $G$, which no circuit contains and which we can therefore model as a random oracle.

A seal for a single block is large, 45 to 130 kB in our main cost estimate, depending on the load. But its size grows only about as $\log K$, so blocks can share it, and 7 to 20 of them bring it under 8 kB per block.

[Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) avoid the same conflict between oracle and circuit when they aggregate hash-based signatures, and our ledger theorem has the form of theirs. [Chen](https://eprint.iacr.org/2025/1905) pursues the same goal with lattices.

## The idea

The prover, whom we call the *sealer*, runs the verifier on every wallet proof and commits to all the runs in one Merkle tree. Four things keep the rest of the proof short and its analysis simple.

- **The commitment is pinned at once.** A hash-based commitment with few queries binds the prover only to a list of candidates. The sealer answers a few random linear questions, the *pins*, which single out one. Every later round is then about one fixed string of bits.
- **The wallet circuits are read once.** Verifying a wallet proof includes evaluating the constraint matrices of its circuit at a random point, which is expensive. Each run takes those values as unchecked inputs, and one sumcheck settles all of them together.
- **The runs are copies of one circuit,** or of a few. So the sumchecks that check them run in parallel over the copies, and doubling the number of transactions adds just one round to each.
- **Statements are checked in groups,** each through its own subtotal. Anyone can replace a group by its subtotal and a digest, and so *cut* transactions out of a finished seal without proving anything again.

Wallets never interact with the sealer, and their proofs are used unchanged.

## What we prove

The proofs cover both classical and quantum attackers. They take $G$ to be a random oracle, and assume that the seal's circuit correctly expresses the wallet-proof verifier and has no access to $G$ (Hypothesis 1).

Theorem 2 gives an extractor that watches the queries to $G$ and recovers an accepted wallet proof for every uncut statement of every accepted seal. Suppose that each attempt at a challenge helps a cheater with probability at most $\varepsilon$, and that a fresh digest takes a given value with probability at most $p$. If all parties together make $C$ classical queries, the extractor fails with probability at most

```math
C\varepsilon+C^2p/2.
```

There is no further factor for the number of wallet proofs, blocks or seals. Our profile P1 has $\varepsilon=2^{-128}$ and 256-bit digests. There the bound reaches 1/2 at $2^{126.7}$ queries, and its quantum counterpart at $2^{63.0}$. Profile P2, with $\varepsilon=2^{-256}$ and 384-bit digests, raises the quantum figure to $2^{126.6}$. An attacker who mixes the two kinds is covered for fewer classical queries: in P1, $2^{110}$ beside $2^{32}$ quantum ones (Section E).

Theorem 3 carries this to the ledger. An attacker who creates value, spends a note twice or steals one on a ledger of seals can do the same on a ledger that checks every wallet proof directly, except with the probability above. The reduction pays for one extraction per seal and for simulating $G$. Against quantum queries that simulation takes nearly linear time with quantum RAM, and quadratic time without. There the reduction also extracts only once, at the end. So games that reveal verdicts on seals during the run, or that output a bit, are covered only for classical attackers.

## What it costs

We look for the least $K$ at which a search over a grid of parameters finds a seal within 8 kB per block. That limit is under half of the [17.7 kB](../../code/shared/tachyon-sizes) that we take for the proof of one merged Tachyon block, and the table also gives $K$ at that size. The figures are estimates from a [cost model](../../code/recursion/flat-block-seal/least_blocks.py). Its circuit sizes are counted on a layered circuit that a program builds from the wallet proof's verifier (Assumption 1), and its speeds are allowances set against measured kernels (Section I). The whole protocol runs only as a toy.

The *main case* has profile P1 and seals [our BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), whose verifier makes 1,466 hash calls. The sealer commits to only some of the hash's wires, and derives the rest through 4 or 8 layers of AND gates. It may spend 1,030 core-seconds per 75-second block, the middle of the three budgets in Section I.

| Transactions per block | 10 | 100 | 1,000 | 7,500 |
| --- | --- | --- | --- | --- |
| Seal for a single block, kB | 45 | 62 | 87 | 130 |
| $K$ found for 8 kB per block | 7 | 10 | 14 | 20 |
| Seal for $K$ blocks, kB | 54 | 74 | 105 | 152 |
| Bytes of that seal per transaction | 766 | 74 | 7.5 | 1.0 |
| Core-seconds per transaction | 103 | 10 | 1.0 | 0.14 |
| Longest wait for the seal, minutes | 20 | 27 | 37 | 52 |
| The same, if hashing starts as proofs arrive | 17 | 22 | 31 | 45 |
| $K$ found for 17.7 kB per block | 3 | 4 | 6 | 9 |

The waits suppose that no seal is late and none runs out of room. Every column is a large computation, which hashes 2.7 to 4.7 TB for each seal, and the last needs 0.4 to 0.7 TB of memory at depth 8.

The last column is also the most sensitive to speed. The main case allows 42 ms per wallet proof for everything but the commitment. At twice that, the first three columns do not change. The last needs 21 blocks, or 29 if running in parallel costs a quarter of the budget. Committing to every AND gate of the hash takes 8, 11, 16 and 28 blocks at the four loads.

More work helps only slowly: the high budget, 8,250 core-seconds per block, gives $K=7$, 9, 12 and 15. Profile P2, with a SHAKE256 wallet proof and the high budget, takes [an estimated](../../code/recursion/flat-block-seal/least_blocks.out) 27 to 71 blocks and seals of 214 to 563 kB. Section I has $K$ for all these cases.

## Where it stops

**The theorem extracts wallet proofs, not spends.** To get from an accepted wallet proof to its witness we must idealize $H_0$ as well, a second and heuristic step, since a circuit computes it. Section F adds up both steps over fifty years of honest work. The quantum total says something at the middle budget, and is vacuous at the high budget or without quantum RAM. That account also leaves out wallet proofs that are themselves recursive, because they absorb a *sync proof* that an old note is still unspent.

**Sharing a seal amounts to a longer block interval.** Recursion could share its proof in the same way. The recursive block proof of [the registry design](../systems/registry-specification.md), our hash-based ledger with a fixed table of circuits, takes 52 to 67 kB and would reach 8 kB per block at $K=7$ to 9. What the seal buys is the theorem. In exchange, one sealer needs every wallet proof, and seals cannot be merged.

**The ledger has to wait for the seal.** A node that joins late gets the theorem for the whole chain if transactions take effect only with their seal, every $K$ blocks. At the highest load that puts 51 MB of transactions in one block, and removing just 0.15% of them one at a time, at 35 bytes each (Section G), uses up the margin under 8 kB per block. If seals are instead an optional extra, the theorem reaches only as far as they cover the chain without a gap. Section H sketches both rules.

**A seal shows a little about its transactions.** Observers see the cuts, the size class of each wallet circuit, and any wallet proofs that are posted directly. A wallet that re-issues a pending spend can leave behind a digest against which guesses can be tested (Section G).

## A. Wallet proofs, circuits and games

### Notation

All fields have characteristic 2, so we drop signs. The seal works over $F=\mathrm{GF}(2^{\kappa})$, where $\kappa$ is a power of two. We write $Q=|F|$, and $\mathrm{Fr}(y)=y^2$ for the Frobenius map. The elements $`b_0,\ldots,b_{\kappa-1}`$ are an $`\mathbb{F}_2`$-basis of $F$, with trace-dual basis $`b_i^{*}`$, and $y[i]$ is coordinate $i$ of $y$. The wallet proof works over $F_0=\mathrm{GF}(2^{\kappa_0})$, with basis $\beta_a$. The two fields need not be related.

Put $\mathrm{eq}(r,b)=\prod_i(1+r_i+b_i)$, where an integer stands for its binary digits. A tilde marks a multilinear extension, $\tilde{f}(r)=\sum_b\mathrm{eq}(r,b)f(b)$. We often use the Schwartz–Zippel lemma: a nonzero polynomial of total degree $\delta$ vanishes at a uniform point with probability at most $\delta$ over the field size.

For a vector $S$ and weights $\omega$ in a field, $\langle\omega,S\rangle=\sum_i\omega_iS_i$. We identify a linear form on bits with its vector of 0/1 coefficients. Letters introduced in a lemma or proof are local to it.

### Wallet proofs and their matrix claims

Let $V_0(x,\pi)$ be the verifier of wallet proofs, a deterministic algorithm that contains the concrete hash $H_0$. A transaction without its proof is a *body*. A statement $`x\in\{0,1\}^{n_x}`$ holds the digest of a body, the identifier of its wallet circuit and the key of that circuit. The key is derived from the identifier, so it is never sent.

Wallet circuits come in a few sizes, and $V_0$ runs differently on each. A partial function gives this *class*, $`\mathrm{cl}(x)\in\{1,\ldots,n_c\}`$. It is defined only if the identifier belongs to a registered wallet circuit and the key is the registered one.

The constraint matrices of all registered circuits form one public table $M$ over $F_0$, indexed by $`\{0,1\}^{n_z}`$. Identifier 0 is reserved: no wallet circuit is registered under it, and its slice of $M$ holds matrices that all the circuits share. At any other unregistered identifier $M$ vanishes, so a proof there would have no wiring to respect. This is why the class must be partial.

A run of $V_0$ needs a few weighted sums of $M$. To keep $M$ out of the seal's circuit, the sealer supplies each sum $y$ as an input. This leaves a *claim* $y=\sum_bM(b)\Upsilon(b)$, where the weights $\Upsilon$ depend on the run. There are $2^{n_z}$ weights, but they form a tensor product of short vectors, so a small circuit can evaluate their multilinear extension at any one point $z$.

### The verifier as a layered circuit

The sealer commits to a string $`w\in\mathbb{F}_2^W`$ for each wallet proof, and all other wires are derived from $w$ in layers. In a *layered circuit* of depth $j$, $S_0=w$, and $S_l$ extends $`S_{l-1}`$ by new wires $o$ of the form $`\sum_{\chi<2^{\nu_l}}a_{\chi}(S_{l-1})\,a'_{o,\chi}(S_{l-1})`$. Here the *left operands* $`a_{\chi}`$ and the $`a'_{o,\chi}`$ are linear forms. An AND gate has one term. The output bits of a field product have many terms, but all of them share the same left operands.

The point of this form is that a weighted sum of the wires of one layer is a single sum of products on the layer below. For weights $\omega$ on $S_l$, let $\omega^{-}$ be the part on $`S_{l-1}`$, and put $`\mathcal{U}_{\chi}(\omega)=\sum_o\omega_oa'_{o,\chi}`$. Then

```math
\langle\omega,S_l\rangle=\langle\omega^{-},S_{l-1}\rangle+\sum_{\chi}a_{\chi}(S_{l-1})\,\langle\mathcal{U}_{\chi}(\omega),S_{l-1}\rangle.\qquad(1)
```

A *presentation* describes $V_0$ in this language. Its circuit has three kinds of output: check bits that should be zero, the claimed sums, and each claim's weights extended to a point $z$ that the seal will choose later.

**Definition 1 (presentation).** Fix $W=\kappa U$, $j$, $\nu_1,\ldots,\nu_j$, $`n_{\Lambda}`$ and $n_y\ge 1$ for all classes, so that the largest class sets the size. Let $\hat{x}(w)$ be the first $1+n_x$ bits of $w$. For each class $\gamma$ and each $z\in F_0^{n_z}$ there is a layered circuit $S^{\gamma,z}$ with the following data, where $`c\in\{0,1\}^{n_y}`$ numbers the claims and an unused claim has zero maps.

- *Checks.* A linear map $\Lambda^{\gamma}$ to $`\kappa n_{\Lambda}`$ bits, such that $\Lambda^{\gamma}S_j^{\gamma,z}(w)$ does not depend on $z$.
- *Claimed sums.* $`\mathbb{F}_2`$-linear maps $y_c^{\gamma}$ from $w$ to $F_0$.
- *Weights.* A partition of the $n_z$ variables into groups $f$, which may depend on $(\gamma,c)$, and $`\mathbb{F}_2`$-linear maps $`k_{c,f,b}^{\gamma}`$ from $w$ to $F_0$, one for each bit string $b$ on the group. Define $`\Upsilon_c^{\gamma}(w;z)=\prod_f\sum_b\mathrm{eq}(z_f,b)\,k_{c,f,b}^{\gamma}(w)`$. Its bits must be linear forms in $S_j^{\gamma,z}(w)$, for every $w$.

The vector $w$ is *consistent* for $\gamma$ if $\Lambda^{\gamma}S_j(w)=0$ and $y_c^{\gamma}(w)=\sum_bM(b)\Upsilon_c^{\gamma}(w;b)$ for all $c$.

Constants enter through the first bit of $w$, which is 1 in a real run. All the maps are therefore homogeneous, and $w=0$ is consistent. This *dummy* fills the unused places of a seal.

We separate the dimensions of a seal from what it verifies. A *format* fixes the fields, the bases, all the lengths above, a bound on the length of parameter strings, a shape with its evaluation points (Section B) and the sampling rules (Section E). A *parameter string* $\mathsf{par}$ for a format describes $V_0$, $\mathrm{cl}$, $M$, a presentation, and a projection $\pi(w)$ that reads a wallet proof out of $w$.

**Hypothesis 1 (correct and $G$-free circuits).**

- (a) *Correct.* $V_0(x,\pi(w))=1$ whenever $\mathrm{cl}(x)$ is defined, $w$ is consistent for it and $\hat{x}(w)=(1,x)$. Conversely, every accepted $(x,\pi)$ with a defined class extends efficiently to such a $w$.
- (b) *$`G`$-free.* The algorithms in $\mathsf{par}$ have no access to $G$, and the formats form a finite family with distinct names, fixed independently of $G$.

Parameter strings may be chosen at any time, which covers upgrades. A format adopted later must lie in the family, but the family can be generous. It could hold all formats of bounded size whose round errors after grinding (Section E) are at most $\varepsilon$, each named by its own description.

Part (b) excludes $G=H_0$. The danger is real: [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) prove false statements in a natural protocol by letting its circuit compute the challenge hash, and [Fenzi](https://eprint.iacr.org/2026/1838) extends their attack to further protocols.

Part (a) requires that everything $V_0$ reads, other than the proof and the table $M$, be a constant of the circuit or a part of $x$. In [the registry design](../systems/registry-specification.md) this includes the wallet proof's level in the stack of proofs, and the registry's number and digest. For [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), $V_0$ may be the verifier of that page's theorems, which accepts any value in an unused slot of the Merkle trees, or that of its prototype, which requires zero there. The circuits that we price are for the second.

### Building a presentation

We first check that the claims of real wallet proofs have the tensor form that Definition 1 asks for.

**Lemma 1 (the form of the claims).**

- (a) For every $w$, $\Upsilon_c(w;z)$ is the multilinear extension of the table $b\mapsto\Upsilon_c(w;b)$.
- (b) With at most $2^i$ groups it is computed in depth $i$, with $\kappa_0$ left operands per product.
- (c) Let the first bit of $w$ be 1, and let $\rho$ be read from $w$. Each of the following is a tensor product of group vectors $`(k_b)_b`$, provided that the products inside each group are committed and checked in $\Lambda$: the vector $\mathrm{eq}(\rho,\cdot)$; any list of committed coefficients; and the Lagrange vector at $\rho$ of a 64-point additive subgroup $\mathcal{D}\subset F_0$. The last takes one group of six variables. Smaller groups will do, after a fixed linear change of one slice of $M$, if its claim weighs only that slice and, on statements with a class, every claim that weighs the slice weighs no other and has as a factor a Lagrange vector of $\mathcal{D}$, indexed in the same way by the same six variables. The changed table is then the $M$ of the parameter string, and $V_0$ keeps the matrices themselves.

*Proof.* (a) Each factor is multilinear in its own variables, so the product is multilinear. Two multilinear polynomials that agree on the cube are equal.

(b) For fixed $z$, each factor is an $`\mathbb{F}_2`$-linear map of $w$. A product is $`\alpha\alpha'=\sum_a\alpha[a]\,(\beta_a\alpha')`$, and the bits of $\beta_a\alpha'$ are linear in those of $\alpha'$. Multiply the factors in a binary tree.

(c) On a group, $\mathrm{eq}(\rho,b)$ is a sum of monomials in the $\rho_i$. The constant monomial is the first bit. Each monomial of degree 2 or more is committed, and checked at depth 1 as a smaller one times some $\rho_i$. A list of coefficients is a single group.

For the Lagrange vector, let $\varsigma_i$, $`i<6`$, be the additive polynomial of degree $2^i$ that vanishes on the span of the first $i$ generators of $\mathcal{D}$. The products $\prod_i\varsigma_i^{t_i}$ have degrees $t=0,\ldots,63$, so the Lagrange vector is a fixed matrix over $F_0$ times $\bigotimes_i(1,\varsigma_i(\rho))$. Each $\varsigma_i(\rho)$ is $`\mathbb{F}_2`$-linear in $\rho$, and their products are committed and checked like the monomials above. A fixed combination of these is $`\mathbb{F}_2`$-linear in $w$. For smaller groups, multiply the slice by the matrix instead, which serves all the claims on it, and split the tensor product. ∎

The BLAKE3 wallet proof defers two values, the matrix claims of [its Section F](../short-proofs/blake3-leaf-proof.md). The first is on the fixed matrices that every block of its table obeys, which lie at identifier 0, and the second on those of the wallet circuit. They are claims of these kinds, with the bits of 0 or of the circuit's identifier as further $\mathrm{eq}$ factors, so $n_y=1$. A wallet proof that absorbs another proof also carries an accumulator, a third claim with weights $\mathrm{eq}(\rho,\cdot)$, and then $n_y=2$. We take $n_z=53$ from the registry design. These variables fit in 16 groups, so we need $j\ge 4$.

The rest of $V_0$ is an ordinary Boolean circuit, where we can trade depth against committed bits. Take the product $((ab)c)d$ of four input bits. With nothing else committed, its three gates lie in three layers. If $w$ also holds the bit $abc$, then one check ties that bit to the second gate, the third gate reads it directly, and two layers suffice. The next definitions make this trade for a whole verifier.

**Gate forms.** Fix $j\ge 1$, and let $V_0$ read proofs as strings of $`n_{\pi}`$ bits. A *gate form* of $V_0$ gives, for each class $\gamma$, a Boolean circuit $B^{\gamma}$ of XOR and AND gates of fan-in two. Its inputs are the constant 1 and $(x,\pi,\mathsf{adv})$, with advice $`\mathsf{adv}\in\{0,1\}^{n_a}`$. It names some *check* wires. For each used claim $c$ it also names a partition of the $n_z$ variables into at most $2^j$ groups $f$, and wires for the bits of elements $y_c$ and $`k_{c,f,b}`$ of $F_0$, one for each bit string $b$ on the group.

An input *passes* if all check wires are 0 and $`y_c=\sum_bM(b)\prod_fk_{c,f,b_f}`$ for all used $c$, where $b_f$ is the part of $b$ on the group $f$. The gate form is *exact* if, whenever $\mathrm{cl}(x)=\gamma$, every passing $(x,\pi,\mathsf{adv})$ has $V_0(x,\pi)=1$, and a passing $\mathsf{adv}$ can be computed efficiently for every accepted $(x,\pi)$.

Now fix a set $\mathcal{C}^{\gamma}$ of AND gates, the *committed* ones. The *layer* of an AND gate is one more than the larger height of its two operands. The *height* of a wire is 0 for the constant, an input or a committed gate. For an XOR gate it is the larger height of the operands, and for any other AND gate it is the layer. The set $\mathcal{C}^{\gamma}$ is *admissible* if all layers are at most $j$ and the wires of all $y_c$ and $`k_{c,f,b}`$ have height 0.

**Construction 1 (from gates to a presentation).** (a) Take an exact gate form with admissible sets, and a format with this $j$ and $n_z$ such that, for every class:

- $`W\ge 1+n_x+n_{\pi}+n_a+|\mathcal{C}^{\gamma}|`$;
- $`\kappa n_{\Lambda}`$ is at least $|\mathcal{C}^{\gamma}|$ plus the number of check wires;
- at most $2^{n_y}$ claims are used;
- for each $l$, $2^{\nu_l}$ is at least the number of wires that are the first operand of an AND gate of layer $l$, plus $\kappa_0$ for each product at level $l$ of the claims' trees in Lemma 1(b). There are at most $2^{n_y+j-l}$ of these.

Then there are a presentation and a projection that meet Hypothesis 1(a).

(b) Any family of Boolean circuits that compute $V_0$ on the statements of each class gives an exact gate form with admissible sets, for every $j\ge 1$.

*Proof.* (a) Lay out $w$ as the first bit, $x$, $\pi$, $\mathsf{adv}$, one bit $w_g$ for each committed gate $g$, and bits that nothing reads. The projection $\pi(w)$ is the third part, which sits at the same place for all classes.

Give each AND gate $g$, committed or not, a new wire $o_g$ and an index $\chi_g$ in its layer. Two gates of a layer share their index exactly if they share their first operand. Give each wire $u$ of $B^{\gamma}$ a linear form $\lambda_u$: the first bit for the constant, its own bit for an input, the sum of the two forms for an XOR gate, $w_g$ for a committed gate, and $o_g$ for any other AND gate. By induction along the circuit, $\lambda_u$ is a form on $S_h$, where $h$ is the height of $u$.

For a gate $g$ with first operand $u$ and second operand $u'$, put $`a_{\chi_g}=\lambda_u`$, $`a'_{o_g,\chi_g}=\lambda_{u'}`$, and $`a'_{o_g,\chi}=0`$ for other $\chi$. Both operands have height below the layer of $g$, and $`o_g=\lambda_u\lambda_{u'}`$. The rows of $\Lambda^{\gamma}$ are $w_g+o_g$ for committed $g$, $\lambda_u$ for check wires $u$, and zero rows. They read only $w$ and the $o_g$, which do not depend on $z$.

The maps $y_c^{\gamma}$ and $`k_{c,f,b}^{\gamma}`$ are given by the forms of their wires, which are linear in $w$. An unused claim has one group and zero maps. Further wires compute each $\Upsilon_c^{\gamma}(w;z)$ as in Lemma 1(b), multiplying factors two at a time. This takes at most $2^{j-l}$ products per claim in layer $l$, and $\kappa_0$ further indices per product. Left operands at unused indices are zero. We now have a presentation.

To see that it is correct, let $w$ have first bit 1 and $w_g=o_g$ for all committed $g$. By induction along the circuit, $\lambda_u(S_j(w))$ is the value of $u$ on the input read from $w$. At a bit string $b$, $\mathrm{eq}(b_f,\cdot)$ is the indicator of $b_f$, so $`\Upsilon_c^{\gamma}(w;b)=\prod_fk_{c,f,b_f}^{\gamma}(w)`$. Hence such a $w$ is consistent exactly if its input passes. A consistent $w$ with $\hat{x}(w)=(1,x)$ is of this kind, so exactness gives $V_0(x,\pi(w))=1$.

Conversely, take an accepted $(x,\pi)$. Compute $\mathsf{adv}$, evaluate $B^{\gamma}$, and set each $w_g$ to the value of $g$ and the unread bits to 0. The same induction gives $o_g=w_g$, so $w$ is consistent and $\pi(w)=\pi$.

(b) Write the circuit with XOR, AND and the constant 1. Use no advice and no claim, take the output plus 1 as the only check wire, and commit every AND gate. All heights are 0 and all layers are 1. ∎

So Hypothesis 1(a) can be met for every efficient verifier with proofs of bounded length, once the format's lengths and its bound on parameter strings are large enough. But the circuit of part (b) is wasteful: it reads the matrices itself, and commits to every AND gate that this takes. Our figures are for much leaner circuits.

[A program](../../code/recursion/flat-block-seal/inputs) builds them for the BLAKE3 wallet proof. It records the verifier's run as the merge prover of that page sees it, cuts each hash call into bit planes, and chooses which field products to commit. The values that it commits beside the proof are advice, each bit with a check wire.

The proof enters in *long form*, as the inputs of the calls, with every copied digest and unused slot written out. So these are gate forms for the verifier of long forms. That verifier takes inputs padded to one length. It reads a proof out of its input, by dropping the copies and unused slots as the class of $x$ and the queried positions direct, and accepts if $V_0$ accepts this proof and the input is its long form, up to the padding. A run of $V_0$ gives the long form of any proof that it accepts. Hence Hypothesis 1(a) for this verifier implies it for $V_0$, whose projection takes $x$ and the long form from $w$, and reads the proof out in the same way.

The two matrix claims take 16 groups at depth 4. The first weighs only the slice of $M$ at identifier 0, and has the same form in every class. The second reads the bits of the identifier from $x$. It gives that slice weight zero, because a statement with a class has another identifier and a dummy has no weights. So the slice can be changed as in Lemma 1(c), and we take gate forms with the changed table. An accumulator weighs every slice, so a parameter string with a third claim leaves the table as it is, and gives the Lagrange vector one group. For the 1,466-call verifier, with $n_y=1$ and $n_z=53$, [the lengths](../../code/recursion/flat-block-seal/gate_form.out) are the following.

| Circuit | $W$ | $j$ | $\nu_l$ | Check wires |
| --- | --- | --- | --- | --- |
| Depth 4 | 5.33 Mbit | 4 | 22 | 4.99 million |
| Depth 8 | 4.28 Mbit | 8 | 21 | 3.93 million |
| Every hash gate committed | 16.69 Mbit | 4 | 24, 11, 10, 9 | 16.35 million |

The program tests these gate forms. An honest run and the dummy are consistent. On proofs with a flipped bit the verdict is the verifier's, a flipped bit of $w$ is caught, and a proof for other matrices passes the checks and fails a claim.

**Assumption 1 (circuits).** The gate forms that the program builds are exact, for the verifier of long forms, and have admissible sets and the lengths that it reports. The verifier with a third claim, and that of the wallet proof priced for P2, have exact gate forms, with admissible sets, of the lengths estimated in Section I.

By Construction 1, Hypothesis 1(a) then holds at these lengths. Every size, value of $K$, time and memory figure that we give for a seal depends on this assumption. Theorems 1 to 3 do not, but they apply to these circuits only through it.

### Seals and cuts

A seal has $N\le 2^{\nu}$ *instances* $`e<N`$, each a run of the verifier or a dummy. The indices are divided into $m=2^{\mu}$ *segments* $\sigma$ of $2^{\nu-\mu}$ consecutive indices, and we write $e=(\sigma,e')$, with $e'$ the low digits. Each segment has one class $`\gamma_{\sigma}`$ and a *list* $`\mathbf{x}_{\sigma}`$. The entries of the list are $(1,x)$ for a statement or 0 for a dummy, and 0 for $e\ge N$.

The sealer gets all lists and wallet proofs. The verifier gets a seal, a set $\mathcal{K}$ of *kept* segments, and their lists. The algorithm $\mathrm{Cut}$ shrinks $\mathcal{K}$. It takes a seal and its kept lists, and needs no wallet proof.

### The games

**Extraction game.** The adversary has access to $G$. It outputs any number of tuples ($\mathsf{par}$, seal, $\mathcal{K}$, lists), in any formats, with strings $\mathsf{par}$ that meet Hypothesis 1, and the verifier runs on each. The extractor is *straight-line*, meaning that it never rewinds. It simulates $G$, reads its record of the queries once at the end, and outputs one string for each kept entry. The adversary wins if an accepted seal has a kept entry $(1,x)$ whose string is rejected by the $V_0$ of its $\mathsf{par}$.

**Ledger games.** We want one theorem for many properties of a ledger, so we describe only what their games have in common. A challenger, which models the signing devices, exchanges classical messages with the adversary. It may hold secrets and evaluate $H_0$, but not $G$. Honest wallets, validators and sealers are part of the adversary's run.

At the end the adversary outputs a string $\mathsf{out}$ of chains, bodies and note openings, in which the bytes of seals are opaque data. A list of statements is computed from $\mathsf{out}$ without $G$, and it names the parameter string in force for each. The adversary also outputs *evidence* for each statement, which is judged under that parameter string. It wins if all the evidence is valid and some predicate of $\mathsf{out}$ and the challenger's state holds. The predicate might say that distinct mined notes, opened and unspent, exceed the issuance. Or it might say that one opened note has two accepted spends, or that an honest note is spent without its device's approval.

Each such game comes in two kinds. In the *unsealed* game, evidence for $x$ is a $\pi$ with $V_0(x,\pi)=1$, and it is valid only if $\mathrm{cl}(x)$ is defined. In the *sealed* game, it may also be an accepted seal that was made for the parameter string in force and has the kept entry $(1,x)$. In both, evidence may be left empty, and is then invalid.

## B. The oracle proof

We first give the seal as an interactive oracle proof, which Section E compiles with Merkle trees and Fiat–Shamir. A malicious prover's tree may have holes, so an *oracle* here is a partial function. An undefined position is *absent*: it agrees with nothing, and the verifier rejects on reading it. In the protocols an arrow $\to$ marks a uniform challenge, and the values given for messages are the honest ones.

Under Fiat–Shamir a cheater can retry any round, so we measure soundness one round at a time. This is a form of the round-by-round soundness of [Canetti et al.](https://eprint.iacr.org/2018/1004), who show it for sumcheck and for the GKR protocol on layered circuits. We use bad sets where they use doomed states.

**Definition 2 (round errors).** A public-coin oracle proof has errors $\varepsilon_i$ if each prefix that ends with the $i$-th prover message defines a *bad set* of density at most $\varepsilon_i$ for the next challenge, such that a stated conclusion holds on every accepted transcript that avoids all bad sets. The bad sets need not be efficiently recognizable.

From the commitment we want one vector, fixed before the rest of the proof begins.

**Definition 3 (pinned opening for $F^k$).** A pinned opening has a commit phase, whose transcript defines a vector $`f^{*}\in F^k`$, and an open phase on a claim $(A,v)\in F^k\times F$ that may depend on everything before it. Its bad sets read only the claim and the messages and challenges of the opening. Its conclusion is that $`\langle A,f^{*}\rangle=v`$ and that an efficient extractor outputs $`f^{*}`$. An honest $f$ with a true claim is accepted.

The simplest example is the *clear* opening, which sends $`f^{*}=f`$, checks the claim and has no round.

### B.1 One level

A *level* turns a pinned opening for $F^k$, the *inner* one, into one for $F^{rk}$. The prover arranges its vector in $r$ rows and encodes each with a Reed–Solomon code. To open a claim, it folds the rows in half with a random coefficient, again and again, until one row is left. It commits to that row with the inner opening, and the verifier compares the row with the encoded columns at a few positions. This much is in the style of [Novakovic and Angeris](https://eprint.iacr.org/2025/1187).

The pins are what fix one vector. Take the case of two rows, $\mathsf{m}^0$ and $\mathsf{m}^1$. A pin is a random linear functional $\zeta$, and the prover answers with $\alpha^0=\zeta(\mathsf{m}^0)$ and $\alpha^1=\zeta(\mathsf{m}^1)$. Whatever folding challenge $z$ comes next, the folded row must now have the value $\alpha^0+z\alpha^1$. A cheater may have a whole list of rows close to its folded oracle for each $z$. But after enough pins, the rows that match its answers lie on a single line $\ell^0+z\ell^1$, for all but a few $z$ (Lemma 4). So the cheater is in effect committed to the two rows $\ell^0$ and $\ell^1$. Pins are relatives of the out-of-domain samples of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), and like [Guo et al.](https://eprint.iacr.org/2024/1595) we add new ones at each fold and carry the old ones along.

**Parameters.** A level has $r\le 2^R$ rows with $R\ge 1$, distinct evaluation points $\xi_1,\ldots,\xi_n\in F$, pin counts $s_1\le\ldots\le s_R$, a number $q$ of queried positions, and an injective map from the column indices $[0,k)$ to $`\{0,1\}^{n'}`$.

**Arrays.** An *array of height $h$* is $\mathsf{m}\in F^{2^h\times k}$, with upper and lower halves $\mathsf{m}^0$ and $\mathsf{m}^1$. Its rows are polynomials in the monomial basis, and $\mathsf{m}(\xi)$ is the column of their values at $\xi$. A vector in $F^{rk}$ is split into $r$ consecutive rows and padded with zero rows to an array $`\mathsf{m}_0`$ of height $R$. The weights $A$ of a claim are arranged in the same way.

**Pins.** A *pin of height $h$* is a point $\eta\in F^{h+n'}$. Its functional $`\zeta_{\eta}(\mathsf{m})`$ weighs the entry at row $\rho$ and column $t$ by the product of the $\eta_i$ over the set bits of $\rho$ and of the image of $t$. So $`\zeta_{\eta}(\mathsf{m})=\zeta_{\eta'}(\mathsf{m}^0)+\eta_1\zeta_{\eta'}(\mathsf{m}^1)`$, where $\eta'$ drops $\eta_1$. This identity lets a pin be carried through a fold for one field element.

The commit phase is the first step below, and the open phase is the rest.

- *Commit.* Send the oracle $`u_0[i]=\mathsf{m}_0(\xi_i)`$, in which rows $r$ and above are read as zero. $\to$ $s_1$ pins of height $R-1$ (round 0). Send the *answers* $`(\zeta(\mathsf{m}_0^0),\zeta(\mathsf{m}_0^1))`$ for each.
- *Fold* for $i=1,\ldots,R$, starting from $(A_0,v_0)=(A,v)$. There are now $s_i$ pins of height $R-i$, each with answers $(\alpha^0,\alpha^1)$.
  1. Send the outer coefficients of the quadratic $`h_i(Z)=\langle ZA_{i-1}^0+A_{i-1}^1,\mathsf{m}_{i-1}^0+Z\mathsf{m}_{i-1}^1\rangle`$. The middle one is set to $`v_{i-1}`$.
  2. $\to z_i$ and, for $`i<R`$, $`s_{i+1}-s_i`$ new pins of height $R-i-1$ (round $i$).
  3. Put $`u_i=u_{i-1}^0+z_iu_{i-1}^1`$, and fold $`\mathsf{m}_i`$ likewise. Put $`A_i=z_iA_{i-1}^0+A_{i-1}^1`$, $v_i=h_i(z_i)$, and $\alpha=\alpha^0+z_i\alpha^1$ for each old pin.
  4. For $`i<R`$, replace each old $\eta$ by $\eta'$, send its new answer $`\alpha^1=\zeta_{\eta'}(\mathsf{m}_i^1)`$, and set its new $\alpha^0=\alpha+\eta_1\alpha^1$. Send both answers for the new pins.
- *Query.* Run the inner commit phase on the last row, $`g=\mathsf{m}_R`$. $\to$ $q$ positions, each a 64-bit integer reduced modulo $n$, and $s_R+q$ coefficients in $F$. The claims on $g$ are $\langle A_R,g\rangle=v_R$, then $`\zeta_{\eta}(g)=\alpha`$ for each pin, and $g(\xi_i)=u_R[i]$ for each position $i$. Add them up, with coefficient 1 on the first and the drawn coefficients on the others, and run the inner open phase on the sum.

### B.2 The seal

The seal commits to all instances at once, packing $\kappa$ bits into each field element:

```math
f[eU+u]=\sum_iw_{e,\kappa u+i}b_i.
```

Every vector in $F^{NU}$ is then a string of bits, so nothing has to check that the bits are bits. Put $w_e=0$ for $e\ge N$, and write $`\gamma(e)=\gamma_{\sigma}`$ for the class of $e=(\sigma,e')$.

A *shape* says how $f$ is opened. It fixes $N$, $\nu\ge 1$, $\mu$, and levels $0,\ldots,J$ with $NU=r_0k_0$ and $`k_{i-1}=r_ik_i`$, which end in the clear opening for $F^{k_J}$. It also fixes each round's *grinding*, a proof of work that makes a challenge costly to retry. Level $i$ maps a column index to the binary digits of its digits in the mixed radix $`(r_{i+1},\ldots,r_J,k_J)`$. A shape must be *aligned*: for some $i$, $`N=r_0\cdots r_{i-1}\bar{r}`$ and $r_i=\bar{r}2^{\bar{c}}$. The folds then combine whole instances before they start to fold inside one, which keeps the verifier fast (Lemma 6).

Between the commitment and its opening come sumchecks. Each round has a quadratic $h=c_0+c_1X+c_2X^2$, of which the prover sends two coefficients while the current claim $v$ determines the third. There are two kinds of round.

- An *inner round* is on the claim $v=h(0)+h(1)$. It sends $c_0,c_2$ and sets $c_1=v+c_2$.
- An *instance round* serves a sum that is weighted by $\mathrm{eq}(\mathsf{r},\cdot)$ for some point $\mathsf{r}$. The factor for the current coordinate $`\mathsf{r}_i`$ is split off, as in [Gruen](https://eprint.iacr.org/2024/108), so the claim is $`v=(1+\mathsf{r}_i)h(0)+\mathsf{r}_ih(1)`$. The round sends $c_1,c_2$ and sets $`c_0=v+\mathsf{r}_i(c_1+c_2)`$.

Both continue with $v=h(\text{challenge})$.

The verifier needs three things of the committed runs: that they start with the listed statements, that their matrix claims hold, and that their check bits are zero. Steps 2 and 3 turn the statements and the matrix claims into three sums over the instances, with values in $F_0$. Step 4 moves these to $F$ and adds the checks, which leaves one weighted sum of wires. Step 5 pushes that sum down to the committed bits, step 6 turns it into a linear claim on $f$, and step 7 opens the claim.

**Step 1: commit.** Send $\mathsf{par}$ and a header $\mathsf{st}$, which holds the block range, the payee of the seal and all the classes $`\gamma_{\sigma}`$. The classes may come in any order. A value outside $`\{1,\ldots,n_c\}`$ is rejected, whether or not its segment is kept. Send each list as an oracle with one position, and run the commit phase on $f$. $\to\omega_x\in F_0^{1+n_x}$, $t'\in F_0^{\nu-\mu}$, $t_y\in F_0^{n_y}$.

**Step 2: partial sums.** The subtotal of a list $\mathbf{x}$ is $`\mathrm{ps}(\mathbf{x})=\sum_{e'}\mathrm{eq}(t',e')\langle\omega_x,\mathbf{x}_{e'}\rangle`$. Send $`v_{\sigma}=\mathrm{ps}(\mathbf{x}_{\sigma})`$ for all $\sigma$. $\to t''\in F_0^{\mu}$. Put $V_x=\tilde{v}(t'')$. From now on instance $e$ has the weight $\theta_e=\mathrm{eq}((t',t''),e)$, and claim $c$ has the weight $\tau_c=\mathrm{eq}(t_y,c)$.

**Step 3: matrix batch.** Send $`Y=\sum_{e,c}\theta_e\tau_cy_c(w_e)`$, and let $`\Upsilon(b)=\sum_{e,c}\theta_e\tau_c\,\Upsilon_c(w_e;b)`$, where each instance uses the maps of its class. Run $n_z$ inner rounds over $F_0$ on $\sum_b\tilde{M}(b)\tilde{\Upsilon}(b)=Y$, ending at a point $z$ and a value $v$. Send $\Upsilon^{\circ}=\tilde{\Upsilon}(z)$, and check that $\tilde{M}(z)\Upsilon^{\circ}=v$. This is the verifier's only use of $M$. $\to$ an $`\mathbb{F}_2`$-linear map $\iota:F_0^3\to F$. Now that $z$ is known, write $S_l(e)=S_l^{\gamma(e),z}(w_e)$.

**Step 4: reset.** The output of instance $e$ is the triple $`O_e=(\sum_c\tau_cy_c,\sum_c\tau_c\,\Upsilon_c(z),\langle\omega_x,\hat{x}\rangle)`$, evaluated at $w_e$, and the sealer has claimed that $\sum_e\theta_eO_e=(Y,\Upsilon^{\circ},V_x)$. In an $`\mathbb{F}_2`$-basis $\epsilon_i$ of $F_0^3$, the coordinates of $O_e$ are bits $`O(e,i)=\mathsf{o}_i^{\gamma(e)}(S_j(e))`$, for public linear forms $`\mathsf{o}_i^{\gamma}`$. Put $\Omega(e,i)=\iota(\theta_e\epsilon_i)$ for $`e<N`$, and 0 otherwise. Run $\nu$ inner rounds over $e$ on

```math
\sum_e\sum_i\tilde{\Omega}(e,i)\,\tilde{O}(e,i)=\iota(Y,\Upsilon^{\circ},V_x),
```

ending at a point $\mathsf{r}$ and a value $v$. The last challenge also holds weights $`\omega_{\Lambda}\in F^{n_{\Lambda}}`$ for the check bits, which add nothing to the sum if they are zero. Put $`\omega^{\gamma}=\sum_i\tilde{\Omega}(\mathsf{r},i)\mathsf{o}_i^{\gamma}+\sum_{u,i}\omega_{\Lambda,u}b_i\Lambda_{\kappa u+i}^{\gamma}`$. With $l=j$, the claim is now

```math
\sum_e\mathrm{eq}(\mathsf{r},e)\langle\omega^{\gamma(e)},S_l(e)\rangle=v.
```

**Step 5: layers.** For $l=j,\ldots,1$, a data-parallel sumcheck, as in [Thaler](https://eprint.iacr.org/2013/351), turns this claim into one of the same form for $l-1$. Take a table for each of the three pieces of equation (1):

```math
\mathsf{a}(e,\chi)=a_{\chi}^{\gamma(e)}(S_{l-1}(e)),\qquad\mathsf{u}(e,\chi)=\langle\mathcal{U}_{\chi}^{\gamma(e)}(\omega^{\gamma(e)}),S_{l-1}(e)\rangle,\qquad\mathsf{p}(e)=\langle\omega^{\gamma(e),-},S_{l-1}(e)\rangle.
```

With $\phi=\tilde{\mathsf{a}}\tilde{\mathsf{u}}+\mathrm{eq}(\chi,0)\tilde{\mathsf{p}}$, the claim is $`\sum_{e,\chi}\mathrm{eq}(\mathsf{r},e)\phi(e,\chi)=v`$. Bind the variables in a fixed order, those of $e$ by instance rounds and those of $\chi$ by inner rounds. Each round polynomial sums $\phi$ over the other unbound variables, with their factors of $\mathrm{eq}(\mathsf{r},e)$.

At the end point $(\mathsf{r}',\mathsf{s})$, send the values $\mathsf{A},\mathsf{U},\mathsf{P}$ of the three extensions, and check that $v=\mathsf{AU}+\mathrm{eq}(\mathsf{s},0)\mathsf{P}$. $\to\alpha,\alpha'\in F$. Continue with $\mathsf{r}:=\mathsf{r}'$, $v:=\alpha\mathsf{A}+\alpha'\mathsf{U}+\mathsf{P}$ and

```math
\omega^{\gamma}:=\sum_{\chi}\mathrm{eq}(\mathsf{s},\chi)(\alpha a_{\chi}^{\gamma}+\alpha'\mathcal{U}_{\chi}^{\gamma}(\omega^{\gamma}))+\omega^{\gamma,-}.
```

**Step 6: descent.** The claim is now linear in the bits of $f$, but the opening needs one that is linear over $F$. Lemma 3 rewrites it as a sum of $\kappa$ inner products with $f$, each under a different power of $\mathrm{Fr}$, and each round of this step halves their number. For an additive map $\Phi:F\to F$, put

```math
A_{\Phi}[eU+u]=\sum_ib_i^{*}\Phi(\mathrm{eq}(\mathsf{r},e)\,\omega_{\kappa u+i}^{\gamma(e)}).
```

Start with $\Phi_t=\mathrm{Fr}^{-t}$ for $`t<\kappa`$. For $h=\kappa/2,\kappa/4,\ldots,1$, send $`v^{+}=\sum_{t<h}\mathrm{Fr}^t\langle A_{\Phi_{t+h}},f\rangle`$. $\to\varrho\in F$. Put $`\Phi_t:=\Phi_t+\mathrm{Fr}^{-t}(\varrho)\Phi_{t+h}`$ for $`t<h`$, and $v:=v+\mathrm{Fr}^h(v^{+})+\varrho v^{+}$.

**Step 7: open.** Run the open phase on $`(A_{\Phi_0},v)`$.

**Statement check.** For each kept $\sigma$, the verifier reads the list. It requires $`v_{\sigma}=\mathrm{ps}(\mathbf{x}_{\sigma})`$, zero entries at $e\ge N$, and a defined class $`\mathrm{cl}(x)=\gamma_{\sigma}`$ for each entry $(1,x)$. The class is thus derived from the body, and each statement is checked by its own class's circuit.

No other check reads the lists, and this is what makes cuts possible. A cut segment shows only its class, its subtotal $`v_{\sigma}`$ and the digest of its list (Section G). The verifier cannot recompute that subtotal, but it was fixed before $t''$, so a cheater cannot choose it to cancel an error in a kept segment. [Pappas, Papadopoulos and Papamanthou](https://eprint.iacr.org/2025/813) similarly let each of many users check its own segment of a proof's input.

## C. Lemmas

Lemmas 2 and 3 say that a false claim stays false on its way down to the commitment. Lemmas 4 and 5 say that the commitment then catches it, and Lemma 6 bounds the verifier's work.

### From the outputs to a linear claim

**Lemma 2 (sumcheck steps).** Fix any bits $w_e$, and read the claim after the last round of step 4 without the check bits, as $`\sum_i\tilde{\Omega}(\mathsf{r},i)\tilde{O}(\mathsf{r},i)=v`$. In the sumcheck rounds of steps 3 to 5, and at the end of each layer, honest messages keep a true claim true. A false claim becomes true with probability at most 2 over the field size in a round, and at most $1/Q$ at $(\alpha,\alpha')$ if the check before it passes. Pack the check bits as $`\Delta_u(e)=\sum_ib_i\Lambda_{\kappa u+i}^{\gamma(e)}S_j(e)`$. With them, the left side of the claim that step 4 hands on is

```math
\sum_i\tilde{\Omega}(\mathsf{r},i)\tilde{O}(\mathsf{r},i)+\sum_u\omega_{\Lambda,u}\tilde{\Delta}_u(\mathsf{r}).
```

*Proof.* Each summand is a sum of products of two multilinear polynomials, so the true round polynomial $`h^{*}`$ has degree at most 2. The true value before an inner round is $`h^{*}(0)+h^{*}(1)=c_1^{*}+c_2^{*}`$. Before an instance round it is $`(1+\mathsf{r}_i)h^{*}(0)+\mathsf{r}_ih^{*}(1)=c_0^{*}+\mathsf{r}_i(c_1^{*}+c_2^{*})`$, and after either it is $`h^{*}`$ at the challenge. The verifier's $h$ obeys the same identity with $v$. So a false $v$ forces $`h\ne h^{*}`$, and the two agree on at most two points.

At the end of a layer the true value is $\phi(\mathsf{r}',\mathsf{s})$. If $v$ is false and the check passes, the errors of $(\mathsf{A},\mathsf{U},\mathsf{P})$ are not all zero, and the new error is a nonzero affine form in $(\alpha,\alpha')$. The true value of $\mathsf{A}$ is $`\tilde{\mathsf{a}}(\mathsf{r}',\mathsf{s})=\sum_e\mathrm{eq}(\mathsf{r}',e)\sum_{\chi}\mathrm{eq}(\mathsf{s},\chi)a_{\chi}^{\gamma(e)}(S_{l-1}(e))`$, and likewise for the other two, which gives the new $\omega^{\gamma}$.

The last formula follows from $\tilde{O}(\mathsf{r},i)=\sum_e\mathrm{eq}(\mathsf{r},e)O(e,i)$ and linearity. ∎

The descent is easiest to see for $\kappa=2$. Bit $i$ of a field element $y$ is then $`b_i^{*}y+(b_i^{*}y)^2`$, so a claim on the bits of $f$ has the form $\langle A,f\rangle+\langle A',f\rangle^2=v$. The prover sends $v^{+}=\langle A',f\rangle$. That leaves two linear claims, $\langle A,f\rangle=v+(v^{+})^2$ and $\langle A',f\rangle=v^{+}$, which the challenge $\varrho$ combines into one. In general the descent takes $\log_2\kappa$ such rounds, of one field element each.

**Lemma 3 (descent).** The claim after step 5 is $`\sum_{t<\kappa}\mathrm{Fr}^t\langle A_{\Phi_t},f\rangle=v`$. Each round of step 6 keeps this form with half the terms, keeps a true claim true, and makes a false one true with probability at most $1/Q$.

*Proof.* Bit $i$ of an entry $y$ of $f$ is the trace $`\sum_t\mathrm{Fr}^t(b_i^{*}y)`$. A weight moves inside by the rule $`\omega\,\mathrm{Fr}^t(y)=\mathrm{Fr}^t(\mathrm{Fr}^{-t}(\omega)y)`$, and this gives the form of the claim.

In a round, let $\mathrm{lo}$ be the sum of the first $h$ terms, and $\mathrm{hi}$ the honest $v^{+}$. The old left side is $\mathrm{lo}+\mathrm{Fr}^h(\mathrm{hi})$. The new one is $`\mathrm{lo}+\varrho\,\mathrm{hi}`$, since $`A_{\Phi}`$ is $F$-linear in $\Phi$. So the new error is $(\mathrm{lo}+v+\mathrm{Fr}^h(v^{+}))+\varrho(\mathrm{hi}+v^{+})$. If both brackets vanish, the old claim is true. Otherwise at most one $\varrho$ makes the error zero. ∎

### Why the pins fix one vector

Analyses of folding usually call on *correlated agreement*: if many combinations of some words are close to the code, then the words themselves agree with codewords on a common set of positions ([Ben-Sasson et al.](https://eprint.iacr.org/2020/654)). With pins we need only the Johnson bound on list sizes, which is part (a) below, and a count. Three candidates that match the prover's answers without being collinear give a nonzero array that every pin misses. Random pins rarely allow many such triples, and so nearly all the matching candidates lie on one line. [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336) find a line by counting triples in this way, in the proof of their Theorem 4.1. Here the count runs over several pins, and names the line before the folding challenge is drawn.

**Lemma 4 (lists and lines).** Let $a_0^2>n(k-1)$ and $a_0\le n$, and put

```math
L=\left\lfloor\frac{n(a_0-k+1)}{a_0^2-n(k-1)}\right\rfloor.
```

- (a) At most $L$ arrays agree with a given oracle on $a_0$ or more positions.
- (b) Let $\mathcal{P}$ be a set of at most $QL$ pairs $(z,\mathsf{m})$ with $\mathsf{m}$ of height $h$, and take $s$ independent uniform pins of height $h$, where $h+n'\le n_v$. Given answers $(\alpha^0,\alpha^1)$ for each pin, a pair *survives* if $\zeta(\mathsf{m})=\alpha^0+z\alpha^1$ for all pins. A *line* is a map $\ell(z)=\ell^0+z\ell^1$ to arrays of height $h$. For an integer $D\ge 1$, the answers *admit* $\ell$ if at most $D$ values $z$ have a survivor other than $(z,\ell(z))$. Then, except with probability below $(QL/D)^3(n_v/Q)^s$ over the pins, every choice of answers admits a line.

*Proof.* (a) Take $L'$ such arrays, and for each an agreement set of exactly $a_0$ positions. Two arrays differ in some row, so their sets meet in at most $k-1$ positions. If $n_i$ of the sets contain position $i$, then by Cauchy–Schwarz

```math
(L'a_0)^2\le n\sum_in_i^2\le nL'(a_0+(L'-1)(k-1)),
```

which rearranges to $L'\le L$.

(b) Suppose that some answers admit no line. Then survivors occur at more than $D$ values $z$. Choose two survivors with different $z$, in at least $(D+1)D$ ways. Their line $\ell$ is not admitted, so we can choose a third survivor $`(z_3,\mathsf{m}_3)`$ off it in at least $D+1$ ways. For each pin, the affine maps $\zeta(\ell(z))$ and $\alpha^0+z\alpha^1$ agree at two points, and hence everywhere. So every pin vanishes on the nonzero array $`\mathsf{m}_3+\ell(z_3)`$.

The weights of a pin are distinct multilinear monomials, so a fixed triple of $\mathcal{P}$ has this property with probability at most $(n_v/Q)^s$. We have found more than $D^3$ triples that have it, out of at most $(QL)^3$, and Markov's inequality gives the bound. ∎

The next lemma applies this at every fold. It works backwards from the last row, which the queries force to agree with the folded oracle on $a$ positions. Each step back loses at most $d$ of them, so the agreement stays at or above the threshold $a_0$ of Lemma 4.

**Lemma 5 (level).** Take $a_0$ and $L$ as in Lemma 4, integers $d,D\ge 1$ and a real $\vartheta>0$. Put $n_v=R-1+n'$ and $a=a_0+Rd$. Suppose that $a-2Rd\ge k$, and that $(QL/D)^3(n_v/Q)^{s_i}\le\vartheta^i$ for all $i$. Then the level is a pinned opening. Its errors are those of the inner opening, together with

- $R\vartheta$ in round 0;
- $(n/d+D+2)/Q+R\vartheta$ at each fold;
- $((a-1)(1/n+2^{-64}))^q+1/Q$ at the query.

*Proof.* *Completeness.* The middle coefficient of the honest $h_i$ is $`\langle A_{i-1},\mathsf{m}_{i-1}\rangle`$, and $`h_i(z_i)=\langle A_i,\mathsf{m}_i\rangle`$. Pins and evaluation commute with folding.

*Luck.* Let $`\mathcal{P}_i`$ be the set of pairs $(z,\mathsf{m})$ such that $\mathsf{m}$ agrees with $`u_{i-1}^0+zu_{i-1}^1`$ on at least $a_0$ positions. It has at most $QL$ members by Lemma 4(a). It depends on $`u_0,z_1,\ldots,z_{i-1}`$, and the $s_i$ pins of height $R-i$ are uniform and independent of these. Let $B_i$ be the event that the conclusion of Lemma 4(b) fails for it. Once $u_0$ is fixed, $B_i$ depends only on the challenges of rounds $0,\ldots,i-1$, and has probability below $\vartheta^i$.

Definition 2 makes us blame a single round, so we blame the one in which the probability of $B_i$ jumps. Call the challenges *lucky* after round $t\ge-1$ if, for some $i>t$,

```math
\Pr[B_i\mid\text{challenges of rounds}\le t]\ge\vartheta^{i-1-t}.
```

They are not lucky at $t=-1$. By Markov's inequality, a round turns them lucky with probability at most $R\vartheta$. The challenges that do so are bad, and after one of them the later bad sets of this level are empty.

If the challenges are not lucky after round $i-1$, then $B_i$ has not occurred. In that case let $\ell_i$ be the first line, in some fixed order, that the answers at fold $i$ admit. We also read it as an array with halves $\ell_i^0$ and $\ell_i^1$. The pinned vector $`f^{*}`$ is the first $r$ rows of $\ell_1$, or 0 if round 0 was lucky.

*Bad folding challenges.* Say that $\ell_i$ *fits* if $\zeta(\ell_i^0)=\alpha^0$ and $\zeta(\ell_i^1)=\alpha^1$ for all pins. If it does not fit, then $\ell_i(z)$ matches the answers for at most one $z$. So at most $D+1$ values have a survivor, and these are the bad values of $z_i$. If it fits, let $I_i$ be its agreement set with $`u_{i-1}`$. Three kinds of value are then bad:

- the at most $D$ values with a survivor off the line;
- the values where $\ell_i(z)$ agrees with the folded oracle on more than $d$ positions outside $I_i$, of which there are at most $n/d$, because each such position agrees for at most one $z$;
- the at most two values where $h_i$ meets $`h_i^{*}`$, the honest polynomial for $\ell_i$, if the two polynomials differ.

*Bad queries.* Let $`g^{*}`$ be the inner pinned vector, and $I$ its agreement set with $u_R$. The challenge is bad if $`|I|<a`$ and all positions lie in $I$. Each draw hits a given position with probability at most $1/n+2^{-64}$, which gives the first term of the error. The challenge is also bad if all positions are present and some claim is false of $`g^{*}`$, but their sum is true. Given the positions, this has probability at most $1/Q$.

*Conclusion.* Take an accepted transcript that avoids all bad sets. The sum is true of $`g^{*}`$, so all the claims are. Hence all positions lie in $I$, and $|I|\ge a$. Put $`\ell_{R+1}=g^{*}`$ and $`I_{R+1}=I`$. Then the following hold for $i=R$:

- $`\ell_{i+1}`$ agrees with $u_i$ exactly on $`I_{i+1}`$, and $`|I_{i+1}|\ge a_0+id`$;
- $`\zeta_{\eta}(\ell_{i+1})=\alpha`$ for the pins of fold $i$;
- $`\langle A_i,\ell_{i+1}\rangle=v_i`$.

Suppose that they hold for some $i\ge 1$. Then $`(z_i,\ell_{i+1})`$ survives, and $z_i$ is not bad, so $\ell_i$ fits and $`\ell_{i+1}=\ell_i(z_i)`$. Hence $I_i$ is a subset of $`I_{i+1}`$ that misses at most $d$ of its positions. Next, $`h_i^{*}(z_i)=v_i=h_i(z_i)`$ forces $`h_i=h_i^{*}`$, and the middle coefficients give $`\langle A_{i-1},\ell_i\rangle=v_{i-1}`$. Last, for a pin $\eta$ of fold $i-1$, fitting gives $`\zeta_{\eta}(\ell_i)=\alpha^0+\eta_1\alpha^1=\alpha`$. So all three hold for $i-1$.

At the end of this induction $\langle A_0,\ell_1\rangle=v$. Since $A_0$ vanishes on the padding, $`\langle A,f^{*}\rangle=v`$. Moreover $\ell_1$ agrees with $u_0$ on all but at most $Rd$ positions of $I$. The extractor therefore gets $`g^{*}`$ from the inner extractor, computes $I$, and decodes each row of $u_0$ on $k+2Rd$ positions of $I$. There are at most $Rd$ errors among them, so the decoding is unique. ∎

For each level, extraction costs one encoding, one fold of the recorded columns and $r$ decodings, which is quasi-linear in $nr$.

### The verifier's work

The weight vector $`A_{\Phi_0}`$ is as long as all the instances together, so the verifier cannot afford to write it out. But within a class, the instances' weights differ only in one scalar, $\mathrm{eq}(\mathsf{r},e)$, inside the additive map $\Phi_0$. The following identity lets the verifier sum over the instances first. [Diamond and Posen](https://eprint.iacr.org/2024/504) use a tensor identity of this kind to pack bits into field elements.

**Lemma 6 (the verifier reads one circuit per class).** Let $\Phi$ be an additive map from an $F'$-vector space to $F$, where the field $F'$ has the $`\mathbb{F}_2`$-basis $`b'_a`$. For $\alpha_e\in F'$, $`\beta'_e\in F`$ and $`g_a=\sum_e\beta'_e\alpha_e[a]`$,

```math
\sum_e\beta'_e\Phi(\alpha_ey)=\sum_ag_a\Phi(b'_ay).
```

Hence, if $2^{\nu}=O(N)$, the verifier needs the following. A value of an additive map is computed from a table, with one addition for each input bit or fewer.

- $O(N(\kappa+\kappa_0+n_x))$ additions, $O(N)$ products, and the class of each kept statement.
- One evaluation of $\tilde{M}$, $O(\kappa_0^2)$ values of $\iota$, $O(\kappa^2)$ values of $\Phi_0$, and $O(\kappa_0^2+\kappa^2)$ products.
- For each class, one backward pass through the circuit, with a few operations per gate and per left operand, then $W$ values of one additive map and $O(W+\kappa^2)$ further products.
- For each pin and each queried position, $O(\sum_ir_i+k_J)$ products, and for each other round $O(\kappa)$ or fewer.

*Proof.* Write $`\alpha_e=\sum_a\alpha_e[a]b'_a`$ with bits $\alpha_e[a]$, and use additivity. With $\Phi=\iota$, $\alpha_e=\theta_e$ and $`\beta'_e=\mathrm{eq}(\mathsf{r},e)`$, the identity gives $\tilde{\Omega}(\mathsf{r},\cdot)$. The tables of $\alpha_e$ and $`\beta'_e`$ and the partial sums take $O(N)$ products. The updates of $\omega^{\gamma}$ do not depend on $N$: give each operand its weight, and pass the weights backwards through the XOR gates.

The weight vector of the opening is read only at the clear end, after every level has folded it. A level maps $A$ to a sum of its rows, in which row $\rho$ has the coefficient $\prod z_i$ over the zero bits of $\rho$. By alignment, the total coefficient of $`A_{\Phi_0}[eU+u'k_J+t]`$ is a product $`\beta'_e\beta''_{u'}`$. So entry $t$ of the folded vector is

```math
\sum_{\gamma}\sum_{u',i}\beta''_{u'}b_i^{*}\Psi_{\gamma}(\omega_{\kappa(u'k_J+t)+i}^{\gamma}),\qquad\Psi_{\gamma}(y)=\sum_ag_{\gamma,a}\Phi_0(b_ay),
```

where $`g_{\gamma,a}`$ is the sum $g_a$ for $\alpha_e=\mathrm{eq}(\mathsf{r},e)$, taken over the instances of class $\gamma$. Tabulating $`\Psi_{\gamma}`$ on a basis takes $\kappa^2$ products, and the sum takes $W+U$ more. Finally, the vectors $`(\xi^t)_t`$ and the pins are tensor products over the mixed-radix digits, so a level just multiplies each by a scalar. ∎

## D. Round-by-round knowledge

Once the pins have fixed the committed bits, a cheater can be wrong in only three ways. Some check bit is nonzero, some matrix claim is false, or a kept list differs from the statements in those bits. Unless a challenge is bad, each of these either fails a check or makes the claim after step 4 false. That claim then stays false all the way down to the opening, which catches it.

**Theorem 1 (round-by-round knowledge).** For every $\mathsf{par}$ that meets Hypothesis 1, the oracle proof is complete for every $\mathcal{K}$. It meets Definition 2 with bad sets that do not depend on $\mathcal{K}$, and with this conclusion: the extractor outputs bits $`w^{*}`$ such that $`V_0(x,\pi(w_e^{*}))=1`$ for every kept entry $(1,x)$ at an index $e$. The errors depend only on the format. They are those of Lemma 5 for each level, and the following.

| Challenge | Error |
| --- | --- |
| $(\omega_x,t',t_y)$, at the end of step 1 | $\max(m(\nu-\mu+1),\nu-\mu+n_y)/\vert F_0\vert$ |
| $t''$, in step 2 | $\mu/\vert F_0\vert$ |
| A round of step 3 | $2/\vert F_0\vert$ |
| $\iota$, at the end of step 3 | $1/Q$ |
| A round of step 4 or 5 | $2/Q$ |
| $(\alpha,\alpha')$ at the end of a layer, or a round of step 6 | $1/Q$ |

The list size $L$ appears in none of the errors in the table. It affects only how many pins Lemma 5 needs.

*Proof.* By Lemma 5 and induction from the clear opening, steps 1 and 7 form a pinned opening for $F^{NU}$. Let $`w^{*}`$ be the bits of its vector $`f^{*}`$, which are fixed before $\omega_x$ is drawn. A star marks the honest value of a message, computed from $`w^{*}`$. In particular $`v_{\sigma}^{*}=\mathrm{ps}(\hat{x}(w_{\sigma,\cdot}^{*}))`$ is the subtotal of the statements that $`w^{*}`$ holds in segment $\sigma$.

Since $\iota$ is additive and the $O(e,i)$ are bits, the true value of the sum in step 4 is

```math
\sum_{e,i}\Omega(e,i)\,O(e,i)=\iota\Big(\sum_e\theta_eO_e\Big)=\iota(Y^{*},\Upsilon^{\circ*},V_x^{*}).
```

This holds for any $`w^{*}`$, with Lemma 1(a) giving the middle entry. If all instances are consistent, then also $`Y^{*}=\sum_bM(b)\Upsilon(b)`$ and all the $\Delta_u$ vanish. Completeness now follows from Lemmas 2, 3 and 5.

For soundness, call a challenge of step 5 or 6 bad if the claim is false of $`w^{*}`$ before it, the check before it (if any) passes, and the claim is true after it. The earlier bad sets depend on which of three cases holds, and this is decided by $`w^{*}`$, $\mathsf{par}$ and $\mathsf{st}$. Sets that we do not name are empty, and so are all sets after a header that step 1 rejects.

*(a) A check fails:* $\Lambda S_j(e)\ne 0$ for some $e$, which does not depend on $z$. The $b_i$ are independent, so some table $\Delta_u$ is nonzero, and we fix the first. Step 4 restricts $`\tilde{\Delta}_u`$ one variable at a time, and a challenge is bad if it turns a nonzero restriction into zero. For halves $(\Delta',\Delta'')\ne 0$, the table $(1+X)\Delta'+X\Delta''$ vanishes for at most one $X$. The last challenge is also bad if $`\tilde{\Delta}_u(\mathsf{r})\ne 0`$ and the new claim is true. By Lemma 2 its left side is then a nonconstant affine function of $`\omega_{\Lambda,u}`$, so this adds $1/Q$. Off these sets the claim after step 4 is false.

In the other two cases all the $\Delta_u$ vanish. Let

```math
\delta=(Y+Y^{*},\Upsilon^{\circ}+\Upsilon^{\circ*},V_x+V_x^{*})
```

be the error in the three claimed sums. The map $\iota$ is bad if $\delta\ne 0$ and $\iota(\delta)=0$, and a challenge of step 4 is bad if it turns a false claim true. Off these sets, $\delta\ne 0$ makes the claim after step 4 false.

*(b) The checks hold, but a matrix claim is false.* The defects $`y_c(w_e^{*})+\sum_bM(b)\Upsilon_c(w_e^{*};b)`$ form a nonzero table over $(e,c)$. Restricting its extension at $(t',t_y)$ leaves a table over $\sigma$, and that challenge is bad if this table is zero. Next, $t''$ is bad if the table is nonzero and its extension vanishes there. The degrees are $\nu-\mu+n_y$ and $\mu$. Off these sets $`Y^{*}\ne\sum_bM(b)\Upsilon(b)`$.

A round of step 3 is bad if it turns a false claim true. If the sealer sends $`Y=Y^{*}`$, the sumcheck starts false and so ends false, with $`v\ne\tilde{M}(z)\Upsilon^{\circ*}`$. The check of step 3 then forces $`\Upsilon^{\circ}\ne\Upsilon^{\circ*}`$. So $\delta\ne 0$ whichever $Y$ is sent.

*(c) All instances are consistent.* Call a segment $\sigma$ *wrong* if its list is present and differs from $`\hat{x}(w_{\sigma,\cdot}^{*})`$. Then $`\mathrm{ps}(\mathbf{x}_{\sigma})+v_{\sigma}^{*}`$ is a nonzero polynomial of degree at most $\nu-\mu+1$ in $(\omega_x,t')$. That challenge is bad if the polynomial vanishes for any wrong segment, kept or not. The challenge $t''$ is bad if the vector of subtotals sent differs from $`v^{*}`$ and yet $`V_x=V_x^{*}`$. Off these sets, if a kept segment is wrong, the statement check forces $`v_{\sigma}\ne v_{\sigma}^{*}`$, and so $\delta\ne 0$.

Now take an accepted transcript that avoids all bad sets. The opening gives $`\langle A_{\Phi_0},f^{*}\rangle=v`$, and its extractor outputs $`f^{*}`$. So the claim after step 4 was true, case (c) holds, and no kept segment is wrong. A kept entry $(1,x)$ therefore equals $`\hat{x}(w_e^{*})`$, and $`w_e^{*}`$ is consistent for $`\gamma_{\sigma}=\mathrm{cl}(x)`$. Apply Hypothesis 1(a). ∎

Our chain of levels ends by sending a vector in the clear. [The deep pin](../short-proofs/deep-pin.md), which singles out a candidate with one very long pin, can stand in for the end of the chain and save a few kB. We use that page's letters with a bar where they clash with ours. Its word has $\bar{n}$ columns over a field $\bar{F}$, and its arrays $\Omega$ have entries in an extension $\bar{K}$ of degree $\bar{D}$.

**Fact 1 (a shorter end).** Take parameters of the deep pin's oracle proof with $\bar{K}=F$ and $`\bar{s}_0<\bar{D}`$, and number the entries of its arrays by $[0,k)$. Commit by its steps 1 and 2, without the challenge $\tau$. Open a claim $(A,v)$ by its steps 6 to 8, with $B=A$ and $y=v$, with $\bar{q}$ positions drawn as in our levels, and with a verifier that rejects on reading an absent column. This meets Definition 3 for $F^k$, except that an honest prover is rejected on repeated positions and degenerate points. The errors are $`\varepsilon_{\mathrm{pin}}`$ at the word, $`(2\bar{k}_1-2+\bar{s}_0)/|K'|`$ at the fold, $`\varepsilon_{\mathrm{proj}}`$ at the residue and $`\prod_{i=1}^{\bar{q}}(\bar{a}-i)(1/\bar{n}+2^{-64})`$ at the rows. So it may replace the clear opening in all soundness statements here, with these four errors added to those of Theorem 1.

*Proof.* Let $\mathcal{P}$ be the word with absent columns read as zero, which is a function of the oracle. In this proof Theorem 1 and Lemma 4 are those of the deep pin. The first bad set is $`\mathcal{B}_{\mathrm{pin}}`$ of Theorem 1, which depends only on $\mathcal{P}$. After a challenge in it, put $`f^{*}=0`$ and leave the later sets empty. Otherwise at most one heavy candidate $`\pi^{*}`$ survives the answer $y_0$. Put $`f^{*}=\Omega(\pi^{*})`$, or 0 if there is none. Either way the commit phase fixes $`f^{*}`$.

Lemma 4 holds for every array $B$, and Theorem 1(b) for every claim, so $A$ may be any vector and may depend on everything before it. The bad $\zeta$ are the roots of $\Psi$, if $`\pi^{*}`$ exists and $\Psi\ne 0$. A $\zeta$ of lower degree is rejected, and after any other the bad projections are $`\mathcal{B}_{\mathrm{proj}}`$. Let $\mathrm{Pass}$ be the points of $\mathcal{P}$ at which the response agrees. The bad queries are the tuples of distinct positions in $\mathrm{Pass}$, if $`|\mathrm{Pass}|<\bar{a}`$. These sets read only $A$ and the opening's own messages and challenges.

Take an accepted transcript that avoids them. Its positions are distinct and present, so there $\mathcal{P}$ has the values that the verifier read, and they lie in $\mathrm{Pass}$. Hence $|\mathrm{Pass}|\ge\bar{a}$. By Theorem 1(b), $`\pi^{*}`$ exists, its defect is zero, and that page's extractor, run on $\mathcal{P}$, outputs $`\Omega(\pi^{*})`$ in polynomial time. Lemma 4(c) and the check $\mathrm{top}(y')=h(\zeta)$ give $\Psi(\zeta)=0$, so $\Psi=0$. Lemma 4(b) and the check $\sum_jh(\zeta_j)=v$ then give $`\langle A,f^{*}\rangle=v`$. The proof of our Lemma 5 uses no more than this of its inner opening. ∎

In the compiled seal the word is one more Merkle tree, and an honest sealer skips the nonces that give repeated positions or degenerate points.

## E. Compilation

We compile the oracle proof as [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) do: each oracle becomes a Merkle tree, and each challenge is a hash of the transcript so far. The analysis is simplest if every input to $G$ says exactly where in a seal it belongs. From a challenge in the record of queries, we can then follow the digests back and read off the transcript that it answers. A successful cheater must have left either a collision or a bad challenge in that record.

### The hashes of a seal

All the hashes of a seal form one rooted tree, whose structure depends only on the format. Its root is the last challenge, and the earlier rounds and their Merkle trees hang below it. Each input of $G$ carries a *tag*, an injective encoding of the network, the name of a format and a vertex of that format's tree. The tag fixes the layout of the input, which has one *slot* for each child of the vertex, holding a digest. Each value of $G$ is uniform, and its *digest* is a fixed part of it. An input of any length counts as one query.

- A *list* vertex hashes $`\mathbf{x}_{\sigma}`$ to a digest $`X_{\sigma}`$.
- A *column* vertex hashes one column of a level's oracle, and *node* vertices form a binary tree over the columns of the level.
- The *parameter* vertex hashes $\mathsf{par}$.
- The *absorb* vertex of round $i$ hashes the clear part of message $i$. It has slots for the challenge vertex of round $i-1$ and for any Merkle root sent in this round. In the first round it has slots for $\mathsf{par}$ and all the $`X_{\sigma}`$.
- The *challenge* vertex of round $i$ has a slot for that absorb vertex, and a nonce. Its value has three independent parts: a test, the digest and the challenge. A long value is read in several pieces, on the same input.

The last three kinds are the *transcript* vertices, and we call their digests *links*. Lists and Merkle trees have digests of $\lambda$ bits, and links have $\lambda'\ge\lambda$ bits. Links are never sent, so lengthening them costs no bytes. Put $p=2^{-\lambda}$ and $p'=2^{-\lambda'}$.

The test is the grinding. It asks that a 64-bit integer be below $\lfloor 2^{64-g_i}\rfloor$, for a real $g_i\ge 0$, and the sealer tries nonces until it passes. One attempt both passes and gives a bad challenge with probability at most $2^{-g_i}\varepsilon_i$. Let $\varepsilon$ be the largest such product, over all formats and rounds.

The seal holds the messages, the nonces, and the opened columns with their Merkle siblings. It omits $\mathsf{par}$, which a verifier hashes once. For a kept segment it also omits $`X_{\sigma}`$ and $`v_{\sigma}`$, which the verifier computes from the list and hashes at their places in the transcript. The verifier recomputes every hash, requires all tests to pass and all digests to match, and runs the checks of Section B. To cut a segment, $\mathrm{Cut}$ simply writes $`(X_{\sigma},v_{\sigma})`$ into the seal.

### Reading transcripts from a database

A *database* $\Gamma$ is a partial function from inputs to values, such as a classical log of queries. The *walk* from an input $\mathsf{z}$ assigns inputs to vertices, beginning with $\mathsf{z}$ at its own. For each slot of an assigned input, it looks for an entry with the child's tag and that digest, and assigns the entry if there is exactly one.

Let $\mathsf{z}$ be an input at a challenge vertex. If its walk assigns all the transcript vertices below it, the walk defines a prefix of the oracle proof, in which unassigned columns and lists are absent. Theorem 1 gives this prefix a bad set, which we take to be empty if its $\mathsf{par}$ fails Hypothesis 1. We use three predicates of a database.

- $`\mathsf{g}_{\mathsf{z}}`$ says that $\mathsf{z}$ is an entry, its prefix is defined, its test passes and its challenge is bad.
- $\mathrm{CL}$ says that two entries share their tag and digest.
- $`\mathrm{Bad}=\mathrm{CL}\vee\bigvee_{\mathsf{z}}\mathsf{g}_{\mathsf{z}}`$.

A new entry can make a database bad by being a bad challenge, by colliding, or by filling a hole under an older challenge. The following three facts bound all of these. In each we add a pair $(\mathsf{x},y)$ to a database $\Gamma'$ that does not hold $\mathsf{x}$.

- (i) $`\mathsf{g}_{\mathsf{x}}(\Gamma'+(\mathsf{x},y))`$ holds for a fraction at most $\varepsilon$ of the values $y$, since the walk from $\mathsf{x}$ does not read $y$.
- (ii) For $\mathsf{z}\ne\mathsf{x}$, the new pair changes $`\mathsf{g}_{\mathsf{z}}`$ only if $\mathsf{z}\in\Gamma'$ and $y$ has the one digest that the walk from $\mathsf{z}$ names at the tag of $\mathsf{x}$. That digest depends only on entries at the vertices above.
- (iii) Each entry of $\Gamma'$ forbids at most one digest: its own if it has the tag of $\mathsf{x}$, and otherwise the one in its slot for that tag. If $y$ avoids these digests, neither $\mathrm{CL}$ nor any $`\mathsf{g}_{\mathsf{z}}`$ with $\mathsf{z}\ne\mathsf{x}$ changes.

### Quantum queries beside classical ones

Honest sealers hash an enormous amount, up to $2^{62.3}$ times in fifty years at the high budget. Counted as quantum queries, that would use up more than half of the $2^{63.0}$ that our bound allows in P1. So we count the two kinds separately.

A *run* holds all the parties, a quantum work register and a *history*, a list that is only appended to and afterwards only read. Every step appends a tick, so a history determines the history before each earlier step. The type of each step is a function of the history, and there are three types.

- A *free step* is an isometry that does not touch $G$.
- A *quantum query* maps $|\mathsf{x},y\rangle$ to $|\mathsf{x},y\oplus G(\mathsf{x})\rangle$.
- A *recorded call* is a classical query. It reads $\mathsf{x}$ from the history and appends $G(\mathsf{x})$.

A $(T,C)$ run has at most $T$ quantum queries and $C$ recorded calls on every history, in any adaptive order. The queries of verifiers and honest sealers are recorded calls.

The model covers reading one piece of a long value. A quantum query does so with the other pieces of its response in uniform superposition. A recorded call may append the whole value to a part of the history that nobody reads.

Quantum queries cannot be logged, but the *compressed oracle* of [Zhandry](https://eprint.iacr.org/2018/276) keeps a database in superposition. Give each input a *cell*, spanned by its possible values and one more vector $\perp$. Instead of sampling $G$, start every cell in the uniform superposition $\varphi$ of its values. We want such an untouched cell to read as empty, so we conjugate every unrecorded cell by the reflection that swaps $\varphi$ and $\perp$:

```math
\mathsf{S}=1-\mathsf{n}\mathsf{n}^{*},\qquad\mathsf{n}=\varphi-\perp.
```

Here a star is the adjoint. A basis state of the cells is now a database, whose entries are the cells that do not hold $\perp$. It starts empty, and recorded pairs are always entries.

In the Fourier basis of its response, a quantum query is block diagonal in the history, the input and the character. On a block it is either a sign, or $\mathsf{V}=\mathsf{SOS}$ on one unrecorded cell, where $\mathsf{O}$ multiplies the values by a nontrivial character and fixes $\perp$. A recorded call at a new input applies $\mathsf{S}$ to the cell and copies its content. Each step touches one cell, so a database has at most as many entries as there were oracle steps.

Before conjugation no cell holds $\perp$. So afterwards each unrecorded cell is *physical*, meaning that $`\varphi^{*}`$ applied to it gives zero. It stays so when we project the history, the input, the character and the other cells on basis states. Since $\mathsf{V}\varphi=\varphi$, the operator $`\hat{\mathsf{V}}=\mathsf{V}-\varphi\varphi^{*}`$ is a self-adjoint contraction that equals $\mathsf{V}$ on physical vectors. We read predicates as projectors, and write $\langle\cdot\rangle$ for the expectation in the current state.

The next two lemmas, and the way we combine them, follow our [quantum bounds from one proof layer to the ledger](../quantum-proofs/quantum-layer-ledger-bounds.md). The first limits the amplitude that one step can leak into or out of a small set of values.

**Lemma 7 (one cell).** Let $P$ project on a set of values of density at most $\delta$. The following hold with any environment.

- (a) $\Vert P\mathsf{S}(1-P)\Vert^2=\Vert(1-P)\mathsf{S}P\Vert^2\le 2\delta$.
- (b) $\Vert P\hat{\mathsf{V}}(1-P)\Vert^2=\Vert(1-P)\hat{\mathsf{V}}P\Vert^2\le 3\delta$.
- (c) For physical $\psi$, $\Vert P\mathsf{V}(1-P)\psi\Vert^2\le(2\delta+4\delta^2)\Vert\psi\Vert^2$.
- (d) For physical $\psi$, $P\mathsf{S}\psi=P\psi+P\varphi\otimes\psi_0$, where $`\psi_0=\perp^{*}\psi`$.

*Proof.* Put $\chi=\mathsf{O}\varphi$. The vectors $\chi,\varphi,\perp$ are orthonormal, and $\Vert P\varphi\Vert^2=\Vert P\chi\Vert^2\le\delta$.

(a) We have $`P\mathsf{S}(1-P)=-P\varphi\,\mathsf{n}^{*}(1-P)`$ and $\Vert\mathsf{n}\Vert^2=2$.

(b) From $\mathsf{On}=\chi-\perp$ and $`\mathsf{n}^{*}\mathsf{On}=1`$ we get

```math
P\mathsf{V}=P\mathsf{O}-P\varphi(\chi-\varphi)^{*}-P\chi(\varphi-\perp)^{*},\qquad P\hat{\mathsf{V}}=P\mathsf{O}-P\varphi\,\chi^{*}-P\chi(\varphi-\perp)^{*},
```

and $P\mathsf{O}(1-P)=0$. Let $a_1$ and $a_2$ be the norms of the images of a unit vector under $`\chi^{*}`$ and $`(\varphi-\perp)^{*}`$. Then $a_1^2+a_2^2/2\le 1$, so $a_1+a_2\le\sqrt{3}$.

(c) With $\psi'=(1-P)\psi$,

```math
P\mathsf{V}\psi'=-P\varphi\,\chi^{*}\psi'+P\chi\perp^{*}\psi'+(P\varphi-P\chi)\varphi^{*}\psi'.
```

The first two terms together have norm at most $`\sqrt{2\delta}\,\Vert\psi'\Vert`$. Since $\psi$ is physical, $`\varphi^{*}\psi'=-\varphi^{*}P\psi`$, so the third has norm at most $2\delta\Vert P\psi\Vert$. Use Cauchy–Schwarz.

(d) For physical $\psi$ we have $`\mathsf{n}^{*}\psi=-\psi_0`$. ∎

The second lemma adds up these leaks. The tenth quantum query, say, may come at different times on different histories, but it comes at most once on each. Leaks on different histories are orthogonal, so all the tenth queries together cost no more than one.

**Lemma 8 (unrolling).** Let $\zeta_0=0$ and $`\zeta_t=\mathsf{X}_t\zeta_{t-1}+\sum_{\iota}\epsilon_{t,\iota}`$, where the $`\mathsf{X}_t`$ are contractions that keep the earlier history, and $\iota$ sorts the errors $`\epsilon_{t,\iota}`$ into *groups*. Suppose that $`\epsilon_{t,\iota}`$ lies in a predicate $`E_{t,\iota}`$ of the history before step $t$, and that no history satisfies two predicates of the same group. Then

```math
\Vert\zeta_t\Vert\le\sum_{\iota}\Big(\sum_{t'}\Vert\epsilon_{t',\iota}\Vert^2\Big)^{1/2},
```

and $`\sum_t\langle E_{t,\iota}\rangle\le 1`$ along a run, for each group.

*Proof.* Write $`\zeta_t=\sum_{\iota}\Xi_{t,\iota}`$ with $`\Xi_{t,\iota}=\mathsf{X}_t\Xi_{t-1,\iota}+\epsilon_{t,\iota}`$. The first summand lies in the union of the earlier $`E_{t',\iota}`$, which excludes $`E_{t,\iota}`$, so the squared norms add. The last claim holds because the events are disjoint. ∎

### The extraction bound

**Theorem 2 (extraction).** In a $(T,C)$ run of the extraction game, the adversary wins with probability at most $\mathcal{E}(T,C)$, for any number of seals, formats, parameter strings and statements. Here

```math
\mathcal{E}(0,C)=C\varepsilon+C^2p/2,
```

and for $T>0$, with $\bar{T}=T+C$,

```math
\mathcal{E}(T,C)=\frac{8}{9}(1+\bar{T}p)^2\bar{T}^3p+\Big(T\sqrt{\max(2\varepsilon+4\varepsilon^2+3\bar{T}p',3\bar{T}p)}+\sqrt{C\varepsilon}+C\sqrt{2\bar{T}p}\Big)^2.
```

If $T=0$, the bound also holds for an extractor that runs at each verification, on the log so far.

The first term of the quantum bound is for collisions. With long digests and small $\varepsilon$, the rest is about $(T\sqrt{2\varepsilon}+\sqrt{C\varepsilon})^2$. So quantum queries get Grover's quadratic advantage in the search for a bad challenge, while recorded calls count only linearly, however the two are interleaved.

The terms in $p$ do not make that distinction. For $T$ far below $C$ they come to about $2.9C^3p$, so even at $T=1$ the bound [reaches 1/2](../../code/recursion/flat-block-seal/mixed_bounds.out) at $C=2^{84.5}$ in P1 and $2^{127.2}$ in P2. This is a loss of the proof. For collisions alone, [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) (Theorem 6.1) show that the best success probability has order $(C^2+CT^2+T^3)p$.

A second bound recovers part of the loss. The proof below uses only that $\mathrm{Bad}$ is unlikely, and facts (i) and (iii) give the hypothesis of Lemma 5 of [the quantum bounds from one proof layer to the ledger](../quantum-proofs/quantum-layer-ledger-bounds.md). With $a=T\sqrt{3(\varepsilon+\bar{T}p)}$ and $b=\sqrt{C\varepsilon}$, that lemma gives

```math
\sqrt{\Pr[\mathrm{Bad}]}\le a+2\sqrt{ab}+4.24\,b+\Big(C\bar{T}p+2\sqrt{CT\bar{T}p}\Big)^{1/2},
```

so for $T>0$ we may take the lesser of the two bounds as $\mathcal{E}(T,C)$, here and in Theorem 3. In P1 the second reaches 1/2 at $C=2^{122.0}$, $2^{110.0}$ and $2^{95.5}$ for $T=1$, $2^{32}$ and $2^{60}$. In P2 it does so at $2^{189.8}$, $2^{160.0}$ and $2^{140.0}$ for $T=1$, $2^{60}$ and $2^{100}$.

*Proof of Theorem 2.* *Extraction succeeds off $\mathrm{Bad}$.* The extractor measures the database $\Gamma$, which commutes with reading the history and the work register. Let $\Gamma\notin\mathrm{Bad}$, and take an accepted seal. The verifier's queries are recorded, so they are entries, and from the root down each is the only match for its slot. Hence the walk from the root gives a transcript with the verifier's $\mathsf{par}$, messages, challenges, kept lists and opened columns, and this transcript is accepted. The walk from the verifier's input at round $i$ is part of that walk, and gives the $i$-th prefix. All tests pass, so no challenge is bad, and Theorem 1 applies.

*The classical case.* Each new value is uniform. By facts (i) and (iii), call number $s$ takes a database from outside $\mathrm{Bad}$ to inside with probability at most $\varepsilon+(s-1)p$. The sum over $s$ bounds the probability that the log is ever in $\mathrm{Bad}$.

*Quantum runs.* Let $\psi_t$ be the state after step $t$. Free steps, recorded calls at inputs that are already recorded, and blocks on which a query is a sign all commute with the predicates of the database. In each use of Lemma 8 below, they take $\mathsf{X}$ to be the step itself and add no error.

*Collisions.* Apply Lemma 8 to $`\zeta_t=\mathrm{CL}\,\psi_t`$. Consider oracle step number $s$, on a block that also fixes the other cells. There $\mathrm{CL}$ is either 1 or a set $P$ of density $\delta\le(s-1)p$. Take $\mathsf{X}=P\mathsf{V}P$ for a quantum query, and $P\mathsf{S}P$ followed by the copy for a recorded call. By Lemma 7(c) and (a), the error has squared norm at most $2\delta(1+\delta)^2$ times the *weight* of the block, meaning the squared norm of the state's part in it. Group the errors by $s$. Since $`\sum_{s\le\bar{T}}\sqrt{s-1}\le\frac{2}{3}\bar{T}^{3/2}`$, we get $\Pr[\mathrm{CL}]\le\frac{8}{9}(1+\bar{T}p)^2\bar{T}^3p$.

*Bad challenges.* Apply Lemma 8 to $`\zeta_t=\mathsf{g}_{\mathsf{z}}\psi_t`$ for each $\mathsf{z}$, and then the triangle inequality in $\ell_2$ over $\mathsf{z}$. This bounds the square root of $`\sum_{\mathsf{z}}\Pr[\mathsf{g}_{\mathsf{z}}]`$ by a sum over groups, in which each group contributes the root of its squared errors, summed over $\mathsf{z}$ and time. Blocks again fix the other cells, and three kinds of group give the three terms in the bracket.

- *Quantum query number $i$,* which makes $T$ groups. On a block with input $\mathsf{z}$, the predicate $`\mathsf{g}_{\mathsf{z}}`$ is a set $P$ of density at most $\varepsilon$ by fact (i). Take $\mathsf{X}=P\mathsf{V}P$, and Lemma 7(c) bounds the error. On a block with input $\mathsf{x}\ne\mathsf{z}$ it is $P$ or $1-P$, where by fact (ii) $P$ is a possibly empty set of values with one digest. Its density is at most $p'$ if $\mathsf{x}$ is at a transcript vertex, and at most $p$ in any case. Here take $`\mathsf{X}=\mathsf{g}_{\mathsf{z}}\hat{\mathsf{V}}\mathsf{g}_{\mathsf{z}}`$. By Lemma 7(b) the squared error is at most three times that density times the weight, and it is zero unless $\mathsf{z}$ is an entry. Blocks are orthogonal and have fewer than $\bar{T}$ entries. So, summed over $\mathsf{z}$, a block contributes at most $2\varepsilon+4\varepsilon^2+3\bar{T}p'$ times its weight if its input is at a challenge vertex, and at most $3\bar{T}p$ times its weight otherwise.
- *The call that first records $\mathsf{z}$,* which makes one group. By Lemma 7(d), $\mathsf{X}$ is the copy, and the squared error is at most $\varepsilon$ times the weight. Summed over $\mathsf{z}$ and time, the weights are at most $C$.
- *Recorded call number $i$, at a new input $\mathsf{x}\ne\mathsf{z}$,* which makes $C$ groups. Take $`\mathsf{g}_{\mathsf{z}}\mathsf{S}\mathsf{g}_{\mathsf{z}}`$ followed by the copy. Lemma 7(a) and fact (ii) give $2\bar{T}p$ after summing over $\mathsf{z}$. ∎

The extractor of Theorem 1 reads no list, so its output depends only on the history and the cells of the Merkle trees, whose values are single digests. Their joint distribution does not depend on how the pieces of a long challenge are bundled into cells, so the extractor can simulate one cell per piece.

## F. The ledger

A seal is only evidence, and Theorem 2 turns it back into the wallet proofs that it stands for. So an attacker who wins one of our ledger games with seals can win it without them, unless extraction fails.

**Theorem 3 (sealed ledgers).** Take any concrete $H_0$, a sealed game in which every parameter string in force meets Hypothesis 1, and any adversary $\mathcal{A}$ that offers at most $N_s$ seals as evidence. There is an explicit adversary $\mathcal{B}$ in the unsealed game with

```math
\Pr[\mathcal{A}\text{ wins}]\le\Pr[\mathcal{B}\text{ wins}]+\mathcal{E}(T,C),
```

where $T$ counts the quantum queries of $\mathcal{A}$ to $G$, and $C$ the classical queries of $\mathcal{A}$ and of the verifications. The adversary $\mathcal{B}$ runs $\mathcal{A}$ once, simulates $\bar{T}$ oracle steps and indexes their record. Besides that it makes $u\le N_st_E$ classical steps, where $t_E$ is the longest time, over the parameter strings in force, to verify one seal and extract from it. If $T=0$, the same holds for games in which the challenger learns verdicts on evidence during the run, and outputs a bit. There $N_s$ counts the verdicts on seals.

*Proof.* $\mathcal{B}$ simulates the compressed oracle, relays the messages, verifies the seals that are offered under a parameter string in force, measures the database and sorts it by tag and digest for the walks. It outputs $\mathsf{out}$, with the extracted wallet proofs in place of the seals as evidence. The challenger's steps are free steps and the simulation is exact, so $\mathsf{out}$ and the challenger's state have their real distribution. Unless extraction fails, valid evidence becomes valid evidence, and the winning predicate does not read it.

For $T=0$, keep the log sorted as it grows, extract at each verdict, and submit empty evidence whenever a seal is not valid evidence. All verdicts agree until the log enters $\mathrm{Bad}$. ∎

The games read the chain without $G$, so block headers and proof of work must use another function or another domain. Properties that rest on an honest majority per unit of time do not transfer, since $\mathcal{B}$ is slower than $\mathcal{A}$.

### The reduction's running time

Because $H_0$ is a concrete hash, the theorem is useful only as far as $\mathcal{B}$ is fast. The error depends on $N$, $K$ and $N_s$ only through the verifiers' queries, which count in $C$, but the time $u$ has the factor $N_s$. With one seal per range of blocks, we estimate that $u$ is about the honest sealers' own work. A game that lets the adversary list further seals for free allows more.

Simulating $G$ takes a table lookup per query if $T=0$. Otherwise a step costs about the length of the longest input times a logarithm, given $\bar{T}$ cells of *quantum RAM*, memory that can be addressed in superposition. The layout of the database must not depend on the order of insertion, and Lemma 17 of [the page on encrypted witnesses](registered-escrow-leaves.md) builds such a store from exact rotations. The memory is large. The columns alone that the main case hashes in fifty years [take](../../code/recursion/flat-block-seal/mixed_bounds.out) $2^{62.1}$ to $2^{62.8}$ bytes, or 5 to 8 million TB. They are classical data, but the simulation looks up every quantum query among them.

Without quantum RAM, each quantum query scans up to $\bar{T}$ entries. Suppose that an entry has $2^9$ bits and a call of $H_0$ takes $2^{16}$ gates. The scans then cost as much as $2^{62}$ such calls when $T$ is near $2^{35}$, or near $2^{10}$ once the database holds fifty years of honest work at the middle budget. So Theorem 2, which counts only queries, needs no quantum RAM, but a useful quantum bound on the ledger does.

### From wallet proofs to spends

Theorem 3 leaves us in the unsealed game, where each wallet proof is a Fiat–Shamir proof under the concrete hash $H_0$. For now, take wallet proofs that are not themselves recursive. To extract their witnesses we model $H_0$ as a random oracle too, which for BLAKE3 includes [its keyed calls](../systems/hash-modes.md). This is a separate step, since the seal's circuit computes $H_0$, and the barrier of [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) stands in the way of one model for both. Still, we invoke the random-oracle heuristic only twice, where recursion invokes it once for the wallet proofs and once for every level above them. And the matrix claims are decided under $G$, so we assume nothing about accumulating them under $H_0$.

Adding the two bounds is heuristic bookkeeping, but it shows where the margin goes. We [compute the totals](../../code/recursion/flat-block-seal/security_curves.py) in P1, with free quantum RAM and without the terms of the ledger's own security argument. Against $t$ classical queries, Theorem 2 of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) has the error $t\varepsilon+t^2/2^{257}$. The total reaches 1/2 at $2^{125.8}$ queries to each hash, against $2^{126.7}$ for the seal alone.

Against $t$ quantum queries that theorem has an error of about $10t^2\varepsilon$. If we charge every step of $\mathcal{B}$ as such a query, then the honest work and the extraction time $u$ count too. Take $u$ equal to the sealers' work. Over fifty years, or $2^{24.3}$ blocks, the two come to $2^{60.3}$ at the middle budget. The total is then about

```math
\big(10(T+2^{60.3})^2+2T^2\big)\varepsilon,
```

where $T$ counts the attacker's steps, its queries to both hashes among them. This is already 0.06 at $T=0$, and reaches 1/2 at $T=2^{61.1}$. At the high budget the two come to $2^{63.3}$, and the total is vacuous: even at $T=0$ it passes 1/2 within twenty years.

The figures for the middle budget are [sensitive to this count](../../code/recursion/flat-block-seal/mixed_bounds.out). If $u$ is twice the sealers' work they become 0.13 and $2^{60.7}$, and from about five times that work the total is vacuous. The count also leaves out the honest wallets, which matter at the highest load. At 0.18 s a proof they add $2^{59.7}$ steps, and the figures become 0.16 and $2^{60.6}$. A bound for the wallet proof that had the form of our Theorem 2, and priced classical steps apart, would make the total reach 1/2 at $T=2^{62.5}$.

A wallet that spends an old note absorbs a sync proof, so its own proof is recursive. Theorems 1 to 3 cover such proofs, with $n_y=2$, but their unsealed game stays heuristic and the totals above do not apply. Such proofs need the 1,679-call verifier of Section I. Our BLAKE3 wallet proof also has no form that is both hiding and recursive.

### Choosing a real hash for G

Replacing $G$ by a real hash is the other heuristic step. We have not proved Theorem 2 for an iterated hash, which would add terms for collisions in its chaining value. [Our analysis of SHA-256 as a seal's oracle](../systems/seal-oracle-steps.md) treats that step for a related seal.

The seal derives wires that it never commits, and so does the protocol that [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack. At depth 4 or 8 most of the hash's gates are uncommitted, and even with every hash gate committed, three layers of field products are not. Their attack uses a circuit that computes the challenge hash, so a registered $\mathsf{par}$ must not compute the hash chosen for $G$. Correctness of the circuit does not ensure this. Their Theorem 2 adds a backdoor to a circuit and keeps the function that it computes. The added depth is about that of the hash and the commitment. So with a real hash the attacker cannot be left to choose $\mathsf{par}$, as it may in our extraction game.

The same authors suggest circuits too weak to compute the hash, in depth or degree, and leave open whether that gives security. Ours have 4 to 10 layers of products, and one SHA-256 compression has 64 rounds. Such a limit says nothing of programs in $\mathsf{par}$ that generate the circuit and $M$, which are the route of [Fenzi's](https://eprint.iacr.org/2026/1838) attack. The remedy proved there is to hash what the programs generate, in place of the programs.

## G. Cuts, privacy and distribution

### Cuts

A seal takes many minutes to make. By the time it is ready, some of its transactions may conflict with others that have reached the chain. Cuts let the rest go through.

**Proposition 1 (cuts).**

- (a) If a seal is accepted for $\mathcal{K}$, its cut to any subset of $\mathcal{K}$ is accepted, and Theorem 2 covers it. The payee cannot be cut.
- (b) Suppose that we weakened the protocol, so that the subtotal of a cut segment $\sigma$ could be chosen after $t''$, or were not hashed before it. Whenever $\mathrm{eq}(t'',\sigma)\ne 0$, a prover with consistent instances would then pass with any kept lists that have the right classes and zero entries at $e\ge N$.
- (c) Take two seals whose tests all pass, whose digests all match, and whose verifiers make the same query at the root vertex. Unless their queries satisfy $\mathrm{CL}$, the checks of steps 3 to 7 give the same verdict on both.

*Proof.* (a) The transcript, which includes the payee, is unchanged, and some checks are dropped.

(b) Solve $`\tilde{v}(t'')=V_x^{*}`$ for the cut subtotal, and run the rest honestly.

(c) From the root down, each slot has one match among the queries of both verifiers. So they read equal parameters, messages and challenges, and hence equal positions, Merkle roots and opened columns. Those checks read nothing else. ∎

Cutting a segment costs $(\lambda+\kappa_0)/8$ bytes and an index, 57 bytes in all in P1 and at least 89 in P2. But segments are coarse, and at the highest load they hold 1,024 entries each. There we need an *entry cut*, which keeps the segment and replaces one body by its digest, circuit identifier and index. This costs about 35 bytes in P1, or 51 in P2. At that load the main case has room for 222 entry cuts under its size limit. To remove as many scattered conflicts by segments, we would have to cut [about 115 of the 147](../../code/recursion/flat-block-seal/derived.out) in use.

Anyone who holds the list can undo a cut, and a miner can cut entries to censor them or to withhold their fees. Cuts also let an attacker turn one invalid seal into many for free, all of which pass the grinding tests and Merkle paths. So validators must cache their verdicts on steps 3 to 7 under the root input, once the digests match, as part (c) allows. Each variant still costs them the hashing and the statement check.

### Privacy

The seal need not be zero knowledge. It shows no more than the bodies and wallet proofs that wallets send out, mined or not, so it is enough that these could all be published.

**Proposition 2 (privacy).** Let wallets send sealers, miners, validators and observers nothing but bodies and wallet proofs, and let these parties depend on the wallets' secrets only through them. Then their joint view of the sealed ledger is produced exactly by a simulator that queries $G$ and exchanges messages with the wallets: it receives each body and wallet proof as it is sent, and passes on the chain and whatever else these parties send to wallets.

*Proof.* The simulator runs all these parties, with their own inputs and randomness and with the same $G$ as the wallets. The chain, the lists, the headers, each $w_e$, the nonces and the cuts are their outputs, and Construction 1 computes $w_e$ from $(x,\pi)$. ∎

The opened columns put linear combinations of the wallet proofs' bytes on chain, so those proofs must be zero knowledge, all together and for good. They must be so for the concrete $H_0$, since the circuit would reject the proofs of a simulator that programs it. With true randomness, [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) is witness indistinguishable for every hash function, up to $2^{-98.7}$ for $2^{40}$ attempts, and fifty years at the highest load make $2^{37.2}$ proofs. It is zero knowledge for a simulator that holds its trapdoor as advice, if one exists. With seeded randomness the hiding lasts only as long as BLAKE3 is pseudorandom.

An observer who sees only the chain can still learn something from a cut. What a cut leaves behind is an unsalted function of the list, so the digest of an entry, or of a sparsely filled segment, can be tested against guesses. Suppose that a restored or cloned wallet re-issues a pending spend with a newer *anchor*, the ledger state that its proof refers to. One version is mined and the other is cut. The observer can try other anchors in the mined body, and may find one that gives the cut digest.

A salt of fresh randomness would prevent this, for 16 bytes per transaction and a change to wallets. A relay rule against re-anchored bodies under a cut is free, but does not bind miners.

### Spreading the work

A sealer of this size may well run on many machines, and some will fail. Losing a little of the encoding is cheap, but losing one machine's share of a sum is not.

**Proposition 3 (drop-outs).**

- (a) Let a fraction $\varpi$ of the positions of a Merkle tree be junk or lost, with the digests of their subtrees known. A prover that skips the nonces whose positions hit them is accepted. That round's grinding is multiplied by $(1-\varpi)^{-q}$, up to the sampling bias, and the nonce grows by $\log_2$ of this factor.
- (b) Let a verifier hold $c$ linear claims $H\mathsf{v}=y$ on the vector $\mathsf{v}$ of the shares of $m'>d'$ provers. Suppose that whichever $d'$ shares are erased, and so become free, an error in any other share is still detected. Then $c\ge d'+1$.

*Proof.* (a) The verifier reads only the opened paths. It is unchanged, so soundness is too.

(b) If a column of $H$ lay in the span of $d'$ others, their free values would absorb its error. So any $d'+1$ columns are independent. This is the Singleton bound. ∎

With $q=36$ positions, the factor in (a) is 1.8 at $\varpi=1/64$, and 44 at 10%. Part (b) is why statements can be erased and shares cannot: step 2 has a subtotal for every segment, while each sumcheck carries a single claim. Splitting the encoding among machines also repeats work, since each generates the witness and changes its basis. We give no way to identify a machine that sends a wrong share.

The work can be spread over time as well. The rows of level 0 are groups of instances, so a *streaming* sealer can hash them as wallet proofs arrive, with 32 bytes of hash state per position. It buffers each class, and gives the next segment to the first class that fills one, as Theorem 1 allows. The format, and with it $N$, must be fixed before the first arrival, so any overflow waits for the next seal. In the main case streaming saves [13 to 19%](../../code/recursion/flat-block-seal/derived.out) of the delay, and its state takes 0.09 to 0.18 TB in the shapes of the grid search, and up to 0.22 TB in the certified shapes of Section I. At the high budget the state takes 0.6 to 1.6 TB.

## H. Two ledger rules, in sketch

### Activation every K blocks

Under this rule a body becomes valid with a seal that keeps it. Alternatively its wallet proof can be posted on chain and checked directly, which takes 89 kB for [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md). Nodes at the tip and nodes that join late are then both in the sealed game, with no reliance on a clock, a majority or a key. Admitting a recursive proof as a third kind of evidence would lose this. The bodies of a class fill its segments in block order, so the 64-byte list of classes is all that we need to match bodies to entries.

The rule has three practical difficulties, none of which affects Theorem 3.

*Rival seals.* The 8 kB per block holds only with one seal per range and few cuts. At the four loads, the margins of the main case pay for about 68, 171, 194 and 222 entry cuts, and the last is 0.15% of 150,000 transactions. A small rival seal that lands first can force more than that. With 100 transactions of eight spends each, it can conflict with 800 in the large seal, which means 28 kB of cuts that earn no fees. Even between two honest sealers, the first takes the fee of each duplicate and the second pays up to 35 bytes for it. Allowing only one seal per range would let the miner take that place. And sealers must be paid per newly activated body, or cuts of an old seal could be replayed for payment.

*One heavy block.* The activating block collects $K$ blocks of fees, an incentive to reorganize the chain. It also holds $K$ blocks of bodies, which is 4.8 MB at 1,000 transactions per block and 51 MB at 7,500. Both exceed the limit of 4,000,000 bytes that [the registry design](../systems/registry-specification.md) sets at its smaller scale and, with two new notes per transaction, its limit of 19,683 notes.

*Deadlines.* A sealer that uses its whole budget needs as long as $K$ blocks take on average. Blocks arrive as a Poisson process, so it misses a deadline at a fixed height about half the time. With a quarter of the time in reserve, it misses when $K$ blocks come in the time meant for $3K/4$. In the main case that is [12 to 28%](../../code/recursion/flat-block-seal/derived.out) of its deadlines.

### An optional cover

Under this rule blocks stay valid on recursive proofs, and a seal later covers a fixed range of them, without cuts. Theorem 3 then applies to a node that holds all the bodies, and only to the prefix of the chain that is covered without a gap. One wallet proof that was merged privately, or never existed, makes its range impossible to cover, and its notes feed later ranges. Making covers mandatory would let one withheld wallet proof halt the ledger.

Take 32 blocks of 7,500 transactions, with every hash gate committed. The cover takes 220 kB at the middle budget and 142 kB at the high one, both above the registry design's limit of 81,920 bytes for a covering proof. At depth 4 or 8 it takes 158 and 120 kB. With every gate it commits 0.5 TB. It needs 21 GB of wallet proofs from off chain, and its work comes on top of the recursive proofs.

## I. Parameters and numbers

### Profiles

| Profile | $\kappa$ | $\kappa_0$ | $\lambda=\lambda'$ | $\varepsilon$ | $C$ at which $\mathcal{E}=1/2$ | $T$ at which $\mathcal{E}=1/2$ |
| --- | --- | --- | --- | --- | --- | --- |
| P1 | 128 | 192 | 256 | $2^{-128}$ | $2^{126.7}$ | $2^{63.0}$ |
| P2 | 256 | at least 320 | 384 | $2^{-256}$ | $2^{192}$ | $2^{126.6}$ |

The figures for $C$ take $T=0$. Those for $T$ are [the same](../../code/recursion/flat-block-seal/security_curves.py) with no recorded calls as with $2^{62.3}$. With 512-bit links, the quantum figure of P2 rises to $2^{126.9}$, still a little short of $2^{128}$.

In P1 the rounds of steps 4 and 5 need one bit of grinding, and the rounds with error $1/Q$ need none. Nor do the rounds over $F_0$, whose errors are below $2^{-180}$ with $m=256$ segments of 1,024 entries.

### The cost model

The [model](../../code/recursion/flat-block-seal/size_model.py) searches a grid of level parameters for the fewest bytes within a budget of work. Its unit is 30 ns, which we allow for one SHA-256 compression. The low, middle and high budgets are $2^{32}$, $2^{35}$ and $2^{38}$ units per 75-second block, or about 130, 1,030 and 8,250 core-seconds, and a seal gets the budget of all its $K$ blocks. Whatever is left after the work on each wallet proof goes into longer codes and more grinding, and both reduce the number of positions to open.

The times below are for one core of a Xeon 8488C, from [two kernels](../../code/recursion/flat-block-seal/kernels.out) and from [the programs on the wallet proof](../../code/recursion/flat-block-seal/timings.out). A compression takes 20 ns, with 16 inputs in parallel lanes.

*Circuits.* The verifier of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) makes 1,466 hash calls at its main size, and 1,679 at its largest. Each call has 10,416 AND gates, less two that read a zero bit of the IV, and commits 2,768 bits of advice at depth 4 or 2,112 at depth 8. Section 2 of [the page on the layered hash circuit](pinned-folding-level.md) explains the count at depth 4. The proof, some outputs of calls and some field products make up the rest of $W$. We add 4% for padding, which also covers the 30 kbit of products that a third claim would add, for its own weights and for the Lagrange vector in one group. They bring as many check wires, and their left operands fit within the same $\nu_l$ at depths 4 and 8.

*Model speed.* We allow 42 ms per wallet proof, for checking it, generating $w$ and running steps 2 to 6. The largest part is the instance rounds of step 5, which treat 15.7 million left operands per wallet proof in all three circuits. [Our kernel](../../code/recursion/flat-block-seal/layer_kernel.c) for AND gates takes the first five instance variables at 0, 1 and infinity, where the operands are still bits. One pass then gives five round polynomials, and a second binds those variables, which leaves tables of field elements 32 times shorter. It takes 0.8 ns per instance and gate, or 13 ms per wallet proof. Checking a wallet proof takes 2 ms, and the merge prover below fills its larger witness in 9 ms. That leaves about 18 ms for the operands' bits, the field products and the other steps.

*Other speeds.* The prover that [merges 16 wallet proofs](../short-proofs/blake3-leaf-proof.md) commits every gate and works over a 192-bit field. It spends 35 ms per wallet proof on sumchecks, or 47 ms with the witness and the check. We also price twice the model's allowance, 84 ms. At 7,500 transactions per block, the whole middle budget is 137 ms per transaction. That budget keeps 14 cores busy. With 16 jobs at once, the kernel takes 17% more core time and the merge prover 25% more, or 39% with 24 jobs. The rows marked 75% give up a quarter of the budget, which allows for up to a third more core time.

*Levels.* A column of $16r$ bytes costs $\lceil(16r+17)/64\rceil$ units, and its Merkle node costs 2. The 17 bytes are SHA-256's padding and 8 bytes of tag, of which the vertex takes up to 37 bits. A longer name of a network or format goes into whole blocks at the front, whose chaining value is computed once. Encoding costs $0.035\log_2k$ per symbol, which allows 1.05 ns per 64-bit FFT butterfly, where we measure 0.5 to 0.7 ns depending on the size of the table. Changing basis and folding cost $2+0.07\log_2k$ per message symbol. We price the grinding before the query at 4.6 times its mean, so that 99% of searches end within their share, and the grinding of folds and pins at 2.3 times.

*Bytes.* Steps 2 to 6 send $2n_z+2$ elements of $F_0$ and $2\nu+\sum_l(2\nu+2\nu_l+3)+\log_2\kappa$ elements of $F$, plus 2 bits per ground round and 64 bytes. A level sends a root, $2R+\sum_is_i+s_R$ elements, a nonce of $g+1.6$ bits for each round ground by $g$ bits, and $q$ columns with their siblings, of which we count the mean number.

*P2.* We take the SHAKE256 form of [our hiding proof](../zero-knowledge/hiding-binary-iop.md), whose verifier makes 4,528 hash calls, and estimate its circuit. A call commits one inner state of Keccak's 24 rounds. Ten layers run ten rounds forward from the input, ten forward from that state, and four back from it, since the inverse of a round takes two layers. This gives $W=16.6$ Mbit and $\nu_l=24$. We allow 474 ms per wallet proof, or 3.5 ns per left operand in the 256-bit field, and 3 units per compression of 128 bytes.

The model does not charge for regenerating the opened paths, or for memory traffic in the encoding. A distributed sealer would also make 180 to 440 network round trips in P1.

### How many blocks

Each cell gives [the least $K$ that the search finds](../../code/recursion/flat-block-seal/least_blocks.out) for 8 kB per block, at the low / middle / high budget. Rows are for P1 and 1,466 calls unless they say otherwise, and the main case is the middle figure of the first row. A dash means that the work on each wallet proof leaves under a tenth of the budget. Several entries are within 1% of the size limit.

| Case | ms per wallet proof | 10 per block | 100 per block | 1,000 per block | 7,500 per block |
| --- | --- | --- | --- | --- | --- |
| **Depth 4 or 8,** model speed | 42 | 8 / 7 / 7 | 11 / 10 / 9 | 18 / 14 / 12 | – / 20 / 15 |
| 1,679 calls, three classes | 48 | 8 / 7 / 7 | 12 / 10 / 9 | 19 / 14 / 12 | – / 20 / 15 |
| With the shorter end of Fact 1 | 42 | 7 / 6 / 6 | 10 / 9 / 8 | 17 / 12 / 10 | – / 19 / 14 |
| All sizes a third larger | 42 | 11 / 10 / 9 | 15 / 13 / 12 | 24 / 18 / 16 | – / 27 / 20 |
| Speed of the merge prover | 47 | 8 / 7 / 7 | 11 / 10 / 9 | 18 / 14 / 12 | – / 20 / 15 |
| The same, 75% | 47 | 8 / 7 / 7 | 12 / 10 / 9 | 20 / 14 / 12 | – / 21 / 15 |
| Twice the allowance | 84 | 8 / 7 / 7 | 11 / 10 / 9 | 20 / 14 / 12 | – / 21 / 15 |
| The same, 75% | 84 | 8 / 7 / 7 | 12 / 10 / 9 | 29 / 14 / 12 | – / 29 / 15 |
| **Every hash gate committed,** model speed | 42 | 9 / 8 / 7 | 13 / 11 / 10 | 24 / 16 / 13 | – / 28 / 17 |
| Speed of the merge prover | 47 | 9 / 8 / 7 | 13 / 11 / 10 | 26 / 16 / 13 | – / 28 / 17 |
| The same, 75% | 47 | 10 / 8 / 8 | 14 / 11 / 10 | 31 / 17 / 13 | – / 33 / 18 |
| **P2** | 474 | 34 / 30 / 27 | 51 / 42 / 36 | – / 63 / 49 | – / – / 71 |

In P1, speed hardly matters except in two places, where the wallet proofs take much of the budget: 7,500 transactions at the middle budget, and 1,000 at the low one. The row for Fact 1 interpolates the deep pin's sizes, and saves an estimated 5 to 10 kB at equal $K$. The row with larger sizes shows what it would cost if a built seal came out a third longer than the model says.

The size grows slowly with $K$. At 7,500 transactions and the middle budget, it is 130, 152, 164 and 179 kB for $K=1$, 16, 64 and 512, or 5.5 kB per doubling on average. At the high budget it runs from about 100 to 135 kB. Because of the grid, it is not monotone between nearby values of $K$.

### A certified shape

The grid search ignores alignment. As a check on it, we [verify the round errors](../../code/recursion/flat-block-seal/certified_shapes.py) of four aligned shapes in exact rationals, including the sampling bias. All four are for 7,500 transactions and the middle budget.

The one below has $K=20$ at model speed, with $j=8$, $\nu_l=21$, $\nu=18$ and $m=256$. It holds $N=153{,}600=32\cdot 30\cdot 32\cdot 5$ instances of $U=33{,}536=8\cdot 32\cdot 131$ elements. Folds are ground by $g_f=22$ bits. In Lemma 5 we take $D=\lfloor 0.3\cdot 2^{g_f}\rfloor$ and $R\vartheta Q=0.29\cdot 2^{g_f}$, so round 0 of a level is ground by 20.3 bits.

| Level | $r$ | $k$ | $\log_2n$ | $L$ | $d$ | $s_1,\ldots,s_R$ | $q$ | Query grinding, bits | Bytes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 32 | 160,972,800 | 32.58 | 1,333 | 3,840 | 4, 5, 6, 7, 8 | 36 | 32.3 | 49,834 |
| 1 | 30 | 5,365,760 | 31.17 | 5,060 | 1,440 | 4, 5, 6, 7, 8 | 22 | 31.2 | 29,583 |
| 2 | 32 | 167,680 | 30.32 | 22,139 | 800 | 4, 5, 6, 7, 8 | 15 | 30.8 | 20,777 |
| 3 | 40 | 4,192 | 28.39 | 72,313 | 210 | 4, 5, 6, 7, 8, 9 | 12 | 29.9 | 17,909 |
| 4 | 32 | 131 | 26.64 | 224,955 | 63 | 4, 5, 6, 7, 8 | 10 | 30.0 | 13,151 |

From level to level the rows get shorter while the codes stay long, so ever fewer positions are needed. Steps 2 to 6 and the list of classes add 13,858 bytes, and the clear opening adds 2,096, for 147.2 kB in all. The sealer commits 82 GB, encodes and hashes 5.4 TB, against 4.7 in the shape of the grid search, and uses nearly all of its budget.

A second shape has depth 4 and 147.9 kB at $K=20$. A third has depth 8 and 146.3 kB at $K=19$, which is already within 8 kB per block. The fourth has depth 8 at 84 ms per wallet proof, with 160.8 kB at $K=21$. The grid search gives 152 kB at $K=20$ and 166 kB for the fourth, about 3% more than these tuned shapes.

### Delay, memory and verification

[A script](../../code/recursion/flat-block-seal/derived.py) derives the figures of this section from the outputs above.

*Delay.* Suppose that the sealer spends one block's budget every 75 s, and that no seal overflows or is late. The longest wait is then $(1+\text{tail})\cdot K\cdot 75$ s, to which we add 2 minutes. The *tail* is the share of the budget spent after the last arrival, which is 1 without streaming and 0.6 to 0.95 with it. At 7,500 transactions the main case waits 45 to 52 minutes. This becomes 50 to 55 at twice the model's allowance, 71 to 75 if a quarter of the budget is also given up, and 158 to 180 in P2 at the high budget.

*Memory.* In the shape above, the committed bits take 82 GB throughout. Encoding level 0, one FFT-sized piece of the codeword at a time, takes 137 GB that is freed before the sumchecks. The two tables of a layer would take 10 TB as field elements. Taking five rounds from the bits, as the kernel does, brings them to 315 GB. With the committed bits, that makes a peak of 0.4 TB. A streaming sealer also holds the next seal's bits and 206 GB of hash state, for a peak of 0.7 TB. At depth 4 the tables are twice as long, and the peaks are 0.7 and 1.0 TB.

*Verification.* The verifier makes about 5,900 compressions for Merkle paths, and one pass over the lists. The weights of the check wires take 15,000 to 23,000 more, or 64,000 to 74,000 with every hash gate committed. Its main cost is the pass through each class's circuit, which [takes](../../code/recursion/flat-block-seal/timings.out) 0.5 to 0.7 s. We allow 20 ns for each of the $W$ values of the additive map, and 0.1 s for $\tilde{M}$. Three classes at 1,679 calls would then take about 2 s per seal, or 0.1 to 0.3 s per block. An attacker can make a fresh invalid seal by reusing the trees and grinding only the last round again. That takes 6 to 43 core-seconds in the four shapes, and costs every validator one full verification.

### Beside recursion

[Merging our wallet proofs recursively](../short-proofs/blake3-leaf-proof.md) takes 73 ms per transaction. In [the registry design](../systems/registry-specification.md) it takes 88 ms, and the block proof then takes 52 to 67 kB and under 0.1 s to verify. For slightly more work, 0.1 core-second per transaction, we estimate a seal for one block of 7,500 transactions at 141 kB, with depth 4 or 8 and model speed, and at 208 kB with twice the allowance. With every hash gate committed it takes 223 kB at model speed. At that load any of these proofs is small beside the bodies. In the registry design they take 342 bytes each with their delivery data, or 2.6 MB per block.

Sharing among blocks shrinks any block proof alike. At 10 transactions per block, Tachyon's 17.7 kB spread over the same 7 blocks is 2.5 kB per block, and the seal is 3.0 times that. Tachyon's aggregates can also be merged until they are compressed, unmerged and moved to a newer anchor, while a finished seal can only be cut.

## J. Related work, Lean and code

[Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) aggregate hash-based signatures with a succinct argument, and reduce the security of the aggregate to that of the signatures by adaptive straight-line extraction. Theorem 3 has the same form. They also prove their signatures secure without a random oracle, and so avoid the second idealization that our wallet proofs need. [Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048) aggregate thousands of one-time hash-based signatures in one STARK of 100 to 200 kB. [Chen](https://eprint.iacr.org/2025/1905) folds many statements into one in a single step with lattices, and so also keeps the Fiat–Shamir hash out of the circuit.

[Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) prove the compiler of Section E secure against quantum queries, and [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) extract from Merkle trees in a compressed oracle. [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) obtain adaptive straight-line extraction for a general class of protocols. Theorem 4 of [the deep pin](../short-proofs/deep-pin.md) takes the composition of their theorems as a hypothesis, and gets about $320t^2\varepsilon$ for one proof after $t$ quantum queries. At the round error of P1 this reaches 1/2 at $2^{59.3}$ queries, and our Theorem 2, which is specialized to the seal's tagged hashes, at $2^{63.0}$. [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) and [Hülsing, Kudinov and Majenz](https://eprint.iacr.org/2025/633) develop compressed oracles that count classical and quantum queries separately.

The oracle proof has more relatives than those credited in Sections B and C. Arnon, Chiesa, Fenzi and Yogev make the code more redundant from level to level in [STIR](https://eprint.iacr.org/2024/390) and [WHIR](https://eprint.iacr.org/2024/1586). Leaving a verifier's expensive evaluations unchecked, and settling many with one, goes back to the helper in Sonic, by [Maller, Bowe, Kohlweiss and Meiklejohn](https://eprint.iacr.org/2019/099), and to Halo, by [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021). [Haböck, Garoffolo and Di Benedetto](https://eprint.iacr.org/2021/930) and [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/538) batch matrix claims across proofs. [Goyal](https://eprint.iacr.org/2024/737) derives proofs for subsets from a batch argument, and our [subset-closed stamps](subset-closed-stamps.md) make cuts with a hash tree. [Baweja et al.](https://eprint.iacr.org/2024/1970) stream a prover's state from disk. [Wang, Shi, Vilardell and Zhang](https://eprint.iacr.org/2024/1873), [Xu, Gama, Heydari Beni and Kang](https://eprint.iacr.org/2025/1285) and [Wang and Zhang](https://eprint.iacr.org/2026/266) spread a prover over many machines.

**Can the seal be shorter?** A variant might use sparse random codes, [Merkle trees with short digests and slow nodes](../sets/short-digest-merkle-trees.md), a smaller sumcheck field and, after step 3, the nonce chain from Section H of [the Keccak tower](keccak-layer-tower.md). We have no proof for such a variant.

**Lean.** Theorems 1 to 3 are argued on paper, and Lean checks four steps of their proofs. Lemma 7, which gives the constants of the quantum bound, is `one_cell` in [CellLeak.lean](../../lean/recursion/flat-block-seal/CellLeak.lean), for a finite-dimensional environment. The step of Lemma 8 for one group, in which orthogonal errors add in square, is `orth_accum` in [OperatorBounds.lean](../../lean/quantum-proofs/quantum-layer-ledger-bounds/OperatorBounds.lean). The sum over classical queries, from a bound on each new entry to a bound on the final log, is `Tree.bound` in [RecordedQueries.lean](../../lean/recursion/ledger-registered-claims/RegisteredClaims/RecordedQueries.lean). And a round of Lemma 3 is `Fstep_complete` and `Fstep_sound` in [FrobeniusHalving.lean](../../lean/short-proofs/ligero-polynomial-challenges/FrobeniusHalving.lean), where the prover sends $\mathrm{Fr}^h(v^{+})$ in place of $v^{+}$.

**Code.** Besides the cost model, the gate forms and the kernels, [the code folder](../../code/recursion/flat-block-seal) has a toy seal that runs steps 1 to 7 with $\kappa=16$, $\kappa_0=20$, two classes, 12 instances and two levels. It hashes its transcript with SHA-256, and sends whole oracles in place of trees. It accepts and extracts honest seals, third-party cuts and an oracle with 21% junk, and it checks both uses of the identity in Lemma 6. In every run it rejects a false kept statement, gate, product, claim or class. Two deliberately weakened forms accept forgeries, as they should: the one in Proposition 1(b), and one without the class check. The toy's cheaters are not adaptive. It does not exercise list or error decoding, a third claim, an undefined class or the parameter vertex.
