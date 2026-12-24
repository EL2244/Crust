# A wallet proof from BLAKE3 that is cheap to verify in a circuit

In [Tachyon](../../01-tachyon.md), a wallet proves that its payment is valid, and others merge many such proofs into one. Both steps use elliptic curves. This page builds a proof system that does both with BLAKE3 as its only cryptographic primitive.

To merge [hash-based proofs](../../06-short-proofs.md), we prove that they verify. Their verifier spends most of its effort on Merkle paths, and a payment built from hashes is mostly hashing too. So one prover that is good at hashing can do both jobs. Its unit of cost is the *hash call*, or just *call*: one BLAKE3 compression. We want a proof that covers many calls and takes few to verify.

Our *wallet proof*, which shows that a wallet's payment is valid, covers up to 1,983 calls, hides its witness, and takes about 0.18 s to make. It has 89 kB, and its verifier makes 1,466 calls. A *merge proof* verifies other proofs. One that verifies two of its own kind needs 2,945 calls and has room for them, so merging can be repeated. There is no trusted setup and no interaction.

For a single proof, we bound the probability that extraction fails, against both classical and quantum attackers. For merged proofs extraction is an assumption, and merge proofs do not hide.

## The idea

We start from Flock, by [Bünz, Rothblum and Wang](https://eprint.iacr.org/2026/1329), a very fast prover for many copies of one Boolean circuit. The prover lays out the bits of all its calls in a table, encodes each row with a Reed–Solomon code, and commits to the columns in a Merkle tree. Sumchecks reduce all the constraints to one linear claim about the table. The verifier tests that claim by *folding* the rows into a random combination and opening a few columns. Four choices fit this skeleton to our purpose.

**Few openings, with large challenges.** Each opened column costs a Merkle path, so each should catch a cheat as often as possible. We use codes of low rate and, like Flock, analyze them out to the *Johnson radius*, where a commitment may be close to a whole list of codewords. The wallet proof then opens 76 columns, where unique decoding [would need 227](johnson-correlated-agreement.md). In return, our bound allows about $2^{58}$ bad values for each folding challenge, so we draw challenges from a field of $2^{192}$ elements.

**Masks beside the witness.** The masks that hide the witness are some more columns and one more row of the same table. The verifier never learns them. It carries them as unknowns in its linear claim, and the final test settles masks and witness together. Hiding thus needs no second commitment, and adds 4.8 kB.

**Trees shaped for a circuit.** BLAKE3's compression function reads a 32-byte key and a 64-byte message. A Merkle node usually puts two children in the message. We put a third in the key, so that two calls climb as far as three binary ones. That saves 17% of the verifier's calls, for 9% more bytes.

Paths in one tree also waste calls, since they all rehash its top levels. The usual remedy is to send a whole layer of nodes, in which a circuit must then look up where each path ends. We give each opening a subtree of its own instead, which needs neither the layer nor the lookup.

**Matrix checks put off to the end.** Besides hashing and a little arithmetic, the verifier must evaluate the circuit's own matrices at two random points. They are large and grow with the circuit, so a merge circuit cannot afford to do this. It takes the two values as hints. It then combines all its children's unchecked claims into one, the *accumulator*, which it passes up. Whoever verifies the last proof checks that one claim, outside any circuit.

## What we prove

A *shape* is a set of parameters for the proof. Its *round-by-round knowledge error* bounds the probability that any one challenge rescues a prover who has no witness. Our errors count *grinding*, a small proof of work that the prover does before it learns which columns to open.

Every call carries a label, its *tweak*. The proof system's own calls, for its trees and challenges, have tweaks that a wallet circuit never uses. On those tweaks we model the compression function as a random oracle, with its key as one more input. The adversary chooses that key, so this asks more than the same assumption about BLAKE3 as a hash. Section E and [the page on hash modes](../systems/hash-modes.md) say how much more.

**Theorem (summary).** Let the adversary make $q_A$ oracle queries and the verifier $k_V$. In parts 2 and 3, the circuits are fixed before the oracle is drawn and make no calls on its tweaks.

1. Every shape in the tables of Section H has round-by-round knowledge error $\varepsilon\le 2^{-128}$ (Theorem 1).
2. Extraction needs no rewinding. Against classical queries it fails with probability at most $Q\varepsilon+Q^2/2^{257}$, where $Q=q_A+k_V$. Against quantum queries it fails with probability at most $10Q^2(\varepsilon+Q/2^{256})+2k_V/2^{256}$, where $Q=q_A+2k_V$ (Theorem 2).
3. Let a classical adversary also see $N$ honest wallet proofs made with true randomness, and let all parties together make $Q'$ queries. For new statements, an extractor that sees no honest witness fails with probability at most $Q\varepsilon+Q^{\prime 2}/2^{257}+QN/2^{256}+N/2^{183}$, where $Q=q_A+k_V$ (Theorem 5).
4. If the circuits are correct, an accepted merge proof yields a witness for every wallet proof under it, unless an extraction fails, a false matrix claim is combined into a true one, or a hash chain has a collision (Proposition 3).

With $\varepsilon=2^{-128}$, [we compute](../../code/short-proofs/blake3-leaf-proof/bounds.out) that the classical bound in part 2 reaches 1/2 at $2^{126.7}$ queries, and 1 at $2^{127.55}$. The quantum bound reaches 1 at $2^{62.3}$. These are the figures of [profile P1](../../conventions.md#security-bounds), whose 128-bit rounds and 256-bit digests aim at about $2^{64}$ quantum queries.

Part 4 comes with no probability. To verify its children, a merge circuit recomputes the very calls that part 2 treats as an oracle, so part 2 does not apply to it. [As is usual for recursion](../../07-recursion.md), we assume that those failures do not occur. What part 4 adds is that nothing else can go wrong between the levels.

With *true randomness*, meaning uniform bits, a wallet proof is statistically witness indistinguishable, whatever the hash. For one 89 kB proof, the advantage is at most $2^{-118.7}$ and the prover draws 12.9 MB (Section G). Our timings use *seeded randomness* instead, expanded from a seed that must never repeat, which makes privacy computational. A proof shows its circuit and shape, so wallets must share them.

To hide a witness that the statement determines, wallet circuits also accept a preimage of zero under one call, on a tweak outside the oracle's. This *simulation trapdoor* is the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). A simulator that is given such a preimage as advice can prove anything, so the proof is zero-knowledge with a non-uniform simulator, provided that a preimage exists (Section G). Nobody generates a secret, since the target is a public constant. The witness that parts 2 to 4 extract is a witness of this circuit: a payment's, or one that holds a preimage. So a payment's soundness also assumes that the compression function resists free-start preimages on that tweak (Section E), and Theorem 5(c) adds the chance of finding one to the bound of part 3. That chance is small only for adversaries without the simulator's advice.

Lean proves part 1 for each shape, for a model that differs from Section B in small ways, in the form that the first commitment is close to a valid witness, and the extractor that finds it is argued on paper. Parts 2 to 4 and the privacy bound are argued on paper, with some steps proved in Lean (Section I).

## What it costs

To merge many wallet proofs, we merge them 16 at a time, and then merge the results 8 at a time. Two *wraps*, merges with a single child, then shrink the last of these into the *block proof*.

| Proof | Proving | Size | Verifying |
|---|--:|--:|--:|
| Wallet proof of 1,983 calls (the *main shape*) | 0.18 s | 89 kB | 3 ms |
| One merge of two merge proofs | 0.42 s | 85 kB | 7 ms |
| Tree of 16-to-1 and 8-to-1 merges | 73 ms per wallet proof | 182 kB | 15 ms |
| Block proof, by two wraps | 3.3 s | 52 kB | 15 ms |

The times are [measured](../../code/zero-knowledge/hiding-binary-iop/) with [our prototype](../../code/shared/blake3-proof), on one core of a server and with one kind of wallet circuit. We compute the tree's time from those of its merges (Section H).

These shapes have 128-bit round errors. Shapes with 148 bits leave room for a heuristic sum of the errors over a large tree (Section F). With them the wallet proof has 100 kB and takes 1,646 calls to verify. The two wraps occur once each and need only 130 bits, which gives a block proof of 53 kB. A payment need not fill the main shape: one with two inputs and two outputs takes 681 calls, and 72 kB in a shape with 133 bits.

Our block proof is about three times the [17.7 kB](../../code/shared/tachyon-sizes) of Tachyon's, and our merges do less. They only collect statements. They cannot [move a proof to a newer state of the ledger, undo a merge or attach a proof to another transaction](../../goals.md#r26), and they do not rerandomize. Since no proof here is both hiding and recursive, a wallet cannot privately take in a proof from a *sync service*, which follows the chain on its behalf.

## A. Definitions

**Fields.** The witness is stored in a 64-bit field, and challenges come from its cubic extension. Let $`K=\mathbb{F}_2[X]/(X^{64}+X^4+X^3+X+1)`$. A *word* is an element $\omega\in K$, and its bit $`\omega_{(i)}`$ is the coefficient of $X^i$. Let $F=K[y]/(y^3+y+1)$, which is a field because $\gcd(3,64)=1$. It has $q=2^{192}$ elements, and we read it as $K^3$.

Put $\mathrm{eq}(r,z)=\prod_b(1+r_b+z_b)$, where an integer argument stands for its binary digits, lowest first. On bit strings this is 1 if $r=z$ and 0 otherwise. A tilde marks a multilinear extension, $\tilde{f}(r)=\sum_z\mathrm{eq}(r,z)f[z]$, and $\langle\cdot,\cdot\rangle$ is the inner product.

**Code.** We use a Reed–Solomon code in the polynomial basis of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458). Encoding is then fast, and each symbol of a codeword is the inner product of the message with a tensor product, which a verifier can handle one factor at a time.

Let $s_0(Y)=Y$ and $`s_{i+1}=s_i^2+s_i`$. Then $s_i$ is additive and has degree $2^i$, and $`s_{64}=Y^{2^{64}}+Y`$ because $\binom{64}{k}$ is even for $`0<k<64`$. So $s_1$ is nilpotent on $K$, with kernel $`\mathbb{F}_2`$, and $K$ has an $`\mathbb{F}_2`$-basis with $b_0=1$ and $`s_1(b_i)=b_{i-1}`$. The evaluation points are $\omega_x=\sum_ix_ib_i$. On them $s_i$ acts as a shift of the index, $`s_i(\omega_x)=\omega_{\lfloor x/2^i\rfloor}`$. In particular, $`\mathcal{D}=\{\omega_0,\ldots,\omega_{63}\}`$ is the set of roots of $s_6$.

The basis polynomial $\chi_p=\prod_bs_b^{p_b}$ is monic of degree $p$, with coefficients in $`\mathbb{F}_2`$. For $f\in F^{2^m}$, define

```math
\hat{f}=\sum_pf[p]\chi_p,\qquad\mathrm{ten}(Z)[p]=\chi_p(Z),\qquad\mathrm{Enc}_n(f)=(\hat{f}(\omega_x))_{x<n},
```

so that $\hat{f}(Z)=\langle f,\mathrm{ten}(Z)\rangle$. For $`D<2^m`$, the map $f\mapsto\hat{f}$ is a bijection from the vectors that vanish at positions $p>D$ onto the polynomials of degree at most $D$, both over $F$ and over $K$.

**Round-by-round knowledge soundness.** We first analyze an interactive oracle proof (IOP), in which the prover sends long messages, or *oracles*, and the verifier reads only a few of their symbols. Fiat–Shamir lets a cheat retry any single round, so each round must be hard to get lucky in.

A public-coin IOP for a relation has *round-by-round knowledge errors* $(\varepsilon_i)$ if there are sets $`\mathrm{Bad}_i(\mathrm{tr})`$ and a deterministic extractor $E$ with two properties.

- For each prefix $\mathrm{tr}$ that ends with the $i$-th prover message, with the statement and the full oracles included, $`\mathrm{Bad}_i(\mathrm{tr})`$ has density at most $\varepsilon_i$ in the $i$-th challenge space.
- For every accepted transcript in which no challenge lies in its set, $E(\text{transcript})$ is a valid witness.

Round-by-round soundness is due to [Canetti et al.](https://eprint.iacr.org/2018/1004), who state it with a state attached to each prefix. Our extractor sees the whole transcript, so that it can correct erasures instead of decoding lists. [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) introduced that strategy, with a variant of the definition to fit it.

**Knowledge soundness game.** For the non-interactive proof, fix a finite list of circuits, with their shapes and keys, and then draw the random oracle $H$. An adversary makes $q_A$ queries to $H$ and outputs a list of triples (circuit, statement, proof). It wins if the verifier accepts some triple for which the extractor does not return a valid witness. This game has no honest proofs, and Section G adds them.

Classically, the extractor reads the log of the adversary's and the verifier's queries. In the quantum game it simulates $H$ by the compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276), which keeps such a log, the *database*, in superposition. It measures the database once, after the verifier has run, so it extracts only at the end of the game.

## B. The construction

It helps to see the main shape first. Its witness has room for 2,048 *blocks* of 196 words, and a block holds the bits of one call. Each block is stood up as four columns of 49 words. Side by side, they make a table $W$ of 49 rows and 8,192 columns, which we call *positions*.

The prover encodes each row at rate 1/24 and commits to the result. This is level 0. After the sumchecks, it folds the rows into one vector of length 8,192, which is still too long to send. So it cuts that vector into 16 rows of 512 and commits again, as level 1. Folding these rows leaves 512 entries, and it sends them. The verifier opens 48 symbols of level 0 and 28 of level 1, to check that each fold was done honestly.

### Shape and relation

A *shape* fixes a size $\nu$, a row count $n_r$, a final length $n_f$, and whether the proof is *hiding* or *plain*. It also fixes levels $l=0,\ldots,J$ with parameters $(k_l,d_l,t_l,g_l)$. Level $l$ has $2^{k_l}$ rows, $t_l$ openings in subtrees of depth $d_l$, and $g_l$ bits of grinding. Put

```math
m_0=\nu+8-k_0,\qquad m_l=m_{l-1}-k_l,\qquad n_l=t_l2^{d_l},\qquad N_l=n_f2^{m_l-m_J},\qquad D_l=N_l-1.
```

The code of level $l$ has length $n_l$ and degree bound $D_l$. We require $3\le k_0\le 6$, $n_r\le 2^{k_0}$, $m_0\ge 8$, $n_f\le 2^{m_J}$ and $1\le D_l\le n_l-2$, and also $n_l\le 2^{64}$, so that the evaluation points are distinct. The prototype's tweaks leave 28 bits for an index, so it needs $`n_l<2^{28}`$.

A *level-$`l`$ message* is a vector in $F^{2^{m_l}}$ that vanishes at positions $p\ge N_l$. Messages are *shortened* if $`n_f<2^{m_J}`$, which lets a shape's capacity fall between powers of two. *Stratum* $j$ of level $l$ is the interval $[j2^{d_l},(j+1)2^{d_l})$ of the codeword.

The witness has $2^{\nu}$ blocks, each with indices for 256 words. A word's index splits into a row $\eta$, its top $k_0$ bits, and the low bits. Its position is $p=2^{8-k_0}\cdot\text{block}+\text{low}$. The table $W[\eta,p]\in K$ is zero for $\eta\ge n_r$ or $p\ge N_0$.

Hiding shapes set aside the positions $`p<256`$, which are the first $2^{k_0}$ blocks, for masks. We call them the *zone*. In plain shapes the zone is empty. Let $`z_{\beta}\in\mathbb{F}_2^{2^{14}}`$ be the bits of block $\beta$, set to zero for blocks in the zone.

Constraints are of two sorts. Those on bits are the same in every block, and they make the block a hash call. Those over $F$ belong to the circuit, and they wire blocks together and do arithmetic. The products among them come in *lanes*, tables with four constraints per block.

Formally, a circuit fixes the tables $a_l,b_l,c_l$ and $`\mathsf{L}_j`$ below as $F$-linear maps of $W$ that read only words off the zone. Then $W$ is *valid* for the statement $`\mathsf{x}=(\mathsf{x}_0=1,\mathsf{x}_1,\ldots,\mathsf{x}_7)\in K^8`$ if four conditions hold.

- (bits) $`\mathsf{A}z_{\beta}\circ\mathsf{B}z_{\beta}=\mathsf{C}z_{\beta}`$ for all $\beta$. Here $\mathsf{A},\mathsf{B},\mathsf{C}$ are fixed $2^{14}\times 2^{14}$ matrices over $`\mathbb{F}_2`$, not all zero, and $\circ$ is the entrywise product.
- (lanes) $`\mathrm{err}_l=0`$ in $F^{2^{\nu+2}}$ for $l=1,\ldots,n_a$. A *plain lane* checks one product at a time. It has tables $a_l,b_l,c_l\in F^{2^{\nu+2}}$, and $`\mathrm{err}_l=a_l\circ b_l+c_l`$. A *dot lane* checks sums of eight products, or *dot gates*. Its tables are indexed by $(i,\xi')$ with $`i<8`$, and $`\mathrm{err}_l(\xi')=\sum_i\mathrm{eq}(r_{3..5},i)(a_lb_l+c_l)(i,\xi')`$, where the $r_b$ are the nonzero constants of step 0.
- (linear) $`\mathsf{L}_j=0`$ in $F^{2^{\nu+2}}$ for $j=1,\ldots,n_b$.
- (public) Eight fixed words $W_j^{\mathrm{pub}}$ off the zone equal $`\mathsf{x}_j`$.

In the prototype a block uses 193 words. Most of them hold one BLAKE3 compression, with two 32-bit sums and one 32-bit majority for each half of each quarter-round. The rest hold a 64-bit adder, a 64-bit AND, and a selector that places a Merkle child in the input, with one control bit for each 128-bit sixth. That the matrices compute these functions is a fact about the circuit, outside Theorem 1, and Lean proves it for the hash, selector and adder (Section I).

One block holds the public words, so a hiding shape proves $N_02^{k_0-8}-2^{k_0}-1$ calls. For the main shape that is $2048-64-1=1983$. The prototype has one plain lane, one dot lane and one linear table, so $n_a=2$ and $n_b=1$. That gives each block 4 products, 4 dot gates and 4 linear constraints, the last being worth 12 equalities of words. A step of a Merkle path needs 6 or 10 equalities. A call whose inputs are all wired needs 14. So the equalities of the main shape's 2,048 blocks are enough for 1,983 path steps, but only 1,755 fully wired calls.

The bit relation is homogeneous, so even an all-zero block satisfies it, and a block means nothing until the circuit ties it down. A circuit must therefore:

- wire the constant bit, selectors, tweak, length and flags of every block that it uses;
- constrain every public word;
- prove that selectors are bits, tied to the index of the path, and that the two of a ternary step are not both 1;
- prove that the adder's carries, in and out, are bits wherever it reads a sum or a carry;
- decompose all 64 bits of every challenge word that it reads as bits; and
- keep the unused bits of a variable length-and-flags word at zero.

These rules matter. If a selector is not proved to be a bit, our own Merkle gadget [accepts a foreign leaf](../../code/short-proofs/blake3-leaf-proof/checks/differential.out) under an honest root.

### Masks

A hiding prover fills the zone with random words, and commits to one more random row $G$, a level-0 message over $F$. Each part covers something that the proof would otherwise reveal.

| Mask | What it hides |
|---|---|
| $W$ on $I_q=[0,64)$ | The opened symbols of level 0 |
| $W$ on $I_m=[64,96)$ | The 64 sums of bits sent in step 7 |
| $W$ at $`p^{*}=96`$ | The value of the folded claim in step 9 |
| $G$ on $I_p=[97,256)$ | The sumcheck messages and other short messages |
| $W$ on $I_p$, and $G$ off it | The folded vector, and so all later levels |

Random positions that cover the openings and a random extra row also appear in VEIL, by [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683). That these masks suffice is Theorem F.2 of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md), and [the page on the hiding IOP](../zero-knowledge/hiding-binary-iop.md) treats further variants.

A *pad* is an entry $G[p]$ with $p\in I_p$, used once. A *padded* value is sent as the value plus a pad, and the verifier treats what was sent, plus the pad, as the message. It does not know the pad, but it need not, since it only takes linear combinations of such messages. Its running claim is a formal expression

```math
\Gamma=\theta+\langle G,\Xi\rangle+\langle W,\Omega\rangle,
```

in which it computes $\theta$, $\Xi$ and $\Omega$ from the transcript. For example, to add $c$ times a value that was padded with $G[100]$, it adds $c$ times what was sent to $\theta$, and adds $c$ to $\Xi[100]$.

A hiding shape needs $N_0\ge 256$, $2^{8-k_0}\mid N_0$, $n_r\ge 16$, $t_0\le 64$, a salt length $n_s\ge 7$ and a fixed row $`\eta^{*}<n_r`$. Its pads must also fit in $I_p$:

```math
63+2(\nu+8)+(4+2n_a)+28+1+2k_0\le 159.
```

The main shape, with $\nu=11$, $k_0=6$ and $n_a=2$, uses 150.

### The IOP

The protocol commits to the table (step 0), reduces all its constraints to one inner product with $W$ and $G$ (steps 1 to 7), and proves that inner product by folding (steps 8 to 11). We give the honest value of each message. Challenges are uniform in $F$ unless we say otherwise.

Plain shapes omit $G$, the pads, the salts and everything marked (Z). For them, read $G$, $\lambda_1$ and $\lambda_2$ as zero, and put $f_1=f_W$, $\Omega_1=\Omega'$ and $\Gamma=\theta$ in step 9.

A *plain round* is the usual sumcheck round, on a claim $\Gamma=g(0)+g(1)$ with $g=g_0+g_1Y+g_2Y^2$. The prover sends $(g_0,g_2)$, and the claim determines $g_1$. The verifier draws $r$ and sets $\Gamma:=g_0+r(\Gamma+g_2)+r^2g_2$.

**Step 0 (commit).** (Z) The prover draws $G$ and the zone of $W$, in the rows below $n_r$, uniformly. The symbols of level 0 are

```math
u_0[x]=\big((\mathrm{Enc}_{n_0}(W[\eta,\cdot])[x])_{\eta<n_r},\ \mathrm{Enc}_{n_0}(G)[x]\big)\in K^{n_r+3}.
```

(Z) The prover salts them so that their digests will hide them, whatever the hash. It draws $\tau\in K^{n_r+2+n_s}$, sets $`T[i,k]=\tau_{i+k}`$, and draws $`\mathrm{salt}_x\in K^{n_s}`$ for each $x$. It sends $\tau$ and the oracle with symbols $`(\mathrm{salt}_x,u_0[x]+T\,\mathrm{salt}_x)`$, from which the verifier reads $u_0[x]$. A plain prover sends $u_0$ itself.

The verifier draws $\varrho$, which fixes the weight of every bit and lane constraint. Set $r_b=X^{2^b}/(1+X^{2^b})$ for $`b<6`$, $`r_{6+b}=\varrho^{2^b}`$ for $`b<\nu+2`$, and $\mu=\varrho^{2^{\nu+2}}$. The first six coordinates can be constants because they pack 64 error bits into the 64 bits of a word, where they cannot cancel.

**Step 1 (skip six rounds).** The univariate skip of [Gruen](https://eprint.iacr.org/2024/108) handles six variables of the sumcheck in one round, by interpolating 64 constraints at a time. Index the bit constraints by $`(\iota,\xi)\in\mathcal{D}\times\{0,1\}^{\nu+8}`$, where $\iota$ and $`\xi_{<8}`$ name a row of the matrices and $`\xi_{\ge 8}`$ names the block. Let $a(Y,\xi)$ be the polynomial of degree at most 63 that interpolates $\mathsf{A}z$ over $\mathcal{D}$, and likewise $b$ and $c$. Put

```math
\Pi(Y)=\sum_{\xi}\mathrm{eq}(r,\xi)(ab+c)(Y,\xi).
```

For a valid witness $\Pi$ vanishes on $\mathcal{D}$, so $s_6$ divides it. The prover sends the 63 coefficients of $R=\Pi/s_6$, padded. The verifier draws $z$ and sets $\Gamma=s_6(z)R(z)$.

**Step 2 (sum over all products).** The lanes now join the same sumcheck, each under its own power of $\mu$. Let $a_0=a(z,\cdot)$, likewise $b_0$ and $c_0$, and $`\Psi=\sum_{l=0}^{n_a}\mu^l(\tilde{a}_l\tilde{b}_l+\tilde{c}_l)`$. Plain lanes read the variables $6,7,\ldots$ and dot lanes read $3,4,\ldots$. For $i=0,\ldots,\nu+7$, let

```math
g_0+g_1Y+g_2Y^2=\sum_{\xi''}\mathrm{eq}(r_{>i},\xi'')\Psi(\xi_{<i},Y,\xi'').
```

The prover sends $(g_1,g_2)$, padded. The verifier draws $\xi_i$ and adds $(r_i+\xi_i)g_1+(r_i+\xi_i^2)g_2$ to $\Gamma$. From here on, $a_l,b_l,c_l$ are the values of the extensions at $\xi$.

**Step 3 (prepare the products).** (Z) The claim now involves the products $a_lb_l$, and the verifier cannot multiply two unknowns. So the prover will reveal masked factors, and it first commits to the terms that the masks add to their product. With pads $`\dot{a}_l,\dot{b}_l`$, it sends $`\phi_1=\sum_l\mu^l(a_l\dot{b}_l+b_l\dot{a}_l)`$ and $`\phi_2=\sum_l\mu^l\dot{a}_l\dot{b}_l`$, both padded. The verifier draws $\lambda_1$.

**Step 4 (batch).** The prover sends $`a_l^{+}=a_l+\lambda_1\dot{a}_l`$ and $`b_l^{+}=b_l+\lambda_1\dot{b}_l`$ for $l=0,\ldots,n_a$. Everything left to check is now linear in the unknowns. The verifier draws $\alpha$, and adds the following equations with the distinct coefficients $1,\alpha,\ldots,\alpha^{2n_a+n_b+3}$:

- first, $\Gamma+\sum_l\mu^lc_l+\lambda_1\phi_1+\lambda_1^2\phi_2=\sum_l\mu^la_l^{+}b_l^{+}$;
- then the definitions of $a_0^{+}$ and $b_0^{+}$;
- then, in a fixed order, the other definitions, the equations $`\tilde{\mathsf{L}}_j(\xi_{\ge 6})=0`$, and $`\sum_j\mathrm{eq}(\xi_{<3},j)(W_j^{\mathrm{pub}}+\mathsf{x}_j)=0`$.

Only $a_0$, $b_0$ and $c_0$ read single bits of $W$. The verifier solves for their part of the sum, $c_0+\alpha a_0+\alpha^2b_0=\langle\mathsf{M},\bar{z}\rangle$, and calls the other side $\Gamma$. Here $`\bar{z}=\sum_{\beta}\mathrm{eq}(\xi_{\ge 8},\beta)z_{\beta}`$ combines the blocks. The vector $\mathsf{M}$ combines the rows of $\alpha\mathsf{A}+\alpha^2\mathsf{B}+\mathsf{C}$, each weighted by the Lagrange coefficient of its $\iota$ at $z$, times $`\mathrm{eq}(\xi_{<8},\cdot)`$.

**Step 5 (sum over one block).** All blocks share their matrices, so this inner product has only $2^{14}$ terms. Run fourteen padded plain rounds on $\tilde{\mathsf{M}}\cdot\widetilde{\bar{z}}$, with challenges $r'$. They bind the low bits of the word's index, then its row bits, then the six variables that name a bit. Put

```math
v_1=\tilde{\mathsf{M}}(r'),\qquad\epsilon_i=\mathrm{eq}(r'_{8..13},i),\qquad u^{\mathrm{row}}=r'_{8-k_0..7},\qquad u^{\mathrm{pos}}=(r'_{<8-k_0},\xi_{\ge 8}).
```

For $`i<64`$, let $`S_i=\sum\mathrm{eq}(u^{\mathrm{row}},\eta)\,\mathrm{eq}(u^{\mathrm{pos}},p)W[\eta,p]_{(i)}`$, summed over the words off the zone. The claim is now $v_1\langle\epsilon,S\rangle=\Gamma$.

**Step 6 (mask the sums of bits).** (Z) For $p\in I_m$ let $`\varpi(\eta,p)=\mathrm{eq}(u^{\mathrm{row}},\eta)\,\mathrm{eq}(u_{<5}^{\mathrm{pos}},p-64)`$, and put $`O_i=\sum\varpi(\eta,p)W[\eta,p]_{(i)}`$. The prover sends $`\phi_3=\langle\epsilon,O\rangle+W[\eta^{*},p^{*}]`$, padded. The verifier draws $\lambda_2$.

**Step 7 (from bits to words).** Each $S_i$ reads one bit of every word, but the code is linear in whole words. The *ring switch* of [Diamond and Posen](https://eprint.iacr.org/2024/504) crosses this gap, and we use it in the form of Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster), which they describe. The sum $\sum_iX^iS_i$ puts the bits back together, so it is linear in the words. Squaring fixes bits, so the same is true of $\sum_iX^iS_i^{2^j}$ for every $j$, and these 64 sums determine $S$ (Lemma 4).

The prover sends $S'=S+\lambda_2O\in F^{64}$. The verifier draws $(\sigma',\sigma'')$, and puts $\sigma_j=\sigma'$ for $`j<32`$ and $\sigma_j=\sigma''$ for $`32\le j<64`$. Let $\mathrm{wt}$ be the weight of step 5 off the zone, $\lambda_2\varpi$ on $I_m$, and 0 elsewhere. Let $`\Omega^{\mathrm{rs}}=\sum_{j<64}(\sigma_j\mathrm{wt})^{2^j}`$, entrywise. The verifier adds the two equations

```math
v_1\big(\langle\epsilon,S'\rangle+\lambda_2(\phi_3+W[\eta^{*},p^{*}])\big)=\Gamma,\qquad\sum_{j<64}\sigma_j^{2^j}\sum_{i<64}X^i(S'_i)^{2^j}=\langle W,\Omega^{\mathrm{rs}}\rangle,
```

and collects terms as $\langle W,\Omega\rangle=\theta+\langle G,\Xi\rangle$. This is the one inner product that stands for the whole circuit.

**Step 8 (fold the rows).** With $\Gamma=\theta+\langle G,\Xi\rangle$, run $k_0$ padded plain rounds on $`\sum_p\tilde{W}[\cdot,p]\,\tilde{\Omega}[\cdot,p]`$ over the row variables, with challenges $r''$. Put $`f_W=\sum_{\eta}\mathrm{eq}(r'',\eta)W[\eta,\cdot]`$, and fold $\Omega$ into $\Omega'$ likewise. With $\theta$ and $\Xi$ as updated, the claim is $\langle f_W,\Omega'\rangle=\theta+\langle G,\Xi\rangle$.

**Step 9 (fold in the masks).** (Z) The prover sends the cross terms $e_0=\langle f_W,\Xi\rangle$ and $e_2=\langle G,\Omega'\rangle$, and the verifier draws $\lambda_3$. Put

```math
f_1=f_W+\lambda_3G,\qquad\Omega_1=\lambda_3\Omega'+\Xi,\qquad\Gamma=e_0+\lambda_3\theta+\lambda_3^2e_2.
```

The claim is $\langle f_1,\Omega_1\rangle=\Gamma$, and $\Gamma$ is at last an element of $F$ that the verifier knows. The folded oracle $`\bar{u}_0[x]\in F`$ combines the entries of $u_0[x]$ as $f_1$ combines the rows, so it should be the encoding of $f_1$.

**Step 10 (switch codes).** As in Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187), the prover commits to the folded vector afresh. Each symbol opened from the old oracle is one more linear claim about that vector, so it can join the running claim. For $l=1,\ldots,J$:

1. Cut $f_l$ into rows, where row $`i<2^{k_l}`$ is $p\mapsto f_l[2^{k_l}p+i]$. The prover sends the oracle $u_l$, whose symbol $u_l[x]$ lists $`\mathrm{Enc}_{n_l}(\text{row }i)[x]`$.
2. The verifier draws $\zeta$. The prover sends $`y_o=\hat{f}_l(\zeta)`$, which singles out one of the messages near $u_l$, and a nonce.
3. In the *query round on level $l-1$*, the verifier draws $`g_{l-1}`$ check bits, one index $x_j$ in each stratum $j$, and $\gamma\in F$, all uniformly and independently. It rejects unless the check bits are zero.
4. It adds $`\gamma\,\mathrm{ten}(\zeta)+\sum_j\gamma^{j+2}\mathrm{ten}(\omega_{x_j})`$ to $\Omega_l$, and $`\gamma y_o+\sum_j\gamma^{j+2}\bar{u}_{l-1}[x_j]`$ to $\Gamma$.
5. Run $k_l$ plain rounds on $`\tilde{f}_l\tilde{\Omega}_l`$ over the low variables. Folding gives $`f_{l+1}`$, $`\Omega_{l+1}`$ and $`\bar{u}_l`$.

**Step 11 (finish).** The prover sends the $n_f$ entries of $`f_{J+1}`$ and a nonce. Run the query round on level $J$, and update the claim without the $\zeta$ terms and with powers $\gamma^{j+1}$. Run $m_J$ plain rounds, with challenges $r'''$. The verifier accepts if and only if $`\tilde{f}_{J+1}(r''')\tilde{\Omega}_{J+1}(r''')=\Gamma`$.

The check bits are the grinding. Once challenges come from a hash, the prover sends the least nonce below $2^{g+8}$ that makes all $g$ of them zero. The verifier also rejects if $z\in\mathcal{D}$, or if the challenge of a plain round in step 10 or 11 is zero, which lets its circuit divide.

**Abort rule.** The prover must refuse an invalid witness, and must output nothing if its proof fails verification. Otherwise the failed final equation can reveal which constraints the witness violates.

A hiding prover also aborts on a few rare challenges, chiefly those that could defeat its masks. It continues only if:

- $\varrho$, $\lambda_1$, $\lambda_2$, $\lambda_3$, $v_1$ and $`\mathrm{eq}(r'',\eta^{*})`$ are nonzero;
- the weights $\varpi(\eta,p)$ with $`\eta<n_r`$ span $F$ over $`\mathbb{F}_2`$; and
- the weights $\mathrm{eq}(r'',\eta)$ with $`\eta<16`$ span $F$ over $K$.

### Hash, trees and transcript

One function makes every tree and every challenge. Let $`h_{\mathsf{t}}(k,m)`$ be the first 32 bytes of output block $\mathsf{t}$ of keyed BLAKE3, with the 32-byte key $k$, on the 64-byte input $m$. It costs one call. We treat the three 32-byte thirds of $(k,m)$ alike, and call them *slots*.

The number $`\mathsf{t}<2^{58}`$ is a *tweak*, which gives each place in a proof its own function at no cost. It injectively encodes the kind of call, the shape, the level, the step or height, the index, and a squeeze counter for long challenges. Distinct shapes must have distinct shape fields, and applications use other kinds of call.

**Leaf.** Symbol $x$ of level $l$, salt first, is hashed by a chain. The first call takes 96 bytes. Each later call takes the previous output and 64 more bytes, padded with zeros.

**Stratum tree.** Two levels of ternary nodes have nine places, and we use eight of them to resolve three bits $(c_0,c_1,c_2)$ of the index. The child sits in slot $\mathrm{lo}$ of lower call number $\mathrm{hi}$, whose output sits in slot $\mathrm{hi}$ of the upper call, where

```math
(\mathrm{hi},\mathrm{lo})=\begin{cases}(c_1,c_0)&\text{if }c_2=0,\\(c_0,2)&\text{if }c_2=1\text{ and }c_1=0,\\(2,c_0)&\text{if }c_2=c_1=1.\end{cases}
```

This is a bijection onto $`\{0,1,2\}^2\setminus\{(2,2)\}`$. Each bit left over uses one binary call with a zero key, and a shape may also use such calls throughout.

The verifier $V$ of our theorems takes the unused slot $(2,2)$ as free proof data. The prototype fixes it to zero, inside and outside the circuit, so it accepts a subset of what $V$ accepts.

**Root.** The $t_l$ stratum roots are hashed in a chain, three in the first call and two in each later one. The result fills one slot of the transcript. The verifier opens one leaf in each stratum, so it recomputes every stratum root, and none has to be sent. This is the layout of FORS in [SPHINCS+](https://eprint.iacr.org/2019/1086), by Bernstein et al., which [Srivastava, Baksi and Debnath](https://eprint.iacr.org/2023/411) survey in their Section 8.

**Transcript.** The state is updated as $`\mathrm{st}\gets h_{\mathsf{t}}(\mathrm{st},\text{next 64 bytes})`$, with the step number in $\mathsf{t}$. The first call takes a *circuit key* and $\mathsf{x}$. The second takes the level-0 root, ahead of $\tau$. To draw a challenge, we evaluate the round's last call under successive squeeze counters, on the same input. The challenge is cut from disjoint bits of the resulting squeeze blocks $`h_{\mathsf{t},0}(k,m),h_{\mathsf{t},1}(k,m),\ldots`$, and block 0 is also the next state.

The circuit key, $\mathsf{x}$ and the shape must together determine the circuit. A wallet circuit's key is a digest of its matrices and shape, so its proofs are valid under any registry of circuits that lists it (Section F). Merge circuits share one key, and carry their number in $`\mathsf{x}_5`$. The wallet circuits' keys must differ from one another and from the shared key. A clash would be a collision of $h$, and the prototype does not test for one.

Keys are constants, which our games fix with the circuits before the random oracle is drawn. So the theorems do not cover a circuit chosen afterward, and the digests that give keys must use tweaks outside the random oracle's. The prototype gives these tweaks the transcript's kind, with level fields that transcripts leave unused.

## C. Lemmas

A cheating prover need not commit to codewords. The first lemmas say that whatever it commits to is close to only a few of them, that folding rarely brings a new one close, and that the queries catch a message that is not close.

Fix a level and drop its index. Choose an integer threshold $A\le n$ with $A^2>nD$, so that $A>D$. This is what it means to stay inside the Johnson radius. For an oracle $u\in(F^s)^n$ with $s$ rows, the *list* $\Lambda(u)$ is the set of $s$-tuples of messages whose encodings all agree with $u$ on a common set of at least $A$ positions. An oracle is a *codeword on $\mathcal{S}$* if each of its rows agrees on $\mathcal{S}$ with a polynomial of degree at most $D$.

**Lemma 1 (list size).** $|\Lambda(u)|\le L:=\lfloor n(A-D)/(A^2-nD)\rfloor$.

*Proof.* Two distinct tuples differ in some row, so their agreement sets share at most $D$ points. Take $N$ tuples from the list, shrink each one's set to size $A$, and let $c_x$ count the sets that contain $x$. Then $\sum c_x=NA$, and

```math
(NA)^2/n\le\sum c_x^2\le NA+N(N-1)D.
```

Dividing by $N$ and rearranging gives $N(A^2-nD)\le n(A-D)$. $\square$

Next, suppose that a random combination $f+zg$ of two rows matches a codeword on a large set. We want to conclude that $f$ and $g$ each match a codeword on that same set. This is called *mutual correlated agreement*, and it fails for only a few $z$.

**Lemma 2a (agreement on lines).** Let $f,g\in F^n$, on distinct points $\alpha_1,\ldots,\alpha_n\in F$. Call $z\in F$ *bad* if some polynomial $P_z$ of degree at most $D$ has a full agreement set $`\mathcal{S}_z`$ with $f+zg$ of size at least $A$, while $f$ or $g$ is not a codeword on $`\mathcal{S}_z`$. A *certificate* is a triple of positive integers $(\mathsf{m},\mathsf{b},\mathsf{h})$ with $D\mathsf{b}\le\mathsf{m}A$, $\mathsf{h}\ge\max(\mathsf{b},\mathsf{m})$ and

```math
\sum_{j=0}^{\mathsf{b}}(\mathsf{m}A-Dj)(\mathsf{h}+1-j)>n\sum_{i=0}^{\mathsf{m}-1}(\mathsf{m}-i)(\mathsf{h}+1-i).
```

Given a certificate, and with $\vartheta=(n-D)/(A-D)$, the number of bad $z$ is at most

```math
B:=\lfloor 2\mathsf{bh}+\vartheta(\mathsf{b}+\mathsf{h}(1+4D\mathsf{b}))+(n-D)\mathsf{b}\rfloor.
```

Up to a little slack, this is the bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) for lines (their Lemma 5.3 and Theorem 5.12). The inequality says that an interpolation problem has more unknowns than equations. Stating it as a certificate lets us [search for the three integers](../../code/short-proofs/blake3-leaf-proof/shapes.py) for each shape and check them exactly. Section H lists those of the main shape.

*Proof.* The two side conditions make every factor in both sums non-negative. So the triple is a certificate at $\ell=1$ in the sense of Section A of [our proof of that bound](johnson-correlated-agreement.md), and the two notions of bad agree by Lemma 1(a) there. Part 1 of its theorem bounds the count by $(2\mathsf{b}-1)\mathsf{h}+\vartheta(\mathsf{b}+\mathsf{h}(1+4D\mathsf{b}))+(n-D-1)\mathsf{b}$. The expression in $B$ is larger by $\mathsf{h}+\mathsf{b}$, and is the one that Lean proves, as `CorrAgreeCount.bad_count`. $\square$

Our folds combine many pairs of rows at once. That costs almost nothing more, because a random combination of the pairs reduces them to one.

**Lemma 2b (agreement for many rows).** For $u,v\in(F^s)^n$, call $z$ *exceptional* if, for some $\mathcal{S}$ of size at least $A$, the oracle $u+zv$ is a codeword on $\mathcal{S}$ and $(u,v)$ is not. At most $B'=Bq/(q-1)$ values are exceptional. For any other $z$, let $c\in\Lambda(u+zv)$ have full agreement set $\mathcal{S}$. Then $c=f+zg$ for the pair $(f,g)\in\Lambda(u,v)$ that interpolates the rows on $\mathcal{S}$, and this pair also has full agreement set $\mathcal{S}$.

*Proof.* For each exceptional $z$, fix such a set $`\mathcal{S}_z`$. Let $V_z$ be the set of $a\in F^s$ for which $a\cdot u$ and $a\cdot v$ are both codewords on $`\mathcal{S}_z`$. It is a subspace that misses some unit vector, so a uniform $a$ lies outside it with probability at least $1-1/q$. Hence some one $a$ lies outside $V_z$ for at least a $1-1/q$ fraction of the exceptional $z$.

Each such $z$ is bad for $(a\cdot u,a\cdot v)$. Indeed, $`a\cdot u+z\,a\cdot v`$ is a codeword on $`\mathcal{S}_z`$. If $z$ were not bad, both rows would be codewords on the full agreement set, which contains $`\mathcal{S}_z`$, and $a$ would lie in $V_z$. So that fraction has at most $B$ elements.

For any other $z$, the pair $(u,v)$ is a codeword on $\mathcal{S}$. Since $|\mathcal{S}|>D$, the interpolants are unique and $f+zg=c$. Wherever $(f,g)$ agrees with $(u,v)$, $c$ agrees with $u+zv$, so the pair's agreement set is exactly $\mathcal{S}$. $\square$

A sumcheck round folds two halves into $(1+z)u'+zu''$, and may carry a further row $w$ along unchanged. This is the case $u=(u',w)$ and $v=(u'+u'',0)$. An invertible linear map identifies $\Lambda(u,v)$ with $\Lambda(u',u'',w)$, because a zero row interpolates to zero.

Drawing one query from each stratum loses nothing against drawing all of them from the whole codeword. A cheat does best by spreading its agreement evenly, and then the two are the same.

**Lemma 3 (stratified queries).** Let $|\mathcal{S}|\le A-1$, and let each $x_j$ be uniform in stratum $j$, independently. Then all the $x_j$ lie in $\mathcal{S}$ with probability at most $((A-1)/n)^t$.

*Proof.* The probability is the product of the $t$ densities of $\mathcal{S}$ in the strata, whose mean is $|\mathcal{S}|/n$. Apply the inequality of arithmetic and geometric means. $\square$

The last two lemmas collect the algebra of step 7 and of the sumchecks.

**Lemma 4 (ring switch).**

- (a) If $`S_i=\sum_x\mathrm{wt}(x)W(x)_{(i)}`$, then $`\sigma^{2^j}\sum_iX^iS_i^{2^j}=\sum_x(\sigma\,\mathrm{wt}(x))^{2^j}W(x)`$.
- (b) If $\delta\in F^{64}$ and $\sum_iX^i\delta_i^{2^j}=0$ for all $`j<64`$, then $\delta=0$.
- (c) At $r$, the extension of $x\mapsto\mathrm{eq}(u,x)^{2^j}$ is $\prod_b(1+u_b^{2^j}+r_b)$, and that of $\mathrm{ten}(Z)$ is $\prod_b(1+r_b+r_bs_b(Z))$.

*Proof.* (a) Squaring is additive and fixes bits, and $`\sum_iX^iW(x)_{(i)}=W(x)`$.

(b) Take the $2^j$-th root of equation $j$. On $K$ that root is the power $2^{64-j}$, so $\delta$ lies in the right kernel of the square matrix $`((X^i)^{2^j})_{j,i<64}`$. A nonzero vector in the left kernel would give a nonzero additive polynomial of degree at most $2^{63}$ that vanishes on every $X^i$, and hence on all $2^{64}$ elements of $K$. So the matrix is invertible.

(c) Both tables are products over $b$. At the bit values $(0,1)$, their factors are $(1+u_b^{2^j},u_b^{2^j})$ and $(1,s_b(Z))$. Extend each factor, using $(1+r)(1+u)+ru=1+u+r$. $\square$

**Lemma 5 (rounds).** Let $g$ have degree at most 2, and let the prover's message be arbitrary.

- (a) In step 2, the new claim is $\bar{g}(\xi_i)$ for a quadratic $\bar{g}$ with $(1+r_i)\bar{g}(0)+r_i\bar{g}(1)=\Gamma$.
- (b) In a plain round, it is $\bar{g}(r)$ for a quadratic $\bar{g}$ with $\bar{g}(0)+\bar{g}(1)=\Gamma$.
- (c) $\langle f+\lambda G,\lambda\Omega+\Xi\rangle=\langle f,\Xi\rangle+\lambda(\langle f,\Omega\rangle+\langle G,\Xi\rangle)+\lambda^2\langle G,\Omega\rangle$.

So in (a) and (b), if $\Gamma$ differs from the same combination of $g(0)$ and $g(1)$, then the new claim equals the value of $g$ for at most two challenges. If $\Gamma$ and the message are right, then $\bar{g}=g$.

*Proof.* In (a), $\bar{g}$ has the coefficients $\Gamma+r_i(g_1+g_2),g_1,g_2$, and the combination takes $c_0+c_1Y+c_2Y^2$ to $c_0+r_i(c_1+c_2)$. In (b), the coefficients are $g_0,\Gamma+g_2,g_2$, and the combination is $c_1+c_2$. In both cases, the combination and the two coefficients sent determine the third. For (c), expand. $\square$

### The final weight

The verifier's last check needs $`\tilde{\Omega}_{J+1}(r''')`$. The weight $\Omega$ is as large as the witness, so the verifier cannot build it and fold it. But it is a sum of pieces, and all but one of them have a short formula.

Let $\rho\in F^{m_0}$ collect the challenges of the plain rounds of steps 10 and 11. Folding is linear, so $`\tilde{\Omega}_{J+1}(r''')`$ is $\lambda_3\tilde{\Omega}(r'',\rho)+\tilde{\Xi}(\rho)$, plus one term for each $\gamma^i\mathrm{ten}(Z)$ that was added to some $\Omega_l$. That term is its extension at the last $`m_{l-1}`$ coordinates of $\rho$, which Lemma 4(c) gives. In plain shapes the first part is just $\tilde{\Omega}(r'',\rho)$, without the zone's terms below.

The vector $\Xi$ has at most 159 nonzero entries. The weight $\Omega$ is the sum of $\Omega^{\mathrm{rs}}$, the single entry $v_1\lambda_2$ at $`(\eta^{*},p^{*})`$, and $`\prod_ir'_i`$ times the weights that step 4 puts on the lanes, the linear tables and the public words. The lanes and linear tables are the piece with no short formula, and we write $v_2$ for the extension of their weights at $(r'',\rho)$.

For $\Omega^{\mathrm{rs}}$, observe that $\mathrm{wt}$ is the full table of $\mathrm{eq}$, plus its restriction to the subcube $`p<256`$, which cancels it there, plus $\lambda_2\varpi$ on the subcube $I_m$. Put $\varphi_b=1+(u_b^{\mathrm{pos}})^{2^j}+\rho_b$, and let $\varphi^{\mathrm{row}}$ be the product of the same factors for $(u^{\mathrm{row}},r'')$. Then term $j$ of $\tilde{\Omega}^{\mathrm{rs}}$ is

```math
\sigma_j^{2^j}\varphi^{\mathrm{row}}\Big(\prod_b\varphi_b+\prod_{b<8}\varphi_b\prod_{b\ge 8}(1+u_b^{\mathrm{pos}})^{2^j}(1+\rho_b)+\lambda_2^{2^j}(1+\rho_5)\rho_6(1+\rho_7)\prod_{b<5}\varphi_b\prod_{b\ge 8}(1+\rho_b)\Big).
```

So $V$ splits in two. A succinct part $V'$ takes $v_1$ and $v_2$ as inputs, and this is what a merge circuit runs. The rest computes $v_1$ and $v_2$ from the public matrices, in time linear in their number of nonzero entries.

## D. Round-by-round knowledge soundness

The first commitment leaves the prover a short list of possible witnesses. If none of them is valid, the verifier's running claim is false for every one. We show that each challenge is unlikely to make it true for any of them, and that a fold or a new commitment is unlikely to bring in a newcomer for which it is true. Yet the verifier accepts only if the claim is true of the final vector.

**Theorem 1 (round errors).** Choose thresholds $A_0,\ldots,A_J$ with certificates, giving the bounds $L_l$ and $`B'_l`$ of Lemmas 1 and 2b, and put $`L_{J+1}=1`$. Then the IOP has the following round-by-round knowledge errors, and its extractor $E$ runs in time quasi-linear in the total length of the oracles.

| Challenge | Error |
|---|---|
| $\varrho$ | $(n_a+1)2^{\nu+2}L_0/q$ |
| $z$ | $126L_0/q$ |
| $\xi_i$, $\lambda_1$, $`r'_i`$ | $2L_0/q$ |
| $\alpha$ | $(2n_a+n_b+3)L_0/q$ |
| $\lambda_2$ | $L_0/q$ |
| $(\sigma',\sigma'')$ | $2^{31}L_0/q$ |
| A fold of level $l$ (steps 8 and 10), and $\lambda_3$ with $l=0$ | $`(B'_l+2L_l)/q`$ |
| $\zeta$ after $u_l$ | $`\binom{L_l}{2}D_{l-1}/q`$ |
| The query round on level $l$ | $`2^{-g_l}\big[((A_l-1)/n_l)^{t_l}+(t_l+1)L_{l+1}/q\big]`$ |
| $`r'''_i`$ | $2/q$ |

In the main shape, the weakest round is the query round on level 0. Its threshold is about a fifth of the codeword, so each of the 48 openings is worth 2.29 bits. That makes 110 bits, and grinding adds 18.

*Proof.* After each challenge we define, from the transcript so far, a set of *candidates* and what it means for one to be *live*. We give sets $`\mathrm{Bad}_i`$ of the stated density with the following property. If no challenge so far is bad or has nonzero check bits, then every live candidate has a live *parent* among the candidates before the challenge.

*Level-0 candidates.* Whatever the prover commits to, $u_0[x]\in K^{n_r+3}$ is fixed before $\varrho$. Read it as $n_r$ rows over $K$, $2^{k_0}-n_r$ zero rows and one row over $F$, and let $\Lambda_0=\Lambda(u_0)$. Every $(W,G)\in\Lambda_0$ has the right format. Each row of $W$ interpolates more than $D_0$ values in $K$ at points in $K$, so it lies in $K$. The zero rows stay zero, and so do the positions $p\ge N_0$.

Through step 7 the candidates are $\Lambda_0$, and each is its own parent. A candidate fixes all the pads, and hence the value of every message and of $\Gamma$. We call a value *true* if an honest prover would compute it from $(W,G)$. Let $\mathrm{Bad}$ be the set of challenges that make live some candidate that was not. It suffices to bound this for one such candidate, and to multiply by $L_0$ (Lemma 1).

Before $\varrho$, live means that $W$ is valid. Let $`\Theta=\sum_{l\ge 1}\mu^l\,\widetilde{\mathrm{err}}_l(r_{\ge 6})`$ be the lanes' combined error.

*After $\varrho$,* live means that $\Pi(\iota)+\Theta=0$ for all $\iota\in\mathcal{D}$, and that (linear) and (public) hold. A candidate that fails one of the last two cannot become live, so suppose that it fails (bits) or (lanes). Since $r_b/(1+r_b)=X^{2^b}$, we have $`\mathrm{eq}(r_{<6},w)=\varkappa X^w`$ for $`w<64`$, with $`\varkappa=\prod_{b<6}(1+r_b)\ne 0`$. So $`\Pi(\iota)=\widetilde{\mathrm{err}}_{0,\iota}(r_{\ge 6})`$ for the table

```math
\mathrm{err}_{0,\iota}(\xi')=\varkappa\sum_wX^w(ab+c)(\iota,w,\xi'),
```

whose entry is zero only if all 64 bits $(ab+c)(\iota,w,\xi')$ are zero. A nonzero table has a nonzero extension. Substituting $`r_{6+b}=\varrho^{2^b}`$ sends distinct monomials to distinct powers of $\varrho$ below $2^{\nu+2}$, and the factors $\mu^l$ shift the tables into disjoint ranges of degree. So for some $\iota$, $\Pi(\iota)+\Theta$ is a nonzero polynomial in $\varrho$ of degree below $(n_a+1)2^{\nu+2}$.

*After $z$,* live means that $\Gamma=\Pi(z)+\Theta$, and that (linear) and (public) hold. The polynomial $s_6R+\Pi+\Theta$ has degree at most 126, and equals $\Pi(\iota)+\Theta$ on $\mathcal{D}$. So it is nonzero if one of those values was.

*After $\xi_i$,* live means that $`\Gamma=\sum_{\xi''}\mathrm{eq}(r_{>i},\xi'')\Psi(\xi_{\le i},\xi'')`$, and that the tables $`\mathsf{L}_j`$ and $W^{\mathrm{pub}}+\mathsf{x}$ vanish when partially evaluated at the challenges so far. For $i=-1$ this is the previous condition. The weights $\mathrm{eq}(r_b,\cdot)$ sum to 1 over the variables that a lane ignores, and in a dot lane the variables 3 to 5 give the weights in $`\mathrm{err}_l`$. If the equation for $\Gamma$ failed, Lemma 5(a) leaves two challenges that mend it. If a partial table was nonzero, then either it does not read variable $i$, or it has an entry that is a nonzero polynomial of degree at most 1 in $\xi_i$.

*After $\lambda_1$,* live means that the linear and public values vanish and that $\delta_0+\lambda_1\delta_1+\lambda_1^2\delta_2=0$. Here $\delta_0=\Gamma+\Psi(\xi)$, and $\delta_1,\delta_2$ are the errors in $\phi_1,\phi_2$. If $\delta_0\ne 0$, there are at most two roots.

*After $\alpha$,* live means that $\langle\mathsf{M},\bar{z}\rangle=\Gamma$. The error of this equation is a polynomial in $\alpha$, whose coefficients are the errors of the equations that step 4 adds. If every $a_l^{+}$ and $b_l^{+}$ is true, expanding the products shows that the first error is $\delta_0+\lambda_1\delta_1+\lambda_1^2\delta_2$. So some coefficient is nonzero.

*After $`r'_i`$,* live means that $\Gamma$ is the remaining sum, and Lemma 5(b) applies. At the end of step 5, $\widetilde{\bar{z}}(r')=\langle\epsilon,S\rangle$.

*After $\lambda_2$,* live means that the first equation of step 7 holds with the true $S'$. Its error is $\delta+\lambda_2v_1\delta'$, where $\delta\ne 0$ is the previous error and $\delta'$ is the error in $\phi_3$. This has at most one root.

*After $(\sigma',\sigma'')$,* live means that the sum of the two equations of step 7 holds. Let $\delta\in F^{64}$ be the error in $S'$, and put $\Delta_j=\sum_iX^i\delta_i^{2^j}$. By Lemma 4(a), the error of the sum is $\delta''+\sum_j\sigma_j^{2^j}\Delta_j$, where $\delta''$ is the error of the first equation. If $\delta=0$, this is the constant $\delta''\ne 0$. Otherwise some $\Delta_j\ne 0$, by Lemma 4(b). Fix whichever of $\sigma'$ and $\sigma''$ is not $\sigma_j$. What remains is a non-constant polynomial of degree at most $2^{31}$, either in $\sigma'$ or in $(\sigma'')^{2^{32}}$, which is also uniform. This is why step 7 draws two challenges: one alone would give degree $2^{63}$.

*Folds.* After each fold, the candidates are the list of the folded oracle, with the row of $G$ carried along in step 8. A candidate is live if its inner product with the equally folded weight is $\Gamma$.

Here $\mathrm{Bad}$ has two parts. One is the exceptional values of Lemma 2b. The other holds, for each previous candidate that was not live, the challenges at which its fold is live. There are at most two of these by Lemma 5(b), since a candidate and its fold share $G$, and hence the pads. For $\lambda_3$, use Lemma 2b with $u$ the folded row and $v$ the row of $G$. By Lemma 5(c), the error is then a quadratic in $\lambda_3$ whose middle coefficient is the previous error. Outside $\mathrm{Bad}$, every candidate is the fold of the parent that Lemma 2b gives it, and that parent must be live if the candidate is.

*Code switch.* Before $u_l$, the candidates are $`\Lambda(\bar{u}_{l-1})`$. After $\zeta$, they are the tuples in $\Lambda(u_l)$. Interleaving the rows of such a tuple gives a level-$`(l-1)`$ message $f$, because $`N_{l-1}=2^{k_l}N_l`$. It is live if $`f\in\Lambda(\bar{u}_{l-1})`$ and $\langle f,\Omega_l\rangle=\Gamma$, and it is then its own parent. Let $\mathrm{Bad}$ be the set of $\zeta$ at which two candidates have the same $\hat{f}(\zeta)$. There are at most $`D_{l-1}`$ such values for each pair.

After the query round, live means that the updated claim holds. If $\zeta$ was bad, let this round's $\mathrm{Bad}$ be empty. Otherwise at most one candidate $`f^{*}`$ has $`\hat{f}^{*}(\zeta)=y_o`$, so the queries have to catch only that one, and not the whole list. If $`f^{*}`$ exists and is outside $`\Lambda(\bar{u}_{l-1})`$, its encoding agrees with $`\bar{u}_{l-1}`$ on at most $`A_{l-1}-1`$ positions. Call a vector of indices *blind* if it lies inside that set. Lemma 3 bounds how often this happens.

Take a vector that is not blind, and a candidate $f$ that was not live. Then $f$ violates the old claim, or the equation $\hat{f}(\zeta)=y_o$, or, being $`f^{*}`$, some equation $`\hat{f}(\omega_{x_j})=\bar{u}_{l-1}[x_j]`$. So its error is a nonzero polynomial in $\gamma$ of degree at most $`t_{l-1}+1`$. Let $\mathrm{Bad}$ be the set of challenges with zero check bits and either a blind vector or a root of such a polynomial.

In step 11 the single candidate is $`f^{*}=f_{J+1}`$, a level-$`J`$ message, whose parent is itself as an element of $`\Lambda(\bar{u}_J)`$. The same argument applies, and Lemma 5(b) covers the last rounds.

*Extraction.* Acceptance says that $`f_{J+1}`$ is live at the end. So if no challenge was bad, its chain of parents ends in a valid $W$. The extractor follows that chain, and never has to decode a list. For $l=J,\ldots,0$, it encodes $`f_{l+1}\in\Lambda(\bar{u}_l)`$, finds the set $\mathcal{S}$ on which that agrees with $`\bar{u}_l`$, and interpolates every row of $u_l$ on $D_l+1$ points of $\mathcal{S}$. By Lemma 2b, all the parents through the folds of level $l$ have the same agreement set $\mathcal{S}$. So this yields $f_l$, and at $l=0$ it yields $(W,G)$. Evaluation, interpolation and the change to the basis $\chi_p$, by recursive division by the $s_b$, all take quasi-linear time per row. $\square$

It remains to see that an honest prover succeeds. The only delicate point is that the weights on its masks almost always span $F$, as the abort rule demands.

**Lemma 6 (completeness).** For valid $W$, the honest final equation holds for all randomness and all challenges. For uniform challenges and $m_0\le 17$, an attempt aborts with probability below $2^{-184}$.

*Proof.* For valid $W$, $\Pi$ vanishes on $\mathcal{D}$ and $\Theta=0$, so $R$ is a polynomial of degree at most 62. The honest $(W,G)$ and its folds are candidates with full agreement. With true messages, every error polynomial in the proof of Theorem 1 is zero.

*The span over $`\mathbb{F}_2`$.* If $V$ is the span of the table $`\mathrm{eq}(r_{<b},\cdot)`$, then that of $`\mathrm{eq}(r_{\le b},\cdot)`$ is $V+r_bV$. So we expect each new variable to double the dimension, until it reaches 192.

Let $V\subseteq F$ be a subspace of dimension $v$, and let $r$ be uniform. A pair of nonzero elements $(a,a')$ has $a=ra'$ for just one $r$, so on average $V\cap rV$ has fewer than $2^{2v}/q$ nonzero elements. The annihilator of $V+rV$ under the trace form is $U\cap r^{-1}U$, where $U$ has dimension $192-v$, and the same count applies to it. By Markov's inequality, for $`w<\min(2v,192)`$, the probability that $r\ne 0$ and $\dim(V+rV)\le w$ is at most

```math
\pi(v,w)=\frac{1}{q}\min\left\{\frac{2^{2v}}{2^{2v-w}-1},\ \frac{2^{2(192-v)}}{2^{192-w}-1}\right\}.
```

Let $\Phi_b(v)$ be the largest probability of failing to reach $F$ from dimension $v$, with $b$ variables left. Then

```math
\Phi_b(v)\le\Phi_{b-1}(\min(2v,192))+\Phi_{b-1}(v)/q+\sum_{v\le w<\min(2v,192)}\pi(v,w)\Phi_{b-1}(w).
```

[Evaluating this](../../code/short-proofs/blake3-leaf-proof/span.py) gives $`\Phi_9(1)<13/q`$. The weights $\varpi(\eta,p)$ with $`\eta<16`$ form such a table in nine independent challenges, times a factor that vanishes with probability at most $k_0/q$.

*The span over $K$.* Let $V$ be a proper nonzero $K$-subspace of $F$. The set of $r$ with $rV\subseteq V$ is a field between $K$ and $F$, so it is $K$. Four variables therefore fail to span $F$ only if three of them lie in $K$, which has probability at most $4\cdot 2^{-384}$. Again there is a common factor, which vanishes with probability at most $k_0/q$.

*The rest.* The value $v_1$ is a nonzero polynomial in the challenges, of total degree at most $63+8+2+14=87$. The other tests, the prover's and the verifier's, cost $(4+k_0+64+m_0)/q$. A nonce is missing with probability at most $e^{-256}$ per level. The sum is below $`(13+87+68+18+17+1)/q=204/q<2^8/q`$. $\square$

## E. Extraction from a non-interactive proof

The extractor of Theorem 1 needs whole oracles, and a proof shows only a few of their symbols. But a prover must ask the random oracle for every hash that it uses. So we can start from the query that gave a challenge, look up which query gave each digest in its input, and continue down through the transcript and the trees. This *reading* recovers everything to which the prover had committed when it asked for the challenge.

Three things can go wrong. The challenge may be bad. Two queries may give the same digest. Or a late query may hit a digest that was already in use, and so fill in a commitment after the fact. Tweaks keep the last two rare. An old query holds up to four digests, three in its slots and one as its answer, but each belongs to a different tweak. So it offers a new query at most one target.

We count these events by the *instability* method of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) and of [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166). It asks how likely one more answer is to turn a good log into a bad one, or a bad one into a good one. The second direction matters because a quantum adversary can erase a query.

### The model

We bundle a call's squeeze blocks into one answer, $`H(I)=(h_{\mathsf{t},0}(k,m),h_{\mathsf{t},1}(k,m),\ldots)`$ for the input $I=(\mathsf{t},k,m)$, with one fixed number of blocks. $H$ is a random oracle on the tweaks of leaves, trees, roots and transcripts. The relation calls the concrete function on other tweaks, and does not depend on $H$. A query for one block costs one query to $H$. For a quantum query, we put the other output registers in uniform superposition.

A *database* $\Delta$ is a finite partial function from inputs to answers. The *digest* of an entry is block 0 of its answer, and $\mathrm{Col}$ is the set of databases that have two entries with equal tweak and digest.

A *reading rule* consists of a strict partial order $\prec$ on tweaks and a deterministic procedure. Given $\Delta\notin\mathrm{Col}$, an input $I$ issues a sequence of *pointers* $(\mathsf{t}',d)$ with $\mathsf{t}'\prec\mathsf{t}(I)$, at most one for each tweak. A pointer resolves to the entry with tweak $\mathsf{t}'$ and digest $d$, together with the reading of that entry's input, or to nothing if there is no such entry. Each pointer may depend on $I$ and on the earlier resolutions. The reading $`\mathrm{read}_{\Delta}(I)`$ is $I$ with all its resolutions.

For each reading, let $\mathrm{Bad}(\mathrm{read})$ be any set of answers of density at most $\varepsilon$. The set $\mathsf{P}$ of bad databases consists of $\mathrm{Col}$ and the databases that have an entry with $`\Delta(I)\in\mathrm{Bad}(\mathrm{read}_{\Delta}(I))`$.

### The bound

**Lemma 7 (instability).** Let $`I\notin\mathrm{dom}\,\Delta`$, let $U$ be a uniform answer, and put $\Delta'=\Delta[I\mapsto U]$. If $\Delta\notin\mathsf{P}$, then $\Pr[\Delta'\in\mathsf{P}]\le\varepsilon+|\Delta|/2^{256}$. If $\Delta\in\mathsf{P}$, then $\Pr[\Delta'\notin\mathsf{P}]\le|\Delta|/2^{256}$.

*Proof.* A new entry cannot remove a collision, so let $\Delta\notin\mathrm{Col}$. Let $Z$ hold the digests of the entries with tweak $\mathsf{t}(I)$, and the values $d$ of the pointers $(\mathsf{t}(I),d)$ that entries of $\Delta$ issue. An issuer has a strictly larger tweak, so each entry contributes at most one element, and $|Z|\le|\Delta|$.

Suppose that the digest of $U$ is outside $Z$. Then $\Delta'\notin\mathrm{Col}$. By induction along $\prec$ and along each sequence of pointers, no old reading changes, so an old entry is bad in $\Delta'$ exactly when it was bad in $\Delta$. The reading of $I$ resolves only tweaks below $\mathsf{t}(I)$, so it does not depend on $U$, and $U$ is bad for it with probability at most $\varepsilon$. $\square$

**Lemma 8 (database bound).** After $Q$ classical queries, $\Pr[\Delta\in\mathsf{P}]\le Q\varepsilon+Q^2/2^{257}$. After $Q$ quantum queries to the compressed oracle, the measured database is in $\mathsf{P}$ with probability at most $10Q^2(\varepsilon+Q/2^{256})$.

*Proof.* Classically, sample the answers one at a time and sum Lemma 7 over $|\Delta|=0,\ldots,Q-1$.

For quantum queries we follow [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270). A *transition capacity* bounds the amplitude that one query can move from one set of databases into another. Let $`\mathsf{SZ}_s`$ be the set of databases of size at most $s$, and apply their equations (3) and (4) to $`\mathsf{P}_s=\mathsf{P}\cup\neg\mathsf{SZ}_s`$. The square root of our probability is then at most the sum, over $s=1,\ldots,Q$, of the capacities from $`\mathsf{SZ}_{s-1}\setminus\mathsf{P}`$ to $`\neg\mathsf{SZ}_s`$ and to $\mathsf{P}$. The first of these vanishes, since a query adds at most one entry.

Their Theorem 2.4 bounds the second by the maximum of $\sqrt{10\Pr[U\in\mathcal{L}]}$ over $`I\notin\mathrm{dom}\,\Delta`$ and $|\Delta|\le s-1$. Every answer in $\mathcal{L}$ moves $\Delta$ out of $\mathsf{P}$ if $\Delta\in\mathsf{P}$, and into $\mathsf{P}$ otherwise. Lemma 7 bounds both cases. $\square$

**Theorem 2 (knowledge soundness).** Consider the game of Section A in this model. Let $\varepsilon$ be the largest round error of the listed shapes, and let $k_V$ bound the number of calls that $V$ makes on all the adversary's proofs. A classical adversary wins with probability at most

```math
Q\varepsilon+Q^2/2^{257},\qquad Q=q_A+k_V,
```

and a quantum adversary with probability at most

```math
10Q^2(\varepsilon+Q/2^{256})+2k_V/2^{256},\qquad Q=q_A+2k_V.
```

*Proof.* In each shape, every slot that holds a hash output has one child tweak, and different slots of a call have different child tweaks. The child relation is acyclic: leaves come first, then trees by height, then roots, then the transcript by step. So pointing from each such slot to its child tweak is a reading rule.

If $I$ is the last call of round $i$, parse $`\mathrm{read}_{\Delta}(I)`$ as a prefix of the IOP. The first call gives the circuit and $\mathsf{x}$, and the transcript chain gives the messages and earlier challenges. A leaf whose path or chain is incomplete is read as the zero symbol, and zero padding and unused slots are ignored. Let $\mathrm{Bad}$ be the set of answers whose challenge lies in $`\mathrm{Bad}_i`$ of that prefix. Let it be empty if the transcript chain is incomplete, the circuit is not listed, or $I$ is any other call. A uniform answer gives a uniform challenge, check bits included, so the density is at most $\varepsilon$.

Run the adversary, and then $V$. Suppose that the final $\Delta$ is outside $\mathsf{P}$ and contains all of $V$'s calls with their answers, and take an accepted proof. There are no collisions, so each pointer along $V$'s transcript, root chains, paths and leaf chains resolves to $V$'s own call. The prefixes therefore extend one another, to one IOP transcript with $V$'s messages and challenges, in which each opened symbol is the one read at its index. The IOP verifier accepts it and no challenge is bad, so the extractor $E$ of Theorem 1 returns a valid witness. This holds for every accepted proof at once.

Classically $\Delta$ is the log, and Lemma 8 finishes the proof. In the quantum game, repeat $V$'s calls once. The answers repeat, since the compressed oracle simulates $H$ perfectly. By Lemma 2.6 of Don, Fehr, Majenz and Schaffner, the measured $\Delta$ contains them except with probability $2k_V/2^{256}$. $\square$

With $\varepsilon=2^{-128}$, the quantum bound reaches 1 at $2^{62.3}$ queries. The round error sets that limit, since the collision term alone would allow $2^{84.2}$. Reaching $2^{64}$ takes 3.3 more bits in $\varepsilon$, which for the main shape is one or two more openings per level.

Proofs are malleable, through their unused slots and their choice of nonces, so identifiers must not depend on a proof's bytes.

**The extractor's cost.** Classically the extractor sorts the log, reads at most one entry for each tweak of a proof's shape, and runs $E$. In the quantum game it also runs the compressed oracle, which holds up to $Q$ entries in superposition. With plain gates that takes time $O(Q^2)$ up to a polynomial in the lengths, as Theorem 4.2 of Don, Fehr, Majenz and Schaffner states. With quantum RAM it takes polynomially many gates per query, for a small error (Lemma 6 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md)).

This cost matters when an extracted witness is used to break an assumption on other tweaks, such as the preimage of Section G or a collision in a payment's own hashes. Simulating the oracle makes no calls on those tweaks, so a bound that counts only such calls loses nothing. An assumption that counts time must hold at the extractor's time. With plain gates, [that is](../../code/short-proofs/blake3-leaf-proof/margins.out) $2^{124.6}$ at $Q=2^{62.3}$, and it passes the $2^{85}$ queries of a generic quantum search for a collision once $Q$ exceeds $2^{43}$.

### What we assume of BLAKE3

Our calls put a child or data in the key slot. Inside BLAKE3 the key is the initial chaining value, so the adversary chooses that as well as the message. A collision found with this freedom is called *free-start*. Our trees bind only if the compression function resists free-start collisions, with its counter, length and flags fixed, and that does not follow from the collision resistance of BLAKE3. The trapdoor branch of Section G likewise needs free-start preimage resistance.

Theorem 2 assumes more still, that these calls act as a random oracle, for classical or quantum queries. [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) analyze BLAKE2's compression function over a weakly ideal cipher, and [Gunsing](https://eprint.iacr.org/2022/283) analyzes BLAKE3's mode over an ideal one. We apply their results only to unkeyed calls, as [the page on hash modes](../systems/hash-modes.md) explains. [Hao, Wang, Jiao and Gong](https://eprint.iacr.org/2023/299) study BLAKE3's cipher itself, and give a distinguisher that costs $2^{180}$, far beyond the $2^{128}$ or so queries at which our bounds stop.

We can lean less on the key slot, at a price. A variant with binary trees and a zero key in every tree node and at the start of every leaf obeys the same theorems. Its verifier makes 1,818 calls against 1,466, and the first layer of merges [takes](../../code/zero-knowledge/hiding-binary-iop/merge.out) 75 ms per wallet proof against 62. But later calls in its chains are still keyed by earlier outputs, so its assumption is weaker and still not standard collision resistance. All the merge proofs of Section H keep data in the key slot, even those with binary trees.

Does Theorem 2 still hold if each leaf, node, list of roots and transcript step is hashed as one whole keyed-BLAKE3 message, with the output read at offset $\mathsf{t}$? We leave that open. [Another page](../systems/cell-standard-blake3-mode.md) works out a standard mode for one of our designs, with a key for each kind of call and each height in place of offsets.

**Remark (calls against bytes).** With trees like ours, the verifier cannot make many fewer calls unless the proof gets shorter. Suppose that every byte of the proof is hashed, that each output goes unchanged into at most one slot, and that all $c$ calls lead to the last. Then $c-1$ of the $3c$ slots hold outputs, which leaves room for $32(2c+1)$ bytes. So $c\ge\text{bytes}/64-1/2$. For the main shape's longest proof, of 91,376 bytes, that is 1,428 calls, and we use 1,466.

Modes that also add inputs to outputs escape this count, such as those of [Dodis, Khovratovich, Mouha and Nandi](https://eprint.iacr.org/2021/373) and of [Andreeva, Bhattacharyya and Roy](https://eprint.iacr.org/2021/573). [Stam](https://doi.org/10.1007/978-3-540-85174-5_22)'s bound for general modes, proved by [Steinberger, Sun and Yang](https://eprint.iacr.org/2012/451), would allow about 1,140 calls. [Chakraborty and Nandi](https://eprint.iacr.org/2024/1095) also study how few calls a hash can make.

## F. Recursion

A merge circuit runs the succinct verifier $V'$ on each of its children. That leaves two values unchecked per child, $v_1$ and $v_2$, and each is a linear function of the public matrices. Take a merge of two merge proofs. It has four such claims, and it inherits an accumulator from each child. One sumcheck reduces a random combination of the six to a single evaluation of the matrices, which is the new accumulator. If any of the six was false, then almost surely so is this one. The debt never grows, and it is paid once, at the top.

A circuit that verifies its own kind also needs its own key, and it cannot contain a digest of itself. So it takes the key from its witness, uses it on its children, and hashes it into its public words. Whoever verifies the last proof checks that it was the right key.

### The merge circuit

Circuits have distinct numbers $\mathrm{id}\ge 1$, and the number 0 is reserved for the block matrices $(\mathsf{A},\mathsf{B},\mathsf{C})$. The *registry* is one public table $\mathsf{R}$ that holds all their matrices, filled out with zeros. Its $n_c$ variables name an id, a matrix, a row and a column. The *registry key* $\kappa_0$ is a digest of every circuit's matrices and shape, and it is the key that merge circuits share.

A *claim* $(\upsilon,y)$ is true if $\langle\mathsf{R},\upsilon\rangle=y$. The values $v_1$ and $v_2$ are claims whose tables $\upsilon$ are fixed by the child's id and challenges. These tables are tensor products, so their extensions are cheap to evaluate. An *accumulator* $(\rho,y)$ is the claim with $\upsilon=\mathrm{eq}(\rho,\cdot)$, which says that $\tilde{\mathsf{R}}(\rho)=y$. A point with too few coordinates is extended by zeros.

To *accumulate* the claims $`(\upsilon_j,y_j)_{j<N_c}`$, the verifier draws $\varsigma$ and puts $\Upsilon=\sum_j\varsigma^j\upsilon_j$ and $\Gamma=\sum_j\varsigma^jy_j$. It runs $n_c$ plain rounds on $\tilde{\mathsf{R}}\tilde{\Upsilon}$, in a fixed order, with challenges $\rho$. The prover sends $y$. The verifier checks that $y\tilde{\Upsilon}(\rho)=\Gamma$, and outputs $(\rho,y)$.

A merge circuit has a plain shape, a fixed number of children, and a set of ids that it allows for them. The allowed circuits share one shape. Either they are all wallet circuits, or they are all merge circuits with accumulators of one length. Its public words are

```math
(\mathrm{Hd}(\kappa,\mathrm{stmt},\mathrm{acc}),\ \mathrm{id},\ \mathrm{height},\ 0),
```

where the *header* $\mathrm{Hd}$ is a chain of calls from the zero key, with the accumulator's length and the step in the tweak. Its witness holds the key $\kappa$ and, for each child, an id, a statement $`\mathrm{stmt}_c`$, a proof and the hints $v_1,v_2$. For a child that is a merge proof, it also holds $`\mathrm{acc}_c`$ and a height. The circuit makes four checks.

1. $V'$ accepts each child. A wallet proof is checked under its own key, with the public words $`(\mathrm{stmt}_c,0,0,0)`$, where $`\mathrm{stmt}_c`$ has four words. A longer statement enters as its digest, which binds it up to a collision. A merge proof is checked under $\kappa$, with public words as above.
2. The height is 1 over wallet proofs, and otherwise exceeds each child's.
3. Accumulating all the hints and the children's accumulators gives $\mathrm{acc}$. The challenges come from a transcript with the key $\kappa$ and with the id in its tweak. It first absorbs each child's final transcript state and hints, ten words per child.
4. The statement $\mathrm{stmt}$ is a chain from the zero key, with the id and step in the tweak, over the $`\mathrm{stmt}_c`$ and a fixed number of words that encode the children's ids.

A merge with too few children repeats one, and the repeats appear in the chain. A circuit that also summed values would need a bit beside each child's id, to mark the repeats as absent.

The *outer verifier* checks $(\mathrm{id},\mathrm{stmt},\mathrm{acc},\mathrm{height},\text{proof})$ outside any circuit. It tests that $\mathrm{id}$ names a merge circuit, that $\mathrm{acc}$ has the length that this circuit outputs, and that the height is within a bound. It then runs $V$ with $\kappa=\kappa_0$, and evaluates $\tilde{\mathsf{R}}$ to see that $\mathrm{acc}$ is true.

### What a merge proves

**Lemma 9 (accumulation).**

- (a) If some input claim is false and the check passes, then the output claim is false, except with round errors $(N_c-1)/q$ for $\varsigma$ and $2/q$ for each plain round.
- (b) Model the calls of transcripts, headers and accumulation as a random oracle. Let an adversary output a witness, and run the four checks on it outside the circuit, with $\kappa=\kappa_0$. The probability that they pass with a false input claim and a true output claim obeys the bounds of Theorem 2, with $\varepsilon=\max(N_c-1,2)/q$ and with $k_V$ counting the checks' calls.

*Proof.* (a) $\Gamma+\langle\mathsf{R},\Upsilon\rangle$ is a nonzero polynomial in $\varsigma$ of degree below $N_c$. Lemma 5(b) keeps the claim false, so at the end $\Gamma\ne\tilde{\mathsf{R}}(\rho)\tilde{\Upsilon}(\rho)$, and the check forces $y\ne\tilde{\mathsf{R}}(\rho)$.

(b) The accumulation absorbs only ten words per child, so we must read the rest of the claims from the database. Order the tweaks of headers below those of transcripts, and these below those of accumulation, each by step. Calls issue three kinds of pointer.

- Every call after the first of its chain points through its key slot to its predecessor.
- An accumulation call in whose message a child's state ends also points, with that state, to the last transcript tweak of the child's shape. At most one state ends in eight words, and any earlier words of it are read from the predecessor.
- A first transcript call with the key $\kappa_0$ points, with $`\mathsf{x}_{1..4}`$, to the last header tweak for the id $`\mathsf{x}_5`$.

This is a reading rule. A complete reading gives every child's id, challenges, hints and accumulator, and hence all the input claims. Take $\mathrm{Bad}$ from (a), and argue as in Theorem 2. $\square$

**Proposition 3 (recursion, given extraction).** Let $h$ be the concrete function. Assume that the merge circuits are correct, so that a valid witness passes the four checks. Fix any map $\mathrm{Ext}$ from proofs to tables. Given a merge proof that the outer verifier accepts, *visit* it: apply $\mathrm{Ext}$, and visit in turn the children named in the result. Consider three events.

- (E1) $V$ accepts a visited proof, but its table under $\mathrm{Ext}$ is not valid.
- (E2) In the valid witness of a visited merge proof, the header's input differs from the one from which that proof's public words were computed.
- (E3) The valid witness of a visited merge proof has $\kappa=\kappa_0$, a false input claim and a true output claim.

If none occurs, the visited tree has depth at most the height bound, every wallet proof in it has a valid witness for its id and statement, and $\mathrm{stmt}$ is the chain value of the tree. Event (E2) gives a collision of some $`h_{\mathsf{t}}`$. So do two trees with equal $(\mathrm{id},\mathrm{stmt})$ that differ in an id or in the statement of a leaf.

*Proof.* We carry an invariant down the tree: $V$ accepts the visited proof, and for a merge proof it does so under $\kappa_0$, with public words computed from $(\kappa_0,\mathrm{stmt},\mathrm{acc})$ for a true $\mathrm{acc}$. The outer verifier establishes this at the root.

At a merge proof, the table is valid because (E1) does not occur, and its header's input is $(\kappa_0,\mathrm{stmt},\mathrm{acc})$ because (E2) does not. So its output claim is true, and without (E3) so are all its input claims. The hints are then the true $v_1$ and $v_2$, so $V$ accepts each child, and each child's accumulator is true. Heights fall strictly from one merge to the next and equal 1 over wallet proofs, which bounds the depth.

If two chains have equal tweaks, lengths and outputs but different inputs, the last call at which they differ is a collision. The two headers in (E2) are such chains, because their accumulators have the same length. The outer verifier checks that length at the root, and the parent's circuit fixes it elsewhere. For two trees, descend for as long as the chains' inputs, which include the children's ids, are equal. $\square$

A validator knows the statements in a Zcash block, and needs to tie them to $\mathrm{stmt}$. If everyone builds the same tree, it can simply recompute the chain. The *canonical tree* of a list merges consecutive groups of 16, then groups of 8 until one proof is left, and then wraps that twice. The last group of each layer is filled by repeating its last member.

**Corollary (lists and padding).** Let the validator hold a list of pairs (id, statement), with ids that one 16-to-1 circuit allows. Let it reject repeats, compute $\mathrm{stmt}$ from the canonical tree, and run the outer verifier under the last wrap's id. Suppose that it accepts, and that none of (E1) to (E3) occurs. Then, unless we obtain a collision of some $`h_{\mathsf{t}}`$, every listed pair has a valid witness, and no other list without repeats has the same $\mathrm{stmt}$.

*Proof.* By Proposition 3, the visited tree equals the canonical tree, and so does the tree of any other list with this $\mathrm{stmt}$. The first occurrences among its leaves give back the list. $\square$

The chain takes 9 calls in a 16-to-1 merge and 5 in an 8-to-1. For a long list, all the 8-to-1 layers together have about one merge per $16\cdot 7=112$ wallet proofs. So this costs the validator $9/16+5/112=0.61$ calls per wallet proof, and no bytes. Any other tree needs a description, as in [our merges from which payments can be dropped](../recursion/subset-closed-stamps.md).

### What we assume, and how much margin to leave

A merge circuit evaluates $h$ on the tweaks that Theorem 2 and Lemma 9(b) treat as an oracle. So neither result bounds (E1) or (E3). We assume that every efficient prover has an efficient $\mathrm{Ext}$, which may depend on that prover and its randomness, under which both events have negligible probability. Collision resistance then takes care of (E2).

Assumptions of this kind can fail. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack another protocol with a circuit that computes its own challenges, and [Fenzi](https://eprint.iacr.org/2026/1838) extends the attack to circuits that a program generates. Fenzi's remedy for the second is to hash the generated circuit itself. Our keys do hash the matrices, although where a circuit repeats the child's verifier, the prototype hashes one copy and the count.

To choose parameters, we can still pretend that the oracle bound applies to each visited proof, and add up. For $N$ proofs with round errors $\varepsilon_1,\ldots,\varepsilon_N$, this heuristic can be read in two ways.

- Reading (i) counts collisions once, and gives $Q\sum_i\varepsilon_i+Q^2/2^{257}$.
- Reading (ii) is a union bound over Theorem 2, and gives $Q\sum_i\varepsilon_i+NQ^2/2^{257}$.

The validator can limit $N$. If it accepts only the last wrap, at height at most 8, a tree has at most $2^{19}$ wallet proofs and 37,451 merges. [We compute](../../code/short-proofs/blake3-leaf-proof/shapes.py) the $\log_2Q$, for classical queries, at which each sum reaches 1. The last column [does the same](../../code/short-proofs/blake3-leaf-proof/margins.out) for the quantum form, $10Q^2(\sum_i\varepsilon_i+Q/2^{256})$, which has $NQ/2^{256}$ under reading (ii) and gives the same figures under both.

| Shapes | Height bound | Wallet proofs | $\sum_i\varepsilon_i$ | (i) | (ii) | Quantum |
|---|--:|--:|--:|--:|--:|--:|
| 128-bit | 5 | 1,024 | $2^{-118.0}$ | 118.0 | 118.0 | 57.3 |
| 128-bit | 8 | $2^{19}$ | $2^{-109.0}$ | 109.0 | 109.0 | 52.8 |
| 148-bit, with 130-bit wraps | 5 | 1,024 | $2^{-129.2}$ | 128.1 | 123.4 | 62.9 |
| 148-bit, with 130-bit wraps | 8 | $2^{19}$ | $2^{-128.25}$ | 127.7 | 118.9 | 62.5 |

The largest tree costs the 128-bit shapes 19 bits, which is why we also give shapes with 20 more. Under reading (i) they win back nearly all of it. Under reading (ii) the collision term takes over, and no choice of shape removes it. Against quantum queries, the largest tree costs the 128-bit shapes 9.5 of the 62.3 bits of one proof, and the larger shapes win all of them back.

Both sums may be pessimistic. Theorem 1 of [the page on twins of a proof cycle](../recursion/proof-cycle-twins.md) and Theorem 4 of [the page on low-degree oracles](../recursion/low-degree-oracle-pcd.md) have no factor for the number of proofs visited, each in an ideal model of its own.

### Why merges do not hide

Giving merge proofs a hiding shape is not enough. The accumulator of a merge is still a function of its children, so whoever holds them all recognizes it, and whoever made the child of a wrap always does. Theorem D.2 of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) removes that link by masking what the accumulation hashes, under its condition (C) that the circuit accepts every valid child.

There is also the cost. Verifying one 85 kB merge proof takes 1,502 calls (Section H), which would fill 76% of the main shape. A wallet that proved 1,983 calls and took in one proof would need $\nu=12$, and we estimate 0.4 s from the 4,031-call shape of Section H.

## G. Privacy, and extraction beside honest proofs

### What a wallet proof hides

When the prover does not abort, the masks of Section B make all that the IOP's verifier reads independent of the witness. That leaves the digests of the leaves, through which a poor hash could leak the unopened symbols. The salts prevent this. In our shapes a salt has 512 bits, which the random matrix $T$ spreads over the whole symbol, and a digest has only 256. So on average over $T$ and the masks, a digest is nearly independent of its symbol, whatever the hash.

The guarantee covers more than the proof shows. The *record* of an attempt at proving consists of $\tau$ and all the leaf digests of level 0. Unless the attempt aborts on its challenges, it also has the messages of steps 1 to 9, the vector $f_1$, and the opened level-0 symbols with their salts. The proof is a function of the record.

Let an unbounded adversary choose $N$ statements adaptively, each with two valid witnesses. Each is answered by the record of one attempt, so a retry counts toward $N$. The adversary must guess whether we used the first witnesses or the second. Suppose that the prover has true randomness and opens each level-0 commitment only once. By Theorems C.1 and F.2 of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md), for every function $h$ the advantage is at most

```math
\varepsilon_{\mathrm{wi}}=\sqrt{2Nn_02^{256-64n_s}}.
```

The main shape has $n_0=48\cdot 2^{12}$ and $n_s=8$, which [gives](../../code/short-proofs/blake3-leaf-proof/bounds.out) $2^{-118.7}$ for one attempt and $2^{-98.7}$ for $2^{40}$. Each attempt draws 12.9 MB, nearly all of it for salts. The 148-bit shape loses 0.1 bit and draws 14.7 MB.

**The trapdoor branch.** This witness indistinguishability says nothing about a statement that binds its witness, since there is no second witness to confuse it with. So we give every statement another. Call a witness of the payment itself an *inner witness*. A wallet circuit accepts either

- an inner witness for $\mathsf{x}$; or
- an inner witness for any statement, together with a 96-byte $s$ such that $`h_{\mathsf{t}^{*}}(s)=0`$, where $`\mathsf{t}^{*}`$ is a reserved application tweak.

The branch costs one call. Such an $s$ is the simulation trapdoor. We assume that one exists, as it almost surely would for a random function from 768 bits to 256. A simulator that is handed $s$ as advice can then prove any statement from a dummy payment, and its proofs look like honest ones. That is zero knowledge, with a non-uniform simulator. The simulator appears only in the argument, so nobody needs to know $s$, and soundness requires that nobody finds it.

### Seeded randomness

Megabytes of true randomness are slow to draw, so our prover normally expands a seed.

**Proposition 4 (seeded randomness).** Let the prover's randomness be $\mathrm{Coins}(\mathrm{seed};\text{key},\mathsf{x},W)$, with a fresh 256-bit seed for each attempt. Let $\mathrm{Adv}$ bound the advantage in telling $N$ such outputs, on chosen inputs, from uniform, for a distinguisher that runs the adversary and the prover. Then the adversary's advantage is at most $`\varepsilon_{\mathrm{wi}}+2\,\mathrm{Adv}`$.

*Proof.* Replace the outputs by uniform bits in each of the two games. The reduction runs the prover. $\square$

In the prototype, $\mathrm{Coins}$ hashes its inputs by a chain keyed by the seed, with five calls per block, or about $5\cdot 2048\approx 10^4$ for the main shape. It then expands the result in counter mode, using all 64 bytes of each output. So the privacy of our timed proofs rests on BLAKE3.

To see the size of $\mathrm{Adv}$, take $\mathrm{Coins}$ to be one random oracle, to which the adversary makes $q_C$ queries. Its outputs are uniform unless two seeds are equal or a query holds one of the $N$ seeds. So $\mathrm{Adv}\le q_CN/2^{256}+N^2/2^{257}$ for classical queries, and $2q_C\sqrt{N/2^{256}}+N^2/2^{257}$ for quantum ones. Both follow from Lemma K1 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md), if we draw the seeds at the start and give each attempt a random function of its own. At $N=2^{40}$ and $q_C=2^{64}$, the term $2\,\mathrm{Adv}$ [is](../../code/short-proofs/blake3-leaf-proof/margins.out) $2^{-151}$ or $2^{-42}$, beside $`\varepsilon_{\mathrm{wi}}=2^{-98.7}`$.

That the prototype's chain acts as such an oracle is an assumption. For the concrete function, the distinguisher also runs the $N$ provers, which make about $2^{62}$ calls at that $N$. For zero knowledge the simulator can use true randomness, so $\mathrm{Adv}$ enters once, and its distinguisher does not need $s$.

A seed must never repeat, and a tape of true randomness must be used only once. The prototype adds any tape to the seeded stream, and mixes fresh system randomness and a digest of the program into the seed. When we switch off the system randomness, two proofs of one witness, from one seed and tapes that differ in one bit, [let an observer confirm a guess at the witness](../../code/short-proofs/blake3-leaf-proof/checks/coins.out).

### An adversary who sees honest proofs

On a ledger, an attacker sees other people's proofs, and might rework one into a proof of something else. Theorem 2 can count the honest provers as part of the adversary. But its extractor then reads their queries, so the witness that it returns might be built from their secrets. We want an extractor that never sees them.

An honest prover's record determines all of its queries, except those that hash its unopened level-0 leaves. We keep these from the extractor. It will not miss them, because to open such a leaf the adversary must guess its salt or a value inside its chain, or find a collision.

**The game.** Take the classical game of Section A, and let the adversary also make $N$ adaptive requests (circuit, $\mathsf{x}$, valid $W$), for hiding shapes. Each is answered by the record of one attempt with true randomness. We take $`\varepsilon_{\mathrm{wi}}`$ at the largest $n_02^{-64n_s}$ among the shapes. A triple is *new* if its pair (circuit, $\mathsf{x}$) was never requested.

The chain calls of unopened level-0 leaves are *hidden*. The *public log* $`\Delta^{*}`$ holds the queries of the adversary and of $V$. At the end of each attempt that gives a proof, it also receives that attempt's calls, except the hidden ones. The extractor $`E^{*}`$ is that of Theorem 2, run on $`\Delta^{*}`$. It recomputes the provers' public calls from their records, and never sees a witness.

**Theorem 5 (extraction beside honest proofs).** Let $Q=q_A+k_V$, and let $Q'\le 2^{256}$ count all queries, including the provers'.

- (a) $`E^{*}`$ fails on some accepted new triple with probability at most $`\varepsilon_{\mathrm{se}}=Q\varepsilon+Q^{\prime 2}/2^{257}+QN/2^{256}+N/2^{183}`$.
- (b) Let each request name two valid witnesses. Whether we use the first or the second changes the joint distribution of the adversary's view and the output of $`E^{*}`$ by at most $`\varepsilon_{\mathrm{wi}}`$.
- (c) Let the requests carry inner witnesses, and let $`\mathrm{Adv}_{\mathrm{pre}}`$ be the probability that the adversary, the honest provers and $`E^{*}`$ together output a preimage $s$. Then $`E^{*}`$ returns inner witnesses for all accepted new triples, except with probability $`\varepsilon_{\mathrm{se}}+\mathrm{Adv}_{\mathrm{pre}}`$. If the answers are instead simulated with a fixed preimage, the bound is $`\varepsilon_{\mathrm{se}}+\mathrm{Adv}_{\mathrm{pre}}+\varepsilon_{\mathrm{wi}}`$.

*Proof.* (a) Sample $H$ one answer at a time, and run each attempt without interruption. In the reading rule of Theorem 2, a pointer is just the content of a slot. Consider five events.

- (B1) A fresh digest equals the digest of an earlier entry with its tweak, or a pointer to its tweak held by an earlier entry, hidden or not.
- (B2) The first call of a prover's level-0 leaf chain repeats an earlier input.
- (B3) The adversary or $V$ queries a hidden input.
- (B4) An attempt aborts.
- (B5) A fresh query $I$ of the adversary or $V$, made while $`\Delta^{*}\notin\mathrm{Col}`$, has its answer in $`\mathrm{Bad}(\mathrm{read}_{\Delta^{*}}(I))`$.

Change the game so that a prover draws fresh answers, once per input, for all its level-0 chain, tree and root calls, and for all its transcript calls after the first. It enters them in $H$, except the hidden ones. Each of these calls, other than the first of a leaf chain, holds in a slot the fresh digest of an earlier call of the attempt. For the second transcript call, that is the root. So outside (B1) and (B2) its input is new, and the two games agree until one of (B1) to (B4) occurs.

We bound the events in the changed game. (B1) has probability at most $Q^{\prime 2}/2^{257}$, as in Lemma 7. The first call of a leaf chain contains at least 448 bits of fresh salt, since $n_s\ge 7$, and it can only repeat an input with its own tweak. The leaves of one attempt have distinct tweaks, so each earlier input is a target for at most one of them, and (B2) costs $NQ'/2^{448}\le N/2^{184}$. A hidden input contains the salt, or an output of the chain other than its last. These values are now uniform and influence nothing else, and at most $N$ hidden inputs share a tweak, so (B3) costs $QN/2^{256}$. The provers' challenges are uniform, so (B4) costs $N/2^{184}$ by the proof of Lemma 6. Its sum is below $(187+m_0)/q$ for any $m_0$, and a hiding shape has $m_0\le 23$, since its pads give $\nu+k_0\le 23$ and $n_r\ge 16$ gives $k_0\ge 4$. And (B5) costs $Q\varepsilon$.

Suppose that none occurs, and take an accepted new triple. Its first transcript call is no prover's call, because the shape, key and $\mathsf{x}$ determine the pair. If a later one were a prover's, the two predecessors would have equal tweak and digest, and so be equal. Descending to the first call gives a contradiction. So each transcript call $I$ was a fresh query of the adversary or $V$.

The reading of $I$ can change afterward only if some entry joins $`\Delta^{*}`$ whose digest is a pointer held by $I$, or by an entry that was in $`\Delta^{*}`$ when $I$ was queried. If the newcomer was sampled after $I$, this is (B1). If it was sampled before, it was hidden, since attempts run without interruption and none aborts. It can then join only through (B3), or through a prover's repeating it, which we excluded. So no challenge is bad for the final reading. The final $`\Delta^{*}`$ is outside $\mathrm{Col}$ and contains $V$'s calls, and the proof of Theorem 2 applies.

(b) Fix $H$. The adversary, $V$ and $`E^{*}`$ form one distinguisher, which sees only records.

(c) A valid witness is inner or contains a preimage. Failure is a function of the adversary's view and the output of $`E^{*}`$, so (b) carries the bound over to the simulated game. $\square$

We [count](../../code/short-proofs/blake3-leaf-proof/bounds.out) about $3.2\cdot 10^6$ calls for a prover of the main shape, in its trees, its grinding and the expansion of its seed. So with $N=2^{40}$ honest proofs, the bound in (a) still reaches 1 at $2^{127.55}$ queries. Seeded randomness adds $\mathrm{Adv}$ per game, as in Proposition 4.

Part (c) says that an honest proof does not help anyone to change what $\mathsf{x}$ binds, such as the digest of a transaction. It simulates only true statements. A reduction can use it to drop the honest witnesses, at the price of holding $s$ as advice, and $`\mathrm{Adv}_{\mathrm{pre}}`$ is small only for adversaries without that advice.

We leave Theorem 5 open for quantum queries and for merged proofs. [The page on soundness through recursion](../recursion/soundness-through-recursion.md) takes up both, in ideal models, for a variant that puts a tag in each salted leaf. Theorem T1 of [the page on simulating honest proofs](../quantum-proofs/closing-atomic-runs.md) treats quantum queries with a simulator that controls the oracle.

## H. Parameters and measurements

We write a level as $(k,d,t,g)$, for $2^k$ rows, $t$ openings in subtrees of depth $d$, and $g$ bits of grinding. A shape's *bits* are $-\log_2\varepsilon$ for its largest round error in Theorem 1. [A script](../../code/short-proofs/blake3-leaf-proof/shapes.py) searches for thresholds and certificates, and evaluates the errors in exact rationals. The closed-form bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) gives the same bits to within 0.2. All the shapes have $n_a=2$ and $n_b=1$, and the hiding ones in the tables have $n_r=49$ and $n_s=8$.

### The main shape

The main shape has $\nu=11$ and $n_f=512$, and two levels.

| | Level 0 | Level 1 |
|---|--:|--:|
| $(k,d,t,g)$ | (6,12,48,18) | (4,12,28,19) |
| Length $n$; degree $D$ | 196,608; 8,191 | 114,688; 511 |
| Threshold $A$; list size $L$ | 40,135; 15,619 | 7,657; 34,033 |
| Certificate | (4845, 23739, 73756337) | (3453, 51740, 114505573) |
| Bad challenges $B$ | $2^{58.2}$ | $2^{57.4}$ |
| Bits of a fold | 133.8 | 134.6 |
| Bits of the query round | 128.04 | 128.34 |

The folds ask the most of the field, since $B$ takes 58 of its 192 bits. The rounds that the table omits have room to spare. The weakest of them are those of $(\sigma',\sigma'')$, with 147.1 bits, and $\zeta$, with 149.9.

The openings take about four fifths of both the verifier's calls and the proof's bytes. A leaf of level 0 has 480 bytes and takes 7 calls, and a leaf of level 1 has 384 bytes and takes 6. A path has at most 512 bytes and takes 8 calls.

| Part | Calls | Bytes, at most |
|---|--:|--:|
| Level 0, with its root chain | $48(7+8)+24=744$ | $48\cdot 992$ |
| Level 1, with its root chain | $28(6+8)+14=406$ | $28\cdot 896$ |
| Final vector and nonce | 193 | 12,296 |
| Rest of the transcript | 123 | 6,376 |
| Total | 1,466 | 91,376 |

The paths have 304 pairs of ternary calls. Each pair meets the unused slot with probability 1/4, and we do not send that slot, so the mean size is 88,944 bytes. The size depends only on the challenges. Besides its calls, $V'$ [makes](../../code/short-proofs/blake3-leaf-proof/counts.out) 6,597 multiplications and evaluates 708 dot gates.

### Wallet proofs

All times in this section are measured on one core of an Intel Xeon Platinum 8488C, unless we say otherwise. For wallet proofs we time [a demonstration circuit](../../code/shared/blake3-proof/prover/src/bin/leaf.rs) that fills the shape. It is a chain of ternary path steps with private positions, comparisons and sums, and the trapdoor branch. Proving uses seeded randomness, and includes making the witness and verifying the result. Its time is the [median of five runs](../../code/zero-knowledge/hiding-binary-iop/wallet.out), each the mean of 20 proofs after a warm-up. In all the tables, sizes are [computed means](../../code/short-proofs/blake3-leaf-proof/bounds.out) and verification times are those of the fastest runs.

| Calls proved | Proving, ms | Memory, MB | Bytes | Verifier's calls | Verifying, ms | Bits | $\nu,n_f$; levels |
|---|--:|--:|--:|--:|--:|--:|---|
| 831 | 173 | 47 | 67,984 | 1,143 | 1.9 | 128.53 | 10, 224; (6,13,35,18), (4,12,25,18) |
| 959 | 102 | 41 | 77,424 | 1,322 | 2.2 | 128.04 | 10, 256; (6,11,48,18), (4,12,25,20) |
| 1,471 | 173 | 63 | 81,168 | 1,340 | 2.4 | 128.24 | 11, 384; (6,12,44,21), (4,12,27,18) |
| **1,983, the main shape** | 180 | 77 | 88,944 | 1,466 | 2.6 | 128.04 | Above |
| 1,983, 148-bit | 205 | 80 | 99,984 | 1,646 | 2.8 | 148.41 | 11, 512; (6,12,55,18), (4,12,33,16) |
| 1,983, lower rate | 299 | 83 | 80,752 | 1,362 | 2.5 | 128.08 | 11, 512; (6,13,40,22), (4,13,25,20) |
| 1,983, zero-key binary trees | 191 | 79 | 81,648 | 1,818 | 2.9 | 128.04 | As the main shape |
| 4,031 | 403 | 148 | 98,448 | 1,679 | 3.6 | 128.16 | 12, 128; (6,13,48,19), (4,13,28,19), (3,12,24,13) |

Doubling the main shape's capacity about doubles the prover's time, and adds only 15% to the verifier's calls. A lower rate makes a proof shorter and slower. That is why the 831-call shape, at rate 1/80, takes as long as the main shape at 1/24.

Against the plain form of the main shape, hiding costs 4.8 kB, [58 verifier calls](../../code/short-proofs/blake3-leaf-proof/counts.out), 30% more proving time and 64 blocks. Most of those bytes are in the 48 opened leaves of level 0, which each gain eight words of salt and three of $G$.

With zero-key binary trees, the verifier makes 1,818 calls. Starting each leaf with data in the key brings that to 1,770. Ternary nodes then bring it to 1,466, a saving of 17%, for 9% more bytes. Strata save no calls against a tree that sends a layer of nodes. They save that layer and its lookup, and they free the code's length from powers of two.

A fresh process must also set up the circuit. With true randomness from the processor's RDSEED instruction, it [takes 1.7 s](../../code/zero-knowledge/hiding-binary-iop/wallet.out) to make a proof of the main shape. Drawing the randomness is 1.4 s of that, and can be done ahead. Seeded, one core of an Arm server [needs 0.33 s](../../code/systems/arm-wallet-runs/tables.out) after the circuit is set up.

### Merge proofs

We time [merges](../../code/shared/blake3-proof/prover/src/bin/aggregate.rs) over three wallet proofs of the main shape, repeated as needed, whose one circuit has only path steps. Proving times are [means of six runs](../../code/zero-knowledge/hiding-binary-iop/merge.out), each of four proofs of one input. Sizes include the accumulator, of 960 to 1,176 bytes, and verifying includes checking it. The children's verifiers within a merge share one copy of their matrices, which changes only how $v_2$ is evaluated, so verification time grows slowly with the number of children.

[The code](../../code/shared/blake3-proof/prover/src/verify.rs) checks that the unused slot of Section B is zero, which our theorems do not need. The check adds no calls. It takes two multiplications for each pair of ternary calls, or $2\cdot 304=608$ of the verifier's 6,597 for a child of the main shape. [A script](../../code/short-proofs/blake3-leaf-proof/counts.sh) [counts the calls](../../code/short-proofs/blake3-leaf-proof/counts.out) of each merge, and makes and verifies each with the check in place.

| Merge | Calls proved | Proving, ms | Bytes | Verifying, ms | Bits | $\nu,n_r,n_f$; levels |
|---|--:|--:|--:|--:|--:|---|
| 2-to-1 of wallet proofs | 2,995 | 396 | 84,656 | 8 | 128.33 | 12, 52, 400; (6,14,39,19), (5,13,24,21) |
| 2-to-1 of its own shape | 2,945 | 420 | 84,656 | 7 | 128.33 | The same |
| 16-to-1 of wallet proofs | 23,551 | 997 | 181,912 | 14 | 128.44 | 15, 51, 400; (6,12,106,18), (4,11,54,18), (4,10,35,15) |
| 8-to-1 of its own shape | 24,801 | 1,190 | 181,912 | 15 | 128.44 | The same |
| First wrap | 3,159 | 873 | 77,624 | 13 | 128.67 | 12, 52, 404; (6,15,33,24), (5,15,20,22) |
| Last wrap | 1,350 | 2,380 | 51,832 | 15 | 128.64 | 11, 52, 344; (6,18,21,24), (4,17,17,21) |
| Wrap of a 2-to-1 | 1,502 | 802 | 57,808 | 7 | 128.73 | 11, 52, 400; (6,16,26,24), (4,15,20,22) |
| Wrap of a wallet proof | 1,524 | 305 | 64,032 | 4 | 128.54 | 11, 52, 400; (6,14,34,19), (4,14,22,21) |

The second row is where recursion closes: its shape has $N_02^{k_0-8}=3{,}200$ blocks, one of them for the public words, so it has room for 3,199 calls, and merging two proofs of that shape takes 2,945. The 16-to-1 and 8-to-1 merges encode level 0 at a rate near 1/4, for speed, and the last wrap at 1/1,000, for size. The proofs in the last three rows are not merged again, so they use binary trees, whose paths have fewer bytes.

Two-to-one merging also closes at a higher rate, with the shape 12, 52, 512; (6,11,70,19), (5,11,32,17). That has 128.52 bits, 4,055 calls and 116 kB, and takes 229 ms. Appendix C of [the page on releasing and absorbing proofs](../recursion/release-then-absorb.md) uses it as a baseline, timed on an older processor.

Here is the tree with the margin of Section F, over 148-bit wallet proofs.

| Merge | Calls proved | Proving, ms | Bytes | Verifying, ms | Bits | $\nu,n_r,n_f$; levels |
|---|--:|--:|--:|--:|--:|---|
| 16-to-1 | 26,431 | 1,148 | 206,472 | 16 | 148.36 | 15, 51, 448; (6,12,122,20), (4,11,63,18), (4,11,36,16) |
| 8-to-1 | 28,249 | 1,405 | 206,472 | 17 | 148.36 | The same |
| First wrap | 3,590 | 886 | 81,256 | 14 | 130.32 | 12, 52, 456; (6,15,34,24), (5,15,21,20) |
| Last wrap | 1,409 | 2,316 | 53,208 | 16 | 130.09 | 11, 52, 360; (6,18,22,21), (4,17,17,23) |

**A whole tree.** If the 16-to-1 and 8-to-1 merges take times $`T_{16}`$ and $T_8$, a large tree costs $`T_{16}/16+T_8/112`$ per wallet proof. That is 73 ms at 128 bits, and 84 ms at 148. The two wraps take 3.3 s and 3.2 s.

Whoever merges should also verify each wallet proof as it arrives, in 3 ms, since one bad child spoils a merge. The wraps add 3.5 ms to each payment in [a full block of 910](../../conventions.md#costs). Its canonical tree has 57 merges of 16 and nine of 8, one of each padded, which [cost](../../code/short-proofs/blake3-leaf-proof/margins.out) 86 ms per payment at 148 bits. The total is 92 ms. So 50,000 payments per second, [the higher of the two loads that these notes consider](../../goals.md#r32), would keep about 4,600 cores busy, with 1.2 GB of memory each, and bring in 5.0 GB of proofs per second. Jobs that share a machine are slower: with [eight at once](../../code/zero-knowledge/hiding-binary-iop/parallel.out), the wide merges took 9% longer at 128 bits and 45% longer at 148. The times of those runs [give](../../code/short-proofs/blake3-leaf-proof/margins.out) about 6,100 cores at 148 bits. That is less than 45% more, because the same file times a job alone at 78 ms per wallet proof, against the 84 above.

With one core per merge, 1,024 wallet proofs at 128 bits become a block proof 6.6 s after the last arrives. With eight cores per merge that falls to 1.3 s, for twice the core time.

**Several wallet circuits.** Accumulating, and checking the accumulator, take time linear in all the registered matrices. So merges over several wallet circuits are slower than those above. Our prototype lets a merge circuit allow only one id or two adjacent ones, so each pair of wallet circuits needs merges of its own, and the tree gains a layer. Its 15 ids are enough for at most six wallet circuits.

**A real payment.** A payment with two inputs and two outputs, which takes in no other proof, [has 681 calls](../../code/shared/blake3-proof/payment/leaf_counts.out) when the ledger's trees are sized for 100 payments per second, and 777 for 50,000. These include two [walk signatures](../signing/walk-signatures.md) of 97 calls each. In the shape 10, 50, 188; (6,12,40,18), (4,12,26,18), which has 133.35 bits, the 681-call proof has [71,992 bytes](../../code/short-proofs/blake3-leaf-proof/bounds.out) on average, [takes 0.12 s](../../code/zero-knowledge/hiding-binary-iop/wallet.out), and is verified in 1,228 calls. Section J of [the page on ladder hypertrees](../signing/ladder-hypertree-signatures.md) compares other signatures.

[Our registry design](../systems/registry-specification.md), which has a fixed table of circuits, uses a tree of its own. That tree [merges](../../code/short-proofs/blake3-leaf-proof/registry_tree.out) 1,024 such proofs in 68 ms each. Its three wraps take 3.1 s more, and give a block proof of 52 kB. That is the baseline which [pinning the last level](../recursion/pinned-folding-level.md) improves.

**A larger profile.** [Profile P2](../../conventions.md#security-bounds) aims at about $2^{128}$ quantum queries. [A variant](../../code/short-proofs/blake3-leaf-proof/hashes) sized for it uses a field of $2^{320}$ elements and BLAKE2b-384. Its wallet proof has 288 kB, [takes](../../code/zero-knowledge/hiding-binary-iop/hashes.out) 0.84 s and 333 MB, and is verified in 3,048 calls. Its last wrap has 216 kB. It has no dot gates, and its simulation trapdoor is a collision. Our theorems do not cover it. Section 3.5 of [the page on the hiding IOP](../zero-knowledge/hiding-binary-iop.md) carries that page's own theorems over to these parameters, for tweaks that encode the shape, which those of this variant do not.

### Other provers

Provers built for throughput are faster than ours. [Osadnik and Seiler](https://eprint.iacr.org/2026/2103) time two on one core of another machine, in their Table 5. One is Flock, which they set to 100 bits from its default of about 128. The other is their own LaBinius, which commits with lattices and compresses with [LaBRADOR](https://eprint.iacr.org/2022/1341). Both prove independent calls, and neither hides.

| Prover | Calls | Target, bits | Proving, ms | Size, kB | Verifying, ms |
|---|--:|--:|--:|--:|--:|
| Flock | 2,048 | 100 | 55 | 379 | 26 |
| LaBinius with LaBRADOR | 2,048 | 100 | 176 | 91 | 112 |
| Our main shape | 1,983 | 128 | 180 | 89 | 3 |

So Flock proves about 3 times faster than we do, with a proof 4.3 times as large. For large batches at 100 bits, [Setty's](https://eprint.iacr.org/2026/1656) runs on 12 cores of an Apple M4 Max come to about 72,700 calls per second per core for BinarySpartan, and about 67,000 for Flock. On our machine, the 16-to-1 merge proves 23,600 on one core, and 12,100 per core when [eight cores share one merge](../../code/zero-knowledge/hiding-binary-iop/parallel.out).

## I. Lean and code

Lean proves many of the steps, as separate theorems. They are in [this page's folder](../../lean/short-proofs/blake3-leaf-proof), in [the one for correlated agreement](../../lean/short-proofs/johnson-correlated-agreement), and in [a shared one](../../lean/shared/recursive-ledger) for the block matrices.

| Result | In Lean |
|---|---|
| Lemmas 1 and 3 | `johnson`, `stratified_count` |
| Lemma 2a, and the count in Lemma 2b | `CorrAgreeCount.bad_count`, `mca_interleave` |
| Lemma 4, except for $\mathrm{ten}$ | `ring_switch`, `moore_inj`, `eq_frob` |
| Lemma 5 | `eq_round_sound`, `plain_round_sound`, `lam_inner` |
| Theorem 1, without the extractor, for a shape with certificates | `shape_sound_zk`, `shape_sound_plain` |
| In Lemma 6, that the final equation holds, and the count of pairs | `iopZK_complete`, `iop0_complete`, `inter_dilate_sum` |
| Lemma 7 and the classical half of Lemma 8, when each tweak feeds one parent slot | `flip_in`, `flip_out`, `lazy_bound`, `compile_bound_classical` |
| The deterministic core of Theorem 2 | `compile_bound_det` |
| Lemma 9(a) | `accumulate_doomed` |
| The prototype's block matrices compute BLAKE3 when the constant bit is set, the selector and the adder | `Block.hash_sound`, `Block.sel_sound`, `Block.alu_sound` |
| Its field constants, and single gadgets called on fresh words | `Glue.cantor_ok`, `Glue.node_ok` and others |

For Theorem 1, Lean models the IOP of Section B as a game in which every round states its error. The two theorems take a shape whose thresholds, certificates and error formulas pass a numerical check at a level $\lambda$, a well-formed relation of the prototype's sizes, distinct evaluation points at each level, and any field of $2^{192}$ elements with a subfield in the role of $K$, which holds the points of level 0 and the committed rows of $W$. They show that no round has an error above $2^{-\lambda}$, and that $\Lambda_0$ holds a valid witness if a transcript is accepted and none of its challenges is bad. So if $\Lambda_0$ holds none, an interactive prover is accepted with probability at most $2^{-\lambda}$ times the number of rounds (`shape_value_zk`, `shape_value_plain`). Grinding enters the game as check bits that the verifier draws, with one nonce in each query round. This divides the round's error by $2^{g_l}$, and a prover with a valid table $W$ of the format of Section B is accepted with probability at least $2^{-g}$ for $g=\sum_lg_l$. Theorem 2 charges a query for each further nonce.

The theorem `main_shape_instance` meets the hypotheses at the main shape, over an abstract pair of fields of the right sizes. Its relation has the prototype's block matrices, the statement $(1,0,\ldots,0)$ and no lane constraints, under some layout of the words in which the first 64 blocks are the zone. Its linear constraints wire the constant bit, selectors, length and flags of every block outside the zone, so each such block of a valid table holds a BLAKE3 compression of its key, message and tweak (`blockRel_hash`), though nothing ties one call to another. One commitment is accepted with probability at least $2^{-37}$, and the zero commitment with at most $62\cdot 2^{-128}$. So for this relation, some commitment reaches an accepted transcript with no bad challenge, and the zero commitment does not (`true_statement`). Under one particular row for $G$, which is far from the code and so leaves $\Lambda_0$ empty, the second bound holds for all rows over $K$.

The kernel evaluates the certificates and errors of every shape in Section H, at $\lambda=128$, 130, 132 or 148. These are among `shape0` to `shape25`, `wrap1`, `wrap2`, `pair` and `payment` in `CorrAgreeCount`, and `shape9` has the certificates of the main shape.

The model has two lanes, each plain or dot (`err_plain`, `err_dot`), and allows shortened messages. It has one linear table per lane, and our shapes leave the second at zero. It differs from Section B in small ways. It reads $u_0$ without salts, omits the two rejections that let a circuit divide, and uses the powers $\gamma^{j+2}$ in step 11. It also takes the final weight from its definition. The short formula for that weight in Section C is argued on paper, and tested by the prototype.

The theorems on gadgets are about matrices that a program exports from the prototype, and they trust that program. Several assume what Section B asks of a circuit: that selectors, index words and the adder's carry are bits, that the two selectors of a ternary step are not both 1, and that bit 56 of a variable length-and-flags word is 0. Each gadget has a valid witness, on inputs that meet its conditions (`gadgets_satisfiable`).

The extractor of Theorem 1 and its running time are argued on paper, and so are the abort probability in Lemma 6, the link between Theorems 1 and 2, the quantum bound, Lemma 9(b), Propositions 3 and 4 and Theorem 5. Lean does not cover the verifier or merge circuits as wholes.

[The prototype](../../code/shared/blake3-proof) has one verifier function, which runs both outside the circuit and as the circuit. Unlike the description here, it also puts a proof's height, which is below 16, into the proof's tweaks. Its table lookups depend on witness bits, so it is not constant-time, and it does not retry after an abort. It checks that distinct shapes have distinct 8-bit shape fields only within a registry, and it accepts a shape whatever its round error. It also accepts hiding shapes with $n_s=0$, which none of our privacy statements cover.

## J. Related work

Our skeleton is that of [Flock](https://eprint.iacr.org/2026/1329). It shares one set of matrices across a batch, as does the Phalanx prover of [Tzialla, Kothapalli, Parno and Setty](https://eprint.iacr.org/2021/1263). To that it adds the univariate skip, the ring switch and Ligerito, which it takes to the Johnson radius with grinding. [Setty's BinarySpartan](https://eprint.iacr.org/2026/1656) is its counterpart under unique decoding, [Binius64](https://www.binius.xyz/blueprint/) is another prover over binary fields, and [LaBinius](https://eprint.iacr.org/2026/2103) puts a lattice commitment under the same constraints. WHIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586), is a close relative of Ligerito. Its authors introduced mutual correlated agreement and showed that it preserves list decoding (their Section 4.2.1), as the second half of Lemma 2b does for our lists. [Jo](https://eprint.iacr.org/2026/891) proves that agreement on lines loses nothing with many rows, which is slightly sharper than the count in our Lemma 2b.

For hiding, the closest work is [VEIL](https://eprint.iacr.org/2026/683). [Frigo and shelat](https://eprint.iacr.org/2024/2010) also pad sumcheck messages with values committed beside the witness. [Diamond](https://eprint.iacr.org/2025/1015) gives a zero-knowledge polynomial commitment over binary fields, and [Chiesa, Fenzi and Weissenberg](https://eprint.iacr.org/2026/391) give zero-knowledge forms of the sumcheck and of code switching.

Compiling an IOP with Merkle trees and a hash chain is the transformation of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). [Chiesa and Yogev](https://eprint.iacr.org/2021/281) give each node of a Merkle tree its own oracle, as our tweaks do. Extraction beside simulated proofs is part of universally composable security, which [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) prove for hash-based proofs with a programmable oracle. [Badertscher et al.](https://eprint.iacr.org/2024/1549) reach a relaxed form of it without programming, for a proof built on groups, and also use a trapdoor branch.

Halo, by [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021), already puts off the evaluation of the polynomial that describes the circuit, and folds it with the check inherited from the previous proof. [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) formalize such deferred checks as accumulation schemes. [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/538) develop the accumulation of matrix claims into a general framework for recursion. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion loses essentially nothing in oracle models where extraction needs no rewinding and circuits can query the oracle.
