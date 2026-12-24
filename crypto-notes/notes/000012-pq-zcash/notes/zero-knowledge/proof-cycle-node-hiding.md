# What one recursive step of a hash-based proof hides

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, a proof passes through several hands before it reaches the chain. Anyone can *rerandomize* it on the way, so that [a proof handed on cannot be linked to the proofs that it was made from](../../goals.md#r18). On a curve this is done by folding in a random mask. [The recursive design](../systems/recursive-design.md), which checks payments inside hash-based proofs that anyone can merge, proves the statement again instead. A *step* verifies earlier proofs, its *children*, inside a circuit, and gives a masked proof that it has done so. What does such a step hide?

The usual answer is a simulator that programs a random oracle. But these circuits verify one another's proofs, so they compute the hash themselves, and it cannot be programmed. We give an argument that works for every hash function. When the verifier's challenges are held fixed, anywhere outside a small bad set, the masks make the prover's messages uniform, subject only to the equations that the verifier checks. A hash is then just one way of choosing the challenges.

The result is statistical *witness indistinguishability* (Theorem 9). Let an attacker choose a masked circuit, a statement and two valid ways of proving it. It may make the children however it likes, so long as they verify. Its advantage in telling which way a step took is below $2^{-116.7}$, and over $2^{40}$ steps it is below $2^{-96.7}$. The attacker sees the prover's aborts and may be unbounded. It may also be quantum, if its requests and the answers are classical. Masking takes 4,840 of the 80,864 bytes of a proof and its accumulator. The theorem needs true randomness, 25.7 MB for each attempt at a proof, and three assumptions, which say that the circuits and provers are built as we describe.

The second half of this page builds on that theorem.

- Proofs that are *released*, or handed to strangers, show no more of their children and their depth than their statement does, up to the probability that an earlier step in making them fails (Corollary 10). A block's final proof is unmasked, so its prover should take a masked step first, though nothing enforces this.
- Our prototype hashes its input and a few random strings into a seed, and expands its randomness from that. Suppose that one of the strings in the seed is uniform, secret and used nowhere else, and that the prover's run is determined by its strings and its input. Then it hides computationally, assuming that these uses of BLAKE2b are pseudorandom and resist collisions. If the strings repeat, it shows whether the input repeated too (Theorem 11). Generic search on the 256-bit seeds and digests sets a floor under the theorem's bounds. Its bound for whole operations under a repeated string is void, we estimate, after about $2^{87}$ hash calls, or $2^{55}$ quantum ones.
- A *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), gives computational zero knowledge, unless the simulator's own inner proofs fail (Theorem 12). A branch in the masked circuits lets whoever knows a preimage of a public constant prove any statement. Nobody generates that secret, and whoever found one could forge proofs. The theorem needs a uniform constant, so it applies only heuristically to the prototype, whose constant is a hash value.
- Under further assumptions, and again for a uniform constant, the privacy theorem of [a model ledger](../systems/hash-signature-ledger.md) survives when its ideal proofs are replaced with these (Theorem 13). The model's wallets are simpler than the design's, which the theorem does not cover.

Throughout, the proof system and the prototype are those of the design's 81 kB variant, whose soundness is treated in [the description of its format](../recursion/self-verifying-proof-format.md). Our evidence for Theorem 9's three assumptions comes from reading [the prototype](../../code/shared/recursive-proof/), from [tests on its circuits](../../code/zero-knowledge/proof-cycle-node-hiding/) and from [a proved check of the circuit files](../../lean/zero-knowledge/proof-cycle-node-hiding/circuit-files/), which we run as compiled code. It is for this variant alone. Section 10 discusses timing and faults, and Section 11 says what is tested and what is checked in Lean.

## 1. Four ideas

**Fix the challenges.** Suppose that a prover sends $m_1$, receives a challenge $\gamma$ and sends $m_2$, and that for each fixed $\gamma$ the distribution of $(m_1,m_2)$ does not depend on the witness. Now derive the challenge by hashing $m_1$. The prover outputs a given pair $(m_1,m_2)$ exactly when it would have sent that pair on the fixed challenge $H(m_1)$. The probability of this does not depend on the witness, and we have used nothing about $H$.

The catch is that hiding must hold for every challenge that the prover answers, and not merely for most. A prover with a secret $a$ and a uniform mask $g$ might answer $\gamma$ with $a+\gamma g$. That hides $a$ unless $\gamma=0$, but an arbitrary hash could return 0 every time. So our prover tests its challenges. At a bad one it *stops*, releases nothing and starts again, and we show that the stops give nothing away either.

**Mask the messages.** The witness is a table. The prover commits to it, shows by sumcheck that it satisfies the circuit, and ends with a claim about a linear combination $f$ of its rows. To hide $f$, the prover commits to one more row $G$, which is uniform, and proves a claim about $f+\lambda G$ instead, for a challenge $\lambda$. The entries of $G$ also serve as one-time pads for the sumcheck's messages.

This uses an entry twice. A verifier who sees both $a+G[p]$ and $f[p]+\lambda G[p]$ learns $f[p]-\lambda a$. So the pads are taken from positions $p$ at which the table itself is filled with random values, in a *zone* that the circuit never reads. There, for good challenges, $f[p]$ is uniform, and the pair says nothing about $a$.

**Mix the salts.** The commitment is a Merkle tree over the columns of the encoded table, and the challenges depend on every leaf, whether it is opened or not. An ordinary salt is no protection against an arbitrary hash, since $H(s,U)$ might ignore the salt $s$ and copy out part of the column $U$. So the prover draws a fresh public matrix $T$ and hashes $(s,U+Ts)$. The leaf hash is not given $T$, so it cannot know how to cancel the salt. The masks make each column uniform when taken by itself, and 512-bit salts then make the 256-bit digests almost independent of all the columns together.

**Pad the accumulator.** A step does not finish verifying its children. It defers the costly part, the evaluation of their circuits' matrices, and publishes what is left to check as an *accumulator*: a point, and the claimed value of a fixed polynomial there. The point is made of challenges that are hashed from the children, so anyone who held the children could recompute it and recognize them. A masked step therefore commits to secret pads and adds one to each challenge.

## 2. Tools

A *word* is 64 bits, read as an element of $`K=\mathbb{F}_2[\mathsf{x}]/(\mathsf{x}^{64}+\mathsf{x}^4+\mathsf{x}^3+\mathsf{x}+1)`$, with bit $i$ as the coefficient of $\mathsf{x}^i$. Challenges come from the extension $F=K[\mathsf{y}]/(\mathsf{y}^3+\mathsf{y}+1)$, which has $q=2^{192}$ elements of three words each. The multilinear extension of a vector $f$ is

```math
\tilde{f}(r)=\sum_p\mathrm{eq}(r,p)f_p,\qquad\mathrm{eq}(r,p)=\prod_i(1+r_i+p_i),
```

where the $p_i$ are the bits of $p$, lowest first. We write $`r_{3..5}`$ for $(r_3,r_4,r_5)$, and $`r_{6..}`$ for the entries from $r_6$ on.

We measure leakage by the relative entropy $\mathrm{KL}$, in nats, because it adds up over many digests and many proofs. Put $\delta=2^{-256}$. An attacker's *advantage* is the difference between its probabilities of answering 1 when a hidden bit $b$ is 0 and when it is 1.

The first three lemmas adapt Lemmas 1 and 2 of [the analysis of masked proofs at fixed depth](masked-proof-hiding.md) and Lemma 2 of [unlinkable re-proofs](unlinkable-reproofs.md). The first says that messages are jointly uniform if they can be put in an order in which each has a mask of its own that no earlier one reads.

**Lemma 1 (sweep).** Let $\Omega',\Omega_1,\ldots,\Omega_n$ be independent random variables. Let $\varphi_i$ depend only on $\Omega',\Omega_1,\ldots,\Omega_i$, and be uniform on a set $V_i$ whenever all of these but $\Omega_i$ are fixed. Then $(\varphi_1,\ldots,\varphi_n)$ is uniform on $\prod V_i$.

*Proof.* Each $\varphi_i$ is uniform given $\Omega'$ and $`\Omega_{<i}`$, and these determine $`\varphi_{<i}`$. ∎

The second passes from fixed challenges to hashed ones. A prover has an input and uniform *masks*. It sends $m_1$, gets a challenge $\gamma_1$, sends $m_2$, and so on, where opened columns count as messages. When it is *fed* fixed challenges, its messages are functions of the masks. A *strategy* is any way $`\gamma_i=\mathcal{S}_i(m_{\le i})`$ of choosing each challenge from the messages so far. Hashing is a strategy, even with *grinding*, the search for a nonce that makes a hash begin with zeros.

**Lemma 2 (traces).** Let $\mathcal{P}$ be a set of sequences of challenges that is closed under taking prefixes. A *trace* consists of all the messages up to the end of the protocol, or until the challenges first leave $\mathcal{P}$. Suppose that two provers, fed any $`\gamma_{<i}\in\mathcal{P}`$, give $`m_{\le i}`$ the same distribution. Then their traces have the same distribution against every strategy. This holds jointly with the strategy's own randomness, if that is independent of the masks.

*Proof.* Fix that randomness, and write $`\mathcal{S}(m_{<i})`$ for the challenges that the strategy gives to $`m_{<i}`$. By induction, a trace starts with $`m_{\le i}`$ if and only if $`\mathcal{S}(m_{<i})\in\mathcal{P}`$ and the prover, fed those challenges, sends $`m_{\le i}`$. ∎

The third says that for a uniform column $u$, the digest of the *coset leaf* $(s,u+Ts)$ is almost independent of $u$ and $T$.

**Lemma 3 (coset leaf).** Let $`h:K^8\times K^n\to\{0,1\}^{256}`$ be any function. Let $\kappa\in K^{n+7}$ and $u\in K^n$ be uniform and independent, and let $T$ be the $n\times 8$ matrix with entries $`T_{ii'}=\kappa_{i+i'}`$. Let $`P_{T,u}`$ be the distribution of $h(s,u+Ts)$ for uniform $s$, and let $P$ be its mean over $T$ and $u$. Then $`\mathbb{E}\,\mathrm{KL}(P_{T,u}\Vert P)\le\delta`$.

*Proof.* Take $s\ne 0$, with last nonzero entry $`s_{i'}`$. Then $`(Ts)_i`$ is $`\kappa_{i+i'}s_{i'}`$ plus terms in earlier entries of $\kappa$, so $Ts$ is uniform. Hence $(u+Ts,u+T\bar{s})$ is uniform for $s\ne\bar{s}$, and for each digest $d$ the $2^{512}$ events $h(s,u+Ts)=d$ are pairwise independent. So $`P_{T,u}(d)`$ has variance at most $P(d)2^{-512}$. Dividing by $P(d)$ and summing over $d$ bounds the mean $\chi^2$ divergence by $\delta$, and $\mathrm{KL}\le\chi^2$. ∎

We will also mask elements of $F$ with masks that are only bits or words. A weighted sum of uniform bits is uniform on $F$ exactly when the weights span $F$ over $`\mathbb{F}_2`$, and likewise for words and $K$. Our weights will be values of $\mathrm{eq}$.

**Lemma 4 (spans).** (a) For uniform $r\in F^{10}$, the values $\mathrm{eq}(r,i)$ span $F$ over $`\mathbb{F}_2`$, except with probability at most $4.01/q$. (b) For $r\in F^4$, they span $F$ over $K$ if and only if at least two entries of $r$ lie outside $K$.

*Proof.* The span is that of the multilinear monomials in $r$, so each further entry $r_e$ takes the span $U$ to $U+r_eU$.

(a) If $\dim U=n$, the dimension doubles unless $r_e$ is 0 or a ratio of two elements of $U$, which has probability at most $2^{2n}/q$. Seven such stages reach dimension 128. The annihilator $U^{\bot}$ under the trace form then has $2^{64}$ elements. That of $U+r_eU$ is $`\{y\in U^{\bot}:r_ey\in U^{\bot}\}`$, which is 0 except with probability $2^{-64}$, so an eighth stage reaches $F$. After a failure, keep $U$ and try the next entry. Ten entries fall short of eight stages only if three fail. Stages 7 and 8 each fail with probability at most $2^{-64}$, and three failures can fall on them in four ways. Every other pattern involves a stage that fails with probability at most $2^{-128}$.

(b) The elements $a$ with $aU\subseteq U$ form a field between $K$ and $F$, which is $K$ unless $U=F$. So it is exactly the entries outside $K$ that raise the dimension, from 1 to 2 and then to 3. ∎

## 3. The masked proof

Without its masks, the proof follows the outline of Flock, by [Bünz, Rothblum and Wang](https://eprint.iacr.org/2026/1329). It has three phases. A *zerocheck* (rounds N0 to N4) uses sumcheck to reduce the circuit's constraints to one claim that is linear in the table's bits and words. A *linear check* (L1 to L4) reduces that to a claim about a single vector. The *tail* proves this last claim against the commitment. Hiding depends on every element that the first two phases send, so we write them out in full.

### Tables and circuits

A table consists of words $W[u,j]$, in $2^{12}$ *blocks* $u$ of 256 words $j$ each. For the commitment, the same words are arranged as $`W_{\nu}[p]`$, in *row* $\nu=\lfloor j/4\rfloor$ at *position* $p=4u+(j\bmod 4)$. Rows from 52 on and positions from $k_0=15{,}872$ on are zero. The *zone* is the first 64 blocks, or equivalently the positions below 256. We write $`W[u,j]_i`$ for bit $i$ of a word, and $\xi_u$ for the vector of all the bits $(i,j)$ of block $u$, except that $\xi_u=0$ on the zone.

There are two kinds of constraint. Bit matrices $\mathsf{A},\mathsf{B},\mathsf{C}$, common to all the circuits, express one call of BLAKE3 within a block. A *circuit* then ties the words together with 32 matrices $M_s$ over $F$, of which 21 are used. Each has a row for each of $2^{14}$ constraints and a column for each word $(u,j)$. Put $w_s=M_sW$. The table *satisfies* the circuit at a public input $x\in K^8$ if, with entrywise products,

```math
\mathsf{A}\xi_u\cdot\mathsf{B}\xi_u=\mathsf{C}\xi_u\ \text{ for all }u,\qquad w_0w_1=w_2,\qquad w_3=0,\qquad\sum_{i<8}w_{16+i}w_{24+i}=w_8,
```

and $W[64,168+i]=x_i$ for $`i<8`$. Our first assumption is that the circuit never reads the zone, so that the prover may fill it at random.

**(Z)** No $M_s$ has a nonzero entry in a column of the zone.

### Masks and the commitment

The prover's random values, or *draws*, are these:

- the zone, $`W_{\nu}[p]`$ for $`\nu<52`$ and $`p<256`$;
- one more row, $G\in F^{k_0}$;
- a key $\kappa\in K^{62}$, which gives a matrix $T$ as in Lemma 3;
- a salt $s_t\in K^8$ for each $`t<n_0=48\cdot 2^{13}`$.

The zone and $G$ are the *masks*.

Each row is encoded with a Reed–Solomon code. A vector $f$ is read as the polynomial $\hat{f}=\sum f_pX_p$, where $X_p$ is a fixed polynomial of degree $p$ over $`\mathbb{F}_2`$, and $X_0=1$. It is evaluated at the points $\omega(t)=\sum t_i\beta_i$, where the $t_i$ are the bits of $t$ and the $\beta_i$ are a Cantor basis of $K$.

- **C0.** Column $t$ is the vector $U_t\in K^{55}$ that holds the 52 values $`\hat{W}_{\nu}(\omega(t))`$ and the three words of $\hat{G}(\omega(t))$. Its digest is $d_t=H_t(s_t,U_t+Ts_t)$. Send $\kappa$ and the *commitment*, which is the Merkle root of the $n_0$ digests.

The leaf hashes $H_t$ are keyed by public constants: a digest of the circuits, the circuit's rank (Section 5) and the proof's *shape*, meaning the sizes of its table and code. They read neither $\kappa$ nor the transcript. The challenges are hashed from the transcript, which starts from the digest of the circuits and $x$, and absorbs everything that is sent except the openings.

### Padded sumcheck rounds

To *pad* an element of $F$ is to send its *true value* plus an entry $G[p]$. There are 140 padded elements, each with its own position. Those of round N1 take $p=128,\ldots,190$, and the later ones take $97,\ldots,127$ and $191,\ldots,236$, in the order of sending.

The verifier keeps a running value $c$, and never removes a pad. It computes with what it is sent, so $c$ picks up a linear combination of the pads, with public coefficients. That combination is settled at the end, against the committed row $G$.

In each sumcheck round the prover has a true polynomial $\mathsf{h}=h_0+h_1Y+h_2Y^2$. It pads two of the coefficients, which it sends as $m$ and $m'$, and gets a challenge $y$. There are two kinds of round.

- An *eq round at $r$* reduces a claim about $(1+r)\mathsf{h}(0)+r\mathsf{h}(1)$. The prover pads $h_1$ and $h_2$, and the verifier adds $(r+y)m+(r+y^2)m'$ to $c$.
- A *sum round* reduces a claim about $\mathsf{h}(0)+\mathsf{h}(1)$. The prover pads $h_0$ and $h_2$, and the verifier replaces $c$ with $m+y(c+m')+y^2m'$. In a sum round *on* two tables, $\mathsf{h}$ is the product of their multilinear extensions, summed over the Boolean variables that remain.

### The zerocheck

The three kinds of quadratic constraint are written as three triples $(a_l,b_l,c_l)$ of functions of $`y\in\{0,1\}^{20}`$, which will be summed with weights $\mathrm{eq}(r,y)$. The first six entries of $r$ are the constants $r_e=\mathsf{x}^{2^e}/(1+\mathsf{x}^{2^e})$.

- Triple 0 holds the bit constraints. At $y=(j,u)$, put $`a_0(\mathsf{z},y)=\sum_{i<64}L_i(\mathsf{z})(\mathsf{A}\xi_u)_{i,j}`$, and define $b_0$ and $c_0$ likewise from $\mathsf{B}$ and $\mathsf{C}$. The $L_i$ are the Lagrange basis of the 64 points $\omega(i)$, $`i<64`$, whose vanishing polynomial is $\sigma_6$. Thus one variable $\mathsf{z}$ runs over the bits of a word, as in [Gruen](https://eprint.iacr.org/2024/108)'s *univariate skip*.
- Triple 1 holds the products: $(a_1,b_1,c_1)=(w_0,w_1,w_2)$ at constraint $`y_{6..}`$.
- Triple 2 holds the sums of eight products: $`(a_2,b_2,c_2)=(\varpi_iw_{16+i},\ w_{24+i},\ [i=0]\varpi_0w_8)`$ at $`i=y_{3..5}`$ and constraint $`y_{6..}`$. The factor $`\varpi_i=1/\mathrm{eq}(r_{3..5},i)`$ cancels the weight of term $i$, and $[i=0]$ is 1 or 0.

The rounds are as follows. Each challenge is an element of $F$, and "add" means that the verifier adds to $c$.

- **N0.** The challenge is $\rho$. Put $`r_{6+i}=\rho^{2^i}`$ for $`i<14`$, $\eta=\rho^{2^{14}}$ and $`\Phi=\sum_l\eta^l(\tilde{a}_l\tilde{b}_l+\tilde{c}_l)`$.
- **N1.** Pad the 63 coefficients of the quotient $\sum_y\mathrm{eq}(r,y)\Phi(\mathsf{z},y)/\sigma_6(\mathsf{z})$, sending them as $R_i$. The challenge is $z$. Start with $c=\sigma_6(z)\sum R_iz^i$.
- **N2.** For each $`e<20`$, run an eq round at $r_e$ with $`\mathsf{h}=\sum_{y'}\mathrm{eq}(r_{>e},y')\Phi(z,y_{<e},Y,y')`$. Its challenge is $y_e$. From now on $a_l,b_l,c_l$ are the values at $(z,y)$.
- **N3.** The next round will send the six factors $a_l,b_l$ under pads $`g_l,g'_l`$, which are entries of $G$, and the verifier will multiply them. So first pad the cross terms that this will create, $`\sum\eta^l(a_lg'_l+b_lg_l)`$ and $`\sum\eta^lg_lg'_l`$, sending them as $m$ and $m'$. The challenge is $\lambda_1$. Add $\lambda_1m+\lambda_1^2m'$.
- **N4.** Send $`a'_l=a_l+\lambda_1g_l`$ and $`b'_l=b_l+\lambda_1g'_l`$. These count as padded elements, with pads scaled by $\lambda_1$. The challenge is $\alpha$. With $(\alpha_0,\alpha_1,\alpha_2)=(\alpha,\alpha^3,\alpha^6)$, add $`\sum_l(\eta^la'_lb'_l+\alpha_la'_l+\alpha\alpha_lb'_l)+\alpha^8\tilde{x}(y_{0..2})`$.

### The linear check

Apart from the pads, $c$ should now equal $\langle N,\sum_u\mathsf{b}(u)\xi_u\rangle+\langle\Gamma,W\rangle$, a weighted sum of bits plus a weighted sum of words. The weights on the bits are $N=\mathsf{r}^T(\alpha\mathsf{A}+\alpha^2\mathsf{B}+\mathsf{C})$, where $`\mathsf{r}(i,j)=L_i(z)\,\mathrm{eq}(y_{0..7},j)`$, and $`\mathsf{b}(u)=\mathrm{eq}(y_{8..},u)`$, taken as zero on the zone. The weights $\Gamma$ on the words are defined by

```math
\langle\Gamma,W\rangle=\sum_{l=1,2}(\eta^lc_l+\alpha_la_l+\alpha\alpha_lb_l)+\alpha^5\tilde{w}_3(y_{6..})+\alpha^8\sum_i\mathrm{eq}(y_{0..2},i)W[64,168+i].
```

Round L1 reduces the first part to 64 sums, one for each bit of a word. Round L2 masks those sums with bits from eight blocks of the zone. It also adds in one word of the zone, $`W_{42}[96]`$, so that position 96 has a nonzero weight in the final claim and can mask the unpadded messages at the end of L4. Round L3 sends the 64 sums and turns them into a claim about words, a form of the *ring switch* of [Diamond and Posen](https://eprint.iacr.org/2024/504). Round L4 combines the rows.

- **L1.** Run eight sum rounds over $j$, on $N$ and $\sum\mathsf{b}(u)\xi_u$. Their challenges are $\ell$. Put $`\mathsf{n}_i=\tilde{N}(i,\ell)`$. Put $`\mathsf{m}(u,j)=\mathrm{eq}(y_{8..10},u-16)\,\mathrm{eq}(\ell,j)`$ for $`16\le u<24`$, and 0 elsewhere.
- **L2.** Let $`o_i=\sum\mathsf{m}(u,j)W[u,j]_i`$. Pad $`\langle\mathsf{n},o\rangle+W_{42}[96]`$, sending it as $m$. The challenge is $\lambda_2$. Add $\lambda_2m$, and put $`\mathsf{t}(u,j)=\mathsf{b}(u)\,\mathrm{eq}(\ell,j)+\lambda_2\mathsf{m}(u,j)`$.
- **L3.** Send $`s'_i=\sum\mathsf{t}(u,j)W[u,j]_i`$ for $`i<64`$. The challenges are $\varsigma$ and $\varsigma'$; write $\varsigma_n$ for $\varsigma$ if $`n<32`$, and for $\varsigma'$ otherwise. Add $`\langle\mathsf{n},s'\rangle+\sum_{n<64}\varsigma_n^{2^n}\sum_i\mathsf{x}^i(s'_i)^{2^n}`$. The weights on the words are now $\mathsf{W}=\sum_n(\varsigma_n\mathsf{t})^{2^n}+\Gamma\prod\ell_e$, with powers taken entrywise, plus $\lambda_2$ at row 42, position 96.
- **L4.** Run six sum rounds over the row index, on $\mathsf{W}$ and $W$. Their challenges $\vartheta$ combine the rows into $`f=\sum\mathrm{eq}(\vartheta,\nu)W_{\nu}`$, and the rows of $\mathsf{W}$ likewise into $\mathsf{W}'$. Let $\mathsf{G}[p]$ be the coefficient of $G[p]$ in $c$ (Lemma 5). Send $E_0=\langle\mathsf{G},f\rangle$ and $E_2=\langle\mathsf{W}',G\rangle$, without pads. The challenge is $\lambda_3$. Put $f_1=f+\lambda_3G$ and $`\mathsf{W}_1=\lambda_3\mathsf{W}'+\mathsf{G}`$.

### The tail

The tail proves that $`\langle\mathsf{W}_1,f_1\rangle=E_0+\lambda_3c+\lambda_3^2E_2`$. It is a fixed algorithm that reads only $f_1$, $`\mathsf{W}_1`$ and challenges. It commits to $f_1$ without salts, and grinds twice, each time taking the least nonce that works. We need not look inside it, because we count the whole of $f_1$ as sent after $\lambda_3$.

After the first nonce, the challenges pick one column $t_j$ in each of 48 disjoint ranges. The prover opens each as $(s_t,U_t+Ts_t)$, with its Merkle path. The whole proof has 9,943 words.

### Stops

An *attempt* is one run of the prover. It tests for the following six conditions, and if one holds it stops and releases nothing. Otherwise the challenges *pass* that test.

- **T1.** $\sigma_6(z)=0$.
- **T2.** $\rho=0$. This is tested at $e=6$ in N2, where the prototype finds $h_1$ by dividing by $r_e$.
- **T3,** tested after $\lambda_2$. Either $\lambda_1\lambda_2=0$, or the 1,664 values $\mathsf{m}(u,j)$ with $`16\le u<24`$ and $`j<208`$ do not span $F$ over $`\mathbb{F}_2`$.
- **T4,** tested after $\lambda_3$. Either $\lambda_3=0$ or $\vartheta$ is *bad*, meaning that $\mathrm{eq}(\vartheta,42)=0$ or that the values $\mathrm{eq}(\vartheta,\nu)$ with $`\nu<16`$ do not span $F$ over $K$.
- **T5.** One of 22 of the tail's challenges is 0 or 1, or the third word of one particular challenge is 0, or a search for $\mathsf{g}$ zero bits fails $2^{\mathsf{g}+8}$ times. The two searches have $\mathsf{g}=21$ and 16.
- **T6.** The verifier refuses the finished proof.

It is T3 and T4 that keep the masks effective.

## 4. One proof at fixed challenges

That the table satisfies the circuit matters in just one place, an identity for the verifier's running value. The rest is a matter of which messages read which masks.

**Lemma 5 (the identity).** Let $W$ satisfy the circuit at $x$, and let (Z) hold. For all masks and challenges, after the sum rounds of L4,

```math
c=\langle\mathsf{W}',f\rangle+\langle\mathsf{G},G\rangle.
```

The weights $\mathsf{W}$ and $\mathsf{G}$ depend only on the circuit and the challenges. $\mathsf{G}$ is zero outside positions 97 to 236. On the zone, $\mathsf{W}$ is zero outside positions 64 to 96, and $`\mathsf{W}'[96]=\lambda_2\,\mathrm{eq}(\vartheta,42)`$.

*Proof.* We follow $c$ through the rounds, writing it as $`c^{*}+\langle\mathsf{G},G\rangle`$, where $\mathsf{G}$ holds the pads' coefficients so far. The characteristic is 2, so equal terms cancel.

*N1.* Triple 1 contributes zero at every Boolean $y$. Triple 2, summed over $`y_{3..5}`$ with its weights, gives $`\sum w_{16+i}w_{24+i}+w_8=0`$. Triple 0 gives a polynomial of degree at most 126 in $\mathsf{z}$ that vanishes at the 64 points. So $\sigma_6$ divides the sum, and $`c^{*}=\sum_y\mathrm{eq}(r,y)\Phi(z,y)`$.

*N2.* If $`c^{*}=(1+r)\mathsf{h}(0)+r\mathsf{h}(1)=h_0+r(h_1+h_2)`$, an eq round leaves $`c^{*}=\mathsf{h}(y)`$. After the last, $`c^{*}=\sum\eta^l(a_lb_l+c_l)`$.

*N3 and N4.* Since $`a'_lb'_l=a_lb_l+\lambda_1(a_lg'_l+b_lg_l)+\lambda_1^2g_lg'_l`$, all the products cancel, and $`g_l,g'_l`$ enter $\mathsf{G}$ with coefficients $\lambda_1\alpha_l$ and $\lambda_1\alpha\alpha_l$. As $w_3=0$ and the public words are $x$, we are left with $`c^{*}=\langle N,\sum\mathsf{b}(u)\xi_u\rangle+\langle\Gamma,W\rangle`$.

*L1.* Suppose that $c=\mathsf{h}(0)+\mathsf{h}(1)+\Lambda=h_1+h_2+\Lambda$ before a sum round. Afterward $c$ is $\mathsf{h}(y)+y\Lambda$, plus the two pads with coefficients 1 and $y+y^2$. So after L1, $`c^{*}=\langle\mathsf{n},s'+\lambda_2o\rangle+\langle\Gamma,W\rangle\prod\ell_e`$.

*L2 to L4.* L2 adds $`\lambda_2\langle\mathsf{n},o\rangle+\lambda_2W_{42}[96]`$, and the term $\langle\mathsf{n},s'\rangle$ of L3 then cancels what is left of the sums of bits. Squaring is additive and fixes bits, so $`\sum_i\mathsf{x}^i(s'_i)^{2^n}=\langle\mathsf{t}^{2^n},W\rangle`$. Thus $`c^{*}=\langle\mathsf{W},W\rangle`$, which L4 turns into $\langle\mathsf{W}',f\rangle$. On the zone, $\Gamma=0$ by (Z), and $\mathsf{t}=\lambda_2\mathsf{m}$, whose blocks are positions 64 to 95. ∎

For now we set the commitment aside. The *view* is all the messages except $\kappa$, the commitment, the salts and the Merkle paths. An opened column counts as $U_t$, and the indices $t_j$ count as challenges. The next theorem says that the view is as random as the verifier's equations allow.

**Theorem 6 (the view).** Let $W$ satisfy the circuit at $x$, and let (Z) hold. Feed the prover challenges that pass T3 and T4. Then $f_1$, $s'$, the 140 padded elements, $E_0$ and the values $`\hat{W}_{\nu}(\omega(t_j))`$ are jointly uniform on $F^{k_0+64+140+1}\times K^{52\cdot 48}$. The rest of the view is a function of these, the challenges, the circuit and $x$. Namely, $E_2$ and the values of $\hat{G}$ solve the verifier's equations

```math
\langle\mathsf{W}_1,f_1\rangle=E_0+\lambda_3c+\lambda_3^2E_2,\qquad\hat{f}_1=\lambda_3\hat{G}+\sum_{\nu}\mathrm{eq}(\vartheta,\nu)\hat{W}_{\nu}\ \text{ at each }\omega(t_j).
```

*Proof.* Since $\lambda_3\ne 0$, we may take the zone and $f_1$ as the independent uniform variables, with $G=(f_1+f)/\lambda_3$. Once $f_1$ is fixed, a pad $G[p]$ gets its randomness from $f[p]$. By T4, at each position of the zone $f[p]$ ranges uniformly over $F$ as the words in the rows below 16 vary.

Put $I=\langle\mathsf{W}',f\rangle$. We apply Lemma 1 to five sets of values, each with its own masks, in the order below. The words of the zone that are not named form $\Omega'$.

| Values | Their masks | Why they are uniform |
|-|-|-|
| $f_1$ | $f_1$ | By the choice of variables |
| $s'$ | Positions 64 to 95 | Bit $i$ of each of these words moves only $`s'_i`$, by $\lambda_2\mathsf{m}(u,j)$. By T3 these weights span $F$ |
| $I$ | Rows below 16, at position 96 | It contains $\mathsf{W}'[96]f[96]$, and $\mathsf{W}'[96]\ne 0$ by T3 and T4 |
| The element padded at $p$, for each $p$, with N4 before N3 | Rows below 16, at position $p$ | It contains $f[p]/\lambda_3$ or $\lambda_1f[p]/\lambda_3$, and $\lambda_1\ne 0$ by T3 |
| The $`\hat{W}_{\nu}(\omega(t_j))`$ | Positions below 48 | The matrix $`(X_p(\omega(t_j)))_{p,j<48}`$ is invertible, as the points are distinct and $\deg X_p=p$ |

It remains to check that no value reads a later mask. By (Z), the true values up to L1 read no word of the zone, except that N3 reads the pads of N4, which is why N4 goes first. The true values of L2 and L4, and $s'$ and $I$, read the zone only at positions 64 to 96, because their weights vanish at its other positions, in every row. And $s'$ does not read position 96.

By Lemma 5, $E_0=\langle\mathsf{G},f_1\rangle+\lambda_3(c+I)$, where $c$ is a function of the elements sent. So $E_0$ may replace $I$ among the uniform values. Expanding $\langle\lambda_3\mathsf{W}'+\mathsf{G},f+\lambda_3G\rangle$ gives the first equation, and the second is the definition of $f_1$. ∎

This gives a *sampler* for the view that needs no table, and that works in the order of sending. Because $`\mathsf{W}_1[96]\ne 0`$, the first equation can be read as a condition on $f_1$. So the sampler draws every element up to and including $E_2$ uniformly, and then draws $f_1$ and the columns uniformly, subject to the equations.

We now let a strategy choose the challenges, and account for the stops. The prover tests $\lambda_1$ and $\vartheta$ only some time after it gets them, and the messages that it computes in between need not be masked. They are never released, so we may cut the trace off before them.

**Proposition 7 (stops).** (a) Let (Z) hold. End the trace at a stop, at $\lambda_1=0$ or at a bad $\vartheta$, whichever comes first. Against any strategy, its distribution is the same for all tables that satisfy the circuit at $x$. Together with the strategy, the trace determines where the prover stops and how many nonces it tries.

(b) For uniform challenges, T1 to T4 stop an attempt with probability below $`81/q<2^{-185.6}`$, and T5 with probability below $2^{-64}+44/q+2\exp(-256)$.

*Proof.* (a) Use Lemma 2, counting a failed search as a challenge. We need every prefix of the trace to have a distribution that does not depend on the table. For a prefix that ends before $E_0$, apply Lemma 1 with $s'$ masked as above and each padded element masked by its own $G[p]$. This needs $\lambda_1\ne 0$ from N4 on, and T3 from L3 on. From $E_0$ on, the challenges so far extend to challenges that pass T3 and T4, so the messages are a marginal of the view in Theorem 6.

After $\lambda_1=0$ or a bad $\vartheta$, the prover's next test stops it whatever the later challenges are, and no search lies in between. Finally, T6 depends only on the trace and the strategy.

(b) We count bad values, each of probability $1/q$. There are 64 for $z$, and one each for $\rho,\lambda_1,\lambda_2$ and $\lambda_3$. For the span in T3 there is the value $\ell_7=1$, and otherwise Lemma 4(a) applies to $`\ell_{0..6}`$ and $`y_{8..10}`$. The six entries of $\vartheta$ have seven bad values in all: one each that makes $\mathrm{eq}(\vartheta,42)$ zero, and $\vartheta_5=1$. Apart from those, Lemma 4(b) leaves a probability of at most $4\cdot 2^{-384}$. The three terms for T5 are its three conditions. ∎

T6 adds no stops if the tail is complete, which Lemma 8 in Part III of [the privacy and liveness proofs](recursive-privacy-liveness.md) shows for the protocol as written. Hiding does not depend on that.

## 5. The step, for any hash

### Sixteen circuits

The recursive design has a fixed *registry* of sixteen circuits. Each has an *id*, a *rank* and some number of *slots*. A slot holds one child, whose id must come from a given set and whose rank is at most its parent's. Twelve of the circuits are *masked*, and use the proof of Section 3. The other four are *unmasked*. A first attempt at one of these makes no draws, and so is deterministic. A later attempt takes a new range of nonces. It may also be *salted*, as in the prototype, by writing fresh random words into the table where no constraint reads them. The proof may show these words, so they must serve nowhere else.

Theorem 9 does not depend on what the circuits prove, but the later sections do. An *action* spends or creates one note, and a *group* is four actions of a payment. An *epoch* is a fixed run of the ledger's blocks. A note has one *nullifier* for each epoch, derived from its nullifier key, and a spend publishes those of the current epoch and the next. A *cache* holds proved *facts*, each saying that a nullifier key had no spend in a range of epochs. A *sync service* can do that work for a wallet from the bare nullifiers, without the key. Statements refer to an *anchor*, a past state of the ledger, and a *lift* moves one to a later anchor.

| Masked id | Rank | Slots | What it does |
|-|-|-|-|
| `hs`, `hv` | 0 | 0 | Check a proof of unspent history, the wallet's own (`hs`) or a service's (`hv`) |
| `up` | 0 | 2 | Joins caches |
| `bd` | 0 | 1 | Turns a service's facts on bare nullifiers into facts on keys |
| `null` | 0 | 0 | Checks two signatures |
| `sgx` | 0 | 1 | Adds one more signature to those of its child |
| `pay` | 1 | 0 | Proves the value part of a group |
| `val` | 1 | 1 | Proves the same, over a cache |
| `rl` | 2 | 1 | Lifts, takes one payment and adds approvals |
| `mv` | 2 | 1 | Lifts, and edits a list of payments |
| `mg` | 2 | 2 | Joins two proofs |
| `imp` | 2 | 1 | Masks the result of an unmasked merge |

The unmasked circuits `wr`, `wc` and `dn`, of rank 2 and with 64, 8 and 1 slots, merge many proofs for `imp` to mask. The last, `seal`, makes the block proof. It has rank 3 and one slot, for `rl` or `mv`.

### Objects and accumulators

All the matrices except those of `seal` are laid out in one table $\mathsf{M}$, indexed by 54 bits. The ids `hs`, `hv`, `up` and `bd`, whose only children are one another, use its restriction to 42 bits, which sets the high bits of the row, block and id to 0. Let $n^{\circ}$ be 54 or 42 accordingly. A *claim* $(\mathsf{w},v)$ is a table of weights and a value, and it is *true* if $\langle\mathsf{w},\mathsf{M}\rangle=v$. An accumulator $\mathrm{acc}=(\mathsf{p},v)\in F^{n^{\circ}+1}$ is the claim that $\tilde{\mathsf{M}}(\mathsf{p})=v$, and $\mathsf{p}$ is its *point*.

A step makes an *object* (id, rank, root, acc, proof). Its *root* is its statement, a digest of such things as payments and an anchor. The proof's public input is

```math
x=(1,\ H_{\mathrm{agg}}(\mathrm{id},\mathrm{rank},\mathrm{key},\mathrm{root},\mathrm{acc}),\ \mathrm{id},\ \mathrm{rank},\ 0),
```

where the *registry key*, $\mathrm{key}$, is a public digest of all the shapes and matrices. The hash value in $x$ is the object's *header*. The rank follows from the id, and the root is never sent, so whoever checks an object must supply it.

The verifier $V^{\circ}$ does everything but read the matrices, and leaves two claims about them. The full verifier, Check, runs $V^{\circ}$ with the true values of these claims, and tests that the accumulator is true.

### What a step does

Each circuit is generated from a program, which the prover also runs to fill in its table. For a masked id it has four parts. The hashes $H'$ and $H''$ below have 256-bit outputs, as does $`H_{\mathrm{agg}}`$.

1. **Verify the children.** For each slot, pick the child's id, bound its rank, hash its header and run $V^{\circ}$. With the child's accumulator, which comes first, this gives three claims $`(\mathsf{w}_i,v_i)`$ per slot.
2. **Fold the claims into one.** Make the *fold draws*: pads $\pi\in F^{n^{\circ}}$, and $\kappa^{\circ}\in K^{11}$, $u^{\circ}\in K^4$ and $s^{\circ}\in K^8$. Commit to the pads by $d^{\circ}=H'(H''(\pi)+u^{\circ}+T^{\circ}s^{\circ},s^{\circ})$, where $T^{\circ}$ comes from $\kappa^{\circ}$ as in Lemma 3. A transcript absorbs values from part 1 and then $\kappa^{\circ},u^{\circ},d^{\circ}$, and gives a challenge $\mu$. Put $`\mathsf{w}=\sum\mu^i\mathsf{w}_i`$ and $c=\sum\mu^iv_i$. Run $n^{\circ}$ sum rounds on $\mathsf{w}$ and $\mathsf{M}$, with unpadded messages. In place of its challenge, round $e$ uses $`\mathsf{p}_e`$, which is that challenge plus $\pi_e$. Put $v=\tilde{\mathsf{M}}(\mathsf{p})$, and assert that $\tilde{\mathsf{w}}(\mathsf{p})v=c$. All of this is witness, and only $\mathrm{acc}=(\mathsf{p},v)$ is published. A circuit without slots has $\mathrm{acc}=(0,\mathsf{M}[0])$.
3. **Compute the header** and the rest of the public input.
4. **Run the app,** the part that is special to the id. It reads the children's roots and some private data, and outputs the root. It may also take the trapdoor branch of Section 8.

An *input* consists of children and data. It is *valid* for an id and a root if each child passes Check and has an id that its slot allows, and part 4 ends with that root and with all its assertions met. Checking the children is the caller's duty.

A step makes up to 8 attempts, each with entirely new draws. It takes the first that does not stop, and outputs the object if Check passes. (The unmasked `wr`, `wc` and `dn` skip this last check.)

Besides (Z), we make two assumptions about the implementation.

**(S)** The program has the structure described. Part 1 is the same code that Check runs for the header and $V^{\circ}$, with the tests of id and rank added. Parts 1 and 4 read no draw. In parts 2 and 3, every assertion except $\tilde{\mathsf{w}}(\mathsf{p})v=c$ merely defines a value, and always holds. On children that pass Check, parts 1 to 3 run to their end, and the $\tilde{\mathsf{w}}$ that they compute is the multilinear extension of $\mathsf{w}$.

**(C)** If the program's assertions pass when it is run, the table that it writes satisfies the circuit. All provers compute claims and messages as stated, with the same tail, the same cap on searches and the least nonces.

For the prototype, a mechanical check of the circuit files, run as compiled code, takes the place of (Z), (S) and the first half of (C), for a program that is read off them (Section 11). That the prover's code fills the same table and computes its messages as stated is tested. Its prover also tests each table against the circuit before it commits, and the part of that test which evaluates the app's constraints serves as the assertions of part 4. [A supplement](proof-cycle-node-completeness.md) reduces the first half of (C) to four facts about the code and an account of how it fills the table, and gives the tests. Beyond their stated inputs and output lengths, Sections 5 and 6 assume nothing about the hashes.

### The step hides its input

**Lemma 8 (the point).** Assume (S), (C) and a valid input for a masked id. (a) For all fold draws, the table that the program writes satisfies the circuit. (b) If the id has slots and the fold draws are uniform, then $\mathrm{KL}(\mathsf{p}\Vert\text{uniform})\le\delta$.

*Proof.* (a) By validity, the assertions of parts 1 and 4 hold and all the claims are true. So $c$ starts at $\langle\mathsf{w},\mathsf{M}\rangle$ and, whatever the point, ends at $\tilde{\mathsf{w}}(\mathsf{p})\tilde{\mathsf{M}}(\mathsf{p})$.

(b) Given $\pi$, the vector $H''(\pi)+u^{\circ}$ is uniform and independent of $\kappa^{\circ}$. So by Lemma 3, $(\pi,\kappa^{\circ},u^{\circ},d^{\circ})$ is within relative entropy $\delta$ of a distribution in which all four are independent. There, the challenge of round $e$ depends only on the input, $\kappa^{\circ},u^{\circ},d^{\circ}$ and $`\mathsf{p}_{<e}`$. Adding $\pi_e$ makes $\mathsf{p}$ uniform, by Lemma 1. ∎

We show the attacker more than a prover would. The *record* of an attempt, stopped or not, is its accumulator, $\kappa$, all $n_0$ digests, the trace of Proposition 7 and the opened salts. The bytes of the proof, the stops and the lengths of the nonce searches are all functions of the records.

**Theorem 9 (witness indistinguishability).** Assume (Z), (S), (C) and uniform draws.

(a) For each masked id and each root there is a distribution $\mathcal{D}$ such that, for every valid input, $\mathrm{KL}(\text{record}\Vert\mathcal{D})\le(n_0+1)\delta$.

(b) Let an unbounded attacker, possibly quantum with classical requests and answers, make requests adaptively. Each consists of a masked id, a root and two inputs that are valid for them, made in any way. It is answered with the records of a step on input $b$. If there are at most $Q$ attempts in all, the attacker's advantage is at most

```math
\varepsilon=\sqrt{2Q(n_0+1)\delta}<2^{-118.2}\sqrt{Q}.
```

*Proof.* (a) We pay $\delta$ for each of the $n_0$ digests and $\delta$ for the point. First fix $x$ and a table that satisfies the circuit. Drawing a salt $s_t$ is the same as drawing the digest $d_t$ from $`P_{T,U_t}`$, and then drawing $s_t$ uniformly among the salts that give $d_t$. The *ideal* proof draws $d_t$ from the mean distribution of Lemma 3 instead, and $s_t$ by the same rule, or uniformly if no salt fits.

Each column $U_t$ is uniform and independent of $\kappa$, because $X_0=1$ and position 0 is a mask in every row and in $G$. The columns are far from independent of one another, but that does not matter. Given $\kappa$ and the masks, the digests are independent, so their relative entropies add, and each term needs only the distribution of $(\kappa,U_t)$. By Lemma 3, the real proof is within $n_0\delta$ of the ideal one.

In the ideal proof, $\kappa$ and the digests are independent of the masks, and an opened salt depends only on them, the opened column and fresh randomness. So all the hashing is a strategy, and by Proposition 7(a) the ideal record has a distribution $\mathcal{D}^{\circ}(x)$ that does not depend on the table. The sampler of Section 4 defines it for every $x$.

Let $\mathcal{D}$ draw $\mathsf{p}$ uniformly, or take 0 for an id without slots, put $v=\tilde{\mathsf{M}}(\mathsf{p})$, and then draw from $\mathcal{D}^{\circ}(x)$ for the resulting $x$. Given $\mathsf{p}$, the real record is a mixture over satisfying tables, by Lemma 8(a). Convexity, Lemma 8(b) and the chain rule give the bound.

(b) Apply the chain rule over the attempts. Given the classical past, the next request has the same distribution whether the prover or $\mathcal{D}$ has been answering. This holds for a quantum attacker too, since the prover touches only the requests and its own draws. By Pinsker's inequality, each value of $b$ is within statistical distance $\sqrt{Q(n_0+1)\delta/2}$ of the game in which $\mathcal{D}$ answers. ∎

Our hashing departs from the transformation of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116): it uses chaining values as challenges, leaves the tail's tree unsalted, and grinds. All of that is part of the strategy, so it costs nothing here.

A step has at most 8 attempts, which gives $`\varepsilon<2^{-116.7}`$ for one step and $2^{-96.7}$ for $2^{40}$ steps. It is the length of the salts that keeps the bound for one step above $2^{-128}$. A ninth word in $s_t$ and $s^{\circ}$ would give $2^{-148.7}$, but verifying it takes 48 more table blocks per child, which `rl`, `mv`, `mg`, `up` and `bd` cannot spare. As it is, masking takes 605 of the 10,108 words of proof and accumulator, and 152 of the 3,968 table blocks of a circuit with one child. A second child adds 61. An attempt draws 25.7 MB, nearly all of it salts. [A script](../../code/zero-knowledge/proof-cycle-node-hiding/bounds.py) computes these figures, and reads the circuits' free blocks from [the prototype's counts](../../code/shared/recursive-proof/circuits-seeded.out).

Among the valid inputs for one id and root, then, a step hides the data, the children, and their ids, ranks and makers. So it also hides its depth, which no word of an object counts. It does not hide its own id and root, which are in $x$. Check tests a guess of both, a zero point shows an id without slots, and the object's length shows $n^{\circ}$.

Nor is this yet zero knowledge. Sampling from $\mathcal{D}$ means inverting $H_t$, so the theorem does not exclude that a proof shows some function of the root that is hard to compute. Section 8 excludes that computationally, when the trapdoor's constant is uniform.

## 6. What releases show

Theorem 9 is about one step, but what reaches the public is often the last of several. The earlier work enters that last step only as part of its input, and the step hides its input. So it hides the earlier work too, as long as none of that work fails.

A *bundle* is one payment. Its *item* is a digest, made by a hash tree from a value item and a signature item for each of its groups. The objects that circulate in the mempool are *mergeable proofs*. For a lone bundle, such a proof has id `rl`, and its root hashes an anchor and the item. For several bundles it has id `mv`, and its root hashes an anchor and a chain over the sorted *list* of items. So the list and the anchor fix both id and root, and only the accumulator and the proof need be sent with them. Many different proofs may be in circulation for one list and anchor, and in discussing merges we call them *copies*.

An *operation* (paying, rerandomizing, lifting, merging or unmerging) is a sequence of steps on one *host*, the computer that does the proving. Its last step makes the mergeable proof, and nothing else leaves the host. A *close* is what a *block prover* does: an operation followed by a step of `seal`, of which only the block proof is released. That step has no data, and its root is its child's. [The prototype's host](../../code/shared/recursive-proof/ledger/src/stamp.rs) is built from operations of this form. Its `seal` wraps whatever mergeable proof it is given, so the fresh step of a close is left to its caller. The steps before the last masked one are *inner* steps, and one *fails* if all its attempts stop or its object does not pass Check.

**Corollary 10 (unlinkability).** Under the hypotheses of Theorem 9, let the attacker submit pairs of operations, or pairs of closes, with one list and anchor for each pair. It chooses their data and the objects that they start from, such that these objects pass Check and each step's input is valid unless an earlier step fails. It sees the releases of side $b$. Then its advantage is at most $\varepsilon+P_0+P_1$, where $Q$ counts the attempts of the last masked steps, and $P_b$ is the probability that an inner step fails on side $b$.

In particular, rerandomize a mergeable proof that passes Check by taking one step, and count a failure as an outcome. Given the child, its maker's randomness and its whole history, the result is within relative entropy $8(n_0+1)\delta$ of a distribution that depends only on the list and the anchor.

*Proof.* When an inner step fails, answer from $\mathcal{D}$, at a cost of $P_b$. Otherwise the last masked step has a valid input, which includes the inner objects, and Theorem 9(a) applies on each side. Since `seal` has no data, the block proof is a function of its child and of independent salts, and shows nothing more. The same would hold for any final wrapper with randomness of its own. ∎

Anyone who has a mergeable proof, its list and its anchor can take that one step. So with true randomness, and up to $\varepsilon+P_0+P_1$, a mergeable proof [is linked neither to the proofs that it was made from nor to later releases](../../goals.md#r18), except by its statement. Even those who made or merged the children cannot tell from its bytes which copies were used, how a merge was partitioned or which items were dropped. Nor can they tell which signers, cache, service or older anchor lay behind it. This is the *derivation privacy* of [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/012) (Definition 2.4), which [Chakraborty et al.](https://eprint.iacr.org/2025/311) study at any depth of recursion.

No useful bound on $P_b$ holds for every hash, since a hash might return only bad challenges. For uniform challenges, a masked step stops with probability about $2^{-512}$. An unmasked step whose retries change only the nonces stops with probability about $2^{-183}$. That figure comes from [the study of when honest provers fail](../systems/honest-prover-completeness.md), which also treats salted retries, and sketches a bound on $P_b$ under assumptions on the hash. The figure holds for an input chosen without regard to the hash. The attacker of Corollary 10 may give an unmasked step its children, so the bound grows with its hash queries, as $c\cdot 2^{-183.9}$ plus a collision term for $c$ classical ones. Against an unbounded attacker only fresh draws or salts keep $P_b$ small, even for a random hash.

Signatures and proofs of unspent history are data here, so their failures lie outside $P_b$. The prototype's history prover is salted and makes three tries. For uniform challenges, the same study bounds a stop of one try by $2^{-88.2}$.

The corollary leaves four things to be careful about.

- **Statements still link.** Releases that contain the same bundle contain the same item. A payment shows the epoch of its older anchor, and its expiry may identify that anchor. The order of a list and the choice of anchor are visible too, so they must be fixed by rule.
- **A malicious maker can mark its own output.** One honest rerandomization removes the mark.
- **The block proof is unmasked.** If it is made directly over a released proof, its unpadded accumulator tells the holders of that proof that their copy was used. So [the specification](../systems/recursive-design-specification.md) has the block prover first take a fresh step, of the id that the list fixes. Consensus enforces neither the freshness nor the id.
- **Children must be checked.** If Check is skipped, or if (C) has a gap, then a child's maker can cause a refusal, which would show that the child was used. The prototype's steps and host leave this check to their caller.

### Objects that are not for strangers

Only `rl`, `mv` and `seal` are admitted to the mempool or a block, or accepted from a *co-payer*, who funds part of a shared payment. But a host also makes and handles the other objects, and some of these go to a *delegate*, who proves on a wallet's behalf. It is the host's duty to keep each within the circle shown here.

| Object | Who sees it | What they learn |
|-|-|-|
| `rl`, `mv` | Everyone | The list and the anchor |
| `seal` | Everyone | The same, and at most its child |
| `rl` on one part or group of a payment | A co-payer or delegate | Those items and the anchor |
| `pay`, `val` | The host and its delegate | The id, and so whether a cache was used |
| `null`, `sgx`, `mg`, `imp` | The host | The id; a co-signer could test who signed |
| `wr`, `wc`, `dn` (unmasked) | Its maker | The children and lifts |
| An inner proof of history (unmasked) | Its maker | What was looked up |
| A cache (`hs`, `up`, `bd`) | The host | The last id, and all the facts, with their nullifier keys and epochs |
| A copy of part of a cache (`up`) | A delegate | At most 8 facts, at one anchor |
| `hv` | The service and the host | All the lists of bare nullifiers that were proved together, with their epochs |

Whoever holds one of the last three is told what its root hashes. By Theorem 9, a delegate's copy hides all the other facts, and the host should copy only those of the notes being spent. By Corollary 10, a payment hides a service's object that passes Check, however it was made, unless a step is refused or fails. But a service that batches its clients shows them one another's lists of nullifiers. It can also drop or shorten a list, and unless the host tests for this on receipt, the refusal comes when it tries to pay.

## 7. Seeded randomness

Our prototype never uses true randomness. It expands its draws from a short seed, and so has to reckon with the seed's sources repeating, as they may when a machine is cloned or rolled back. A mask must never meet two challenges: in the example of Section 1, $a+\gamma g$ and $a+\gamma'g$ together reveal $a$. So the seed hashes the step's whole input, along with a stored secret and the system's randomness. Barring faults, a second run then either repeats a proof exactly or has new masks. What an observer can still see is the repetition.

Write $B$ for unkeyed BLAKE2b with domain tags, and $B_k$ for a stream keyed by $k$. A step has four *strings*: $hk$, a secret that the host stores; $cw$, which the caller may add; and $os_1$ and $os_2$, which are 32 bytes each from the system's generator. Let $\mathrm{in}$ consist of the registry key, a digest of the prover's code, the id, rank and root, the branch bit of Section 8, the children, and every free word and hash input of the app, other than the secret of that branch.

| Line | Secret | Made from | Used for |
|-|-|-|-|
| 1 | $hw$ | $B(B(hk,cw))$, or $B(hk)$ if there is no $cw$ | One command |
| 2 | $\mathrm{seed}$, of 256 bits | $B(os_1,hw,\mathrm{in})$, with a digest standing for the long parts of $\mathrm{in}$ | One step |
| 3 | $sd_i$ and the fold draws | $`B_{\mathrm{seed}}(i)`$ | Attempt $i$ |
| 4 | $mk_i$, of 512 bits | $B(B(os_2),\mathrm{seed},sd_i,\mathrm{key},\text{outer words})$ | Attempt $i$ |
| 5 | The zone, $G$, $\kappa$ and the salts | $`B_{mk_i}(\text{tag},\text{length},\text{counter})`$ | Attempt $i$ |

The *outer words* are words 160 to 207 of each table block outside the zone, and $x$ is among them. The network's constants are in the circuits, and hence under the registry key. So every draw depends on all the parameters, the code and the input. The draws come at two levels: the masks depend on $os_2$, but the fold draws, and so the accumulator, do not.

We assume that the prover has no other source of variation.

**(D)** An attempt is a function of its number, $\mathrm{in}$, $hw$, $os_1$, $B(os_2)$ and the secret of the trapdoor branch, if there is one, and it takes its draws as the table says. In particular, it takes the least nonces and suffers no fault. The outer words determine that secret and the table outside the zone, while the digest of $\mathrm{in}$ and the fold ignore the secret. An unmasked attempt reads no string, secret or digest of code, and no randomness but its salt, if it has one.

The prototype's seeding is the function `step` in [its file for steps](../../code/shared/recursive-proof/prover/src/node.rs). In that file the secret enters neither the digest nor the fold, and is written among the outer words. [The supplement](proof-cycle-node-completeness.md) tests the other clauses of (D) by replaying strings.

### The game

A *hidden* string is 32 uniform bytes that are never shown and are used nowhere else. Each has a name, and serves as an $hk$, a $cw$ or an $os_1$. Requests are made and answered as in Theorem 9, but each also names one hidden string and gives the other three strings. Names may repeat. So a clone, a rollback, or a stuck or malicious generator is modeled by a repeated $hk$ or $cw$, with $os_1$ and $os_2$ chosen by the attacker.

On side $b$, two requests are *alike* if they agree in the name, in that side's $\mathrm{in}$, and in the given strings other than $os_2$. They are *equal* if they also agree in $B(os_2)$ and in any branch secret. A side's *pattern* says which pairs of requests are equal and, for ids with slots, which are alike.

The given strings may differ between the sides. When the hidden string is $os_1$, we compare $hw$ in place of $hk$ and $cw$, whether or not there is a $cw$. Different strings can have the same $hw$: the pair $(hk,cw)$, for example, and the single string $B(hk,cw)$.

For whole operations we define alike and equal steps by induction. In comparing $\mathrm{in}$, count two children as *the same* if they were given as equal bytes or come from equal steps. If the attacker gives back the object of a last masked step, it counts as coming from that step. Two unmasked steps are equal if their $\mathrm{in}$ agree, apart from the digests of code.

Let $\mathsf{prf}$ be the sum of the multi-key PRF advantages against three families of functions: the map to $\mathrm{seed}$, keyed by the hidden string; lines 3 and 4 jointly, keyed by $\mathrm{seed}$; and line 5, keyed by $mk_i$. The keys of such a game are independent, so the probability that two seeds or two $mk_i$ agree is part of $\mathsf{prf}$. Let $\mathsf{col}$ be the probability that the digest of $\mathrm{in}$ collides under a repeated name, or that two $sd_i$ of one seed agree.

**Theorem 11 (seeded randomness).** Assume (Z), (S), (C) and (D).

(a) If the two sides have the same pattern, the attacker's advantage is at most $\varepsilon+2(\mathsf{prf}+\mathsf{col})$.

(b) The pattern does leak. In attempt $i$, alike requests share their accumulator, and equal requests share the whole record. Two fixed requests with slots that are not alike share the accumulator with probability at most $2^{-128}+\mathsf{prf}+\mathsf{col}$. The same bound holds for two fixed requests that are not equal sharing the record.

(c) If $hk$, $cw$ and $os_1$ are all known, the accumulator of attempt $i$ is a known function of $\mathrm{in}$, whatever $os_2$ is.

(d) Let the attacker of Corollary 10 give only objects of masked ids, and name and give strings for each masked step. If the two sides have the same pattern among their last masked steps, its advantage is at most $\varepsilon+P_0+P_1+2(\mathsf{prf}+\mathsf{col})$. Here $Q$ counts all masked attempts, $P_b$ and $\mathsf{col}$ are taken for uniform draws that repeat as the pattern of all the steps says, and $\mathsf{col}$ also counts children that have equal bytes but are not the same. If retries are salted and names may repeat, $P_b$ also counts a stop of the first attempt of an unmasked step, `seal` included.

*Proof.* (a) Replace the three families in turn by random functions, the first being a function of the digest and of the given strings, or of $hw$ if $os_1$ is hidden. Then pay $\mathsf{col}$ to put $\mathrm{in}$ in place of its digest. Now the fold draws are uniform and new unless the request is alike to an earlier one, and so are the masks unless it is equal to one. Equal requests repeat their answers, by (D). Apply the chain rule as in Theorem 9, with $\delta$ for each new point and $n_0\delta$ for each new proof. The latter bound holds for every table, and so also given earlier proofs of the same table. The ideal distribution depends on the side only through its pattern.

(b) Compare the points or the keys $\kappa$. By Lemma 8(b) and Pinsker's inequality, a new point takes a given value with probability at most $`\sqrt{\delta/2}+1/q<2^{-128}`$.

(c) Lines 1 to 3 do not read $os_2$.

(d) After the same replacements, draws repeat just as the pattern says. From the first failure on, answer all steps from the ideal distribution, at a cost of $P_b$. Apply the chain rule over all new points and proofs, seen or not, whose inputs are valid. An ideal record depends only on the id, the root and the point of alike steps. So an unseen record is independent of all that is shown until a last step repeats it or its point, and it then serves as a new sample. If no name repeats, no two masked steps are alike. All draws are then new, and the game is that of Corollary 10, which needs no term for first attempts. ∎

So a clone with a stuck generator shows whether it has used the same input before, and whoever can feed it inputs can test a guess. By (b), a stuck block prover may wrap, byte for byte, a proof that it has itself released. By (c), if the three strings are known, anyone who holds the child can link a rerandomized proof to it. The three strings help only so far as their sources are independent: if $hk$ was drawn from the system's generator and there is no $cw$, secrecy rests on that generator alone. It does so in [the prototype's test ledger](../../code/shared/recursive-proof/circuits/src/host.rs), which gives no $cw$, and constants for $hk$ and the digest of the code.

In (d), if names may repeat, salted retries such as the prototype's add about $2^{-64}$ to $P_b$ for each unmasked step, for uniform challenges, by the table in Section 3 of [the study of when honest provers fail](../systems/honest-prover-completeness.md). But the first attempt is a known function of its input, so an attacker who gives the children can search for a stop (Proposition 1 there). Three copies for each of the 64 slots of `wr` give $2^{101}$ inputs, and a run takes about $2^{23}$ hash calls, most of them for the first Merkle tree. So [we estimate](../../code/zero-knowledge/proof-cycle-node-hiding/bounds.py) that about $2^{87}$ calls, or $2^{55}$ quantum ones, bring $P_b$ near 1. The loss is real when the strings repeat and the retries' salts do not, as a malicious generator can arrange. Two equal operations over such children then give different releases, where over other children they give equal ones. A new hidden $os_1$ for each step removes the term, since no name then repeats.

This hiding is computational, so $\mathsf{prf}$ must also be small against someone who reads the proof long afterward. An unbounded observer could search for $mk_i$, test it against the public $\kappa$, and heuristically recover all the masks. We give $\mathsf{prf}$ no figure, since two of the families put their key inside an unkeyed hash, and $\mathrm{seed}$ is used both as a key and as an input. Deriving $hk$ from a file, or $cw$ from a wallet's seed, costs one more such term. The game does not cover a string with partial entropy, one that is stolen later, or one that is reused in another role or inside an input.

Generic search sets [a floor](../../code/zero-knowledge/proof-cycle-node-hiding/bounds.py) under both $\mathsf{prf}$ and $\mathsf{col}$. One guess at a 256-bit seed can be tested against all the seeds of $\mathsf{N}$ requests, so $\mathsf{T}$ guesses make $\mathsf{prf}$ at least of order $\mathsf{N}\mathsf{T}/2^{256}$, or $\mathsf{N}\mathsf{T}^2/2^{256}$ for a quantum search with quantum access to a table of the $\mathsf{N}$ targets. At $\mathsf{N}=2^{40}$ this passes $\varepsilon=2^{-96.7}$ near $\mathsf{T}=2^{119}$, or $2^{60}$, and reaches 1 near $2^{216}$, or $2^{108}$. Against distinguishers with advice, a 256-bit key gives no better than about $2^{-128}$ (Appendix C of [unlinkable re-proofs](unlinkable-reproofs.md)). The digest in line 2 has 256 bits, and the attacker picks the inputs. So under a repeated name, a search over $\mathsf{T}$ valid inputs for one id and root makes $\mathsf{col}$ of order $\mathsf{T}^2/2^{256}$, or $\mathsf{T}^3/2^{256}$ for a quantum search. That passes $2^{-96.7}$ near $\mathsf{T}=2^{80}$, or $2^{53}$, but only work done before the last request counts.

## 8. Zero knowledge from a trapdoor branch

Witness indistinguishability promises nothing about a secret that all the valid inputs share. The remedy of Feige, Lapidot and Shamir, which [Fischlin and Rohrbach](https://eprint.iacr.org/2020/1204) recount, is to give every statement one more way of being proved. The circuit holds a 64-byte constant, and accepts any root from a prover who knows a 32-byte preimage of it. A uniform constant almost surely has no preimage, so in real use the branch is dead. But a simulator can *plant* a constant whose preimage it knows, and which looks just as uniform. Theorem 9 then says that its proofs look like everyone else's.

For a *trapdoor* $`td\in\{0,1\}^{256}`$, let $\mathsf{F}(td)$ be 64 output bytes of BLAKE3 keyed by $td$, on a fixed message. Let $\mathsf{prg}$ be the advantage in telling $\mathsf{F}(td)$ from uniform, for uniform $td$. That this is small follows from the claim of BLAKE3's designers that its keyed mode is a PRF. [The variant with plain hash calls](../short-proofs/plain-hash-calls.md) uses two unkeyed calls instead, and there it is [an assumption of our own](../systems/hash-modes.md).

Every masked circuit holds the same constant $\tau$, which the registry key therefore covers. A *branch bit* $\psi$ selects between two conditions. For $\psi=0$ the root is the app's output, and for $\psi=1$ the table holds a $td$ with $\mathsf{F}(td)=\tau$ and the root is free. The children and the app's assertions are checked either way. So the simulator needs a *base* for each id: one fixed input that is valid for that id and some root. Given $td$, an id and any root, Sim takes a step on the base with $\psi=1$.

Four ids have public bases. For `null`, filler signatures will do. A `null` object whose root has a known opening, with a filler signature and 16 filler groups, is a base for `rl`. An `rl` object with such a root gives bases for `mv` and `mg`. For the other ids, any honest input serves.

**Theorem 12 (zero knowledge).** Let the hypotheses of Theorem 9 hold for all $\tau$ and $\psi$.

(a) A uniform $\tau$ has a preimage with probability at most $\delta$.

(b) Let $\tau=\mathsf{F}(td)$, and let bases be given. Even an unbounded attacker who knows $td$ tells steps on valid inputs from Sim, run on their ids and roots, with advantage at most $\varepsilon$.

(c) An attacker tells real steps under a uniform $\tau$ from Sim under $\tau=\mathsf{F}(td)$, with $td$ uniform and not shown, with advantage at most $\mathsf{prg}+\varepsilon$ plus the probability that making the bases fails. With seeded randomness, under (D) and in the game of Section 7, the bound grows by $\mathsf{prf}+\mathsf{col}$, if Sim is told the pattern.

(d) Whatever Sim outputs passes Check, so it can be a child like any other object.

*Proof.* (a) $\mathsf{F}$ takes at most $2^{256}$ of the $2^{512}$ values. (b) The base, together with $td$, is a valid input for every root, so Theorem 9 applies. (c) A distinguisher for $\mathsf{F}$ builds the registry around the string that it is given, and runs real steps. Then use (b). With seeded randomness, replace the functions as in Theorem 11, and let Sim repeat its draws as the pattern says. (d) Sim is a step. ∎

With true randomness, then, a step of `null`, `rl`, `mv` or `mg` is zero knowledge in the common random string model, unless making its base fails, and no hash is programmed. By (b) the zero knowledge is *composable*, meaning that the simulation holds up even against someone who has the trapdoor. Such a step also has *strong derivation privacy* (Definition 2.5 of [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/012)).

*Sketch of a variant.* A second simulator, Sim′, takes the branch only in `null`. Given a list and an anchor, it simulates `null` on their root, and rerandomizes the result by honest steps of `rl` and `mv`. By Corollary 10, the results here and in Section 9 should hold for it too, with its inner failures added.

Theorem 12 has three limits.

**(i) The constant must be drawn.** The prototype's $\tau$ is SHAKE256 of a constant of the network (Section 7 of [the description of the format](../recursion/self-verifying-proof-format.md)), and anyone who recomputes it can tell the two games apart. Since it almost surely has no preimage under $\mathsf{F}$, Theorem 12(b) covers only the same circuits built around a planted $\tau$. Theorems 12(c) and 13 apply to the prototype's circuits only through a heuristic that programs SHAKE256 at this one point. Results 9 to 11 do not need it. On the other hand, whoever is free to pick $\tau$ can plant a trapdoor unseen and prove any root, so $\tau$ has to come from public randomness. If SHAKE256 is modeled as random, trying $N'$ values for the network's constant multiplies the bound of (a) by $N'$.

A trusted setup that publishes $\mathsf{F}(td)$ and erases $td$ would make the zero knowledge statistical, by (b), with true randomness. Soundness would then rest on $\mathsf{prg}$, and in general only against provers that output nothing but false statements. This is the folklore dual of the technique, in Appendix A of [Fischlin and Rohrbach](https://eprint.iacr.org/2020/1204). Their own transformations keep the string uniform: from one-way permutations or from LWE, they make a statistical zero-knowledge argument for one statement serve many. Section 5 of [unlinkable re-proofs](unlinkable-reproofs.md) gets statistical zero knowledge for a uniform string with a non-uniform simulator, which is given a second preimage.

**(ii) Soundness beside simulated proofs does not follow.** The trapdoor is tied to no root. Under a planted $\tau$, a table extracted from an attacker's proof may simply hold $td$, which is of no use to a reduction that already knows it. (Compare Theorem 4.4 of [Arte and Bellare](https://eprint.iacr.org/2020/629), where soundness fails to pass between two indistinguishable kinds of reference string.) [The supplement](proof-cycle-node-completeness.md) sketches a branch that also asks for a signature on the root.

More can be proved for a *twin* of our proof system, which cuts the hashes out of the circuits and sends their inputs and outputs with the proof, for the verifier to check. A twin is not succinct, but it can be analyzed with a classical random oracle. In that model, and under hypotheses on the circuits, Theorems 4 and 5 of [the page on twins](../recursion/proof-cycle-twins.md) do extract beside simulated proofs: with our branch for `null` in one of its four twins, and with the signed branch in all four.

**(iii) Sim needs the root.** That a payment's item hides its notes is a claim about the ledger.

## 9. The ledger's privacy

[Our model ledger](../systems/hash-signature-ledger.md) is proved private with an ideal *box* in place of proofs. The box records a statement if it is handed a valid witness, and shows only the record. We would like to put real proofs in its place. One of its jobs is to hide the honest witnesses, and Sim can take that over. The other is to check the attacker's witnesses, and this matters for privacy too.

In the privacy game the attacker proposes two histories, of which one is run, and may ask only questions that ought to have the same answer in both. Suppose that the attacker could take the commitment of an undisclosed note from an honest payment to Bob, and *splice* it into a payment of its own, on a chain that lacks the original. Going by the honest payments on that chain, Bob has not been paid. So the game lets the attacker ask Bob about this note in one history, and about some other unpaid note in the other, since he should credit neither. But Bob's wallet finds the commitment, and its answer gives the history away.

The box prevents this, since the attacker's witness would hold a preimage of the commitment. Under a planted $\tau$ we cannot count on extracting that preimage. Fortunately, a splice can be recognized from outside, with no witness, and an event that can be tested efficiently has nearly the same probability in indistinguishable games. So it is enough that splices be rare in the real game, where nobody has a trapdoor.

### The model

We recall what we need from Section 7 of the model's page. *Honest values* are the wallets' seeds, fresh random values and hashes, as opposed to numbers and whatever others write. A hash is *open* if all the honest values among its arguments are shown or open. Any other honest value is a *handle* once it is shown, and *secret* until then. In the game below, only the commitments of disclosed notes and hashes of shown or written values are open. So, short of a preimage, handles can be recognized by recomputing hashes from the *attacker's view*, which is all that it has written or seen.

A payment is laid out once, as a *plan*, and can then be proved in several *versions*. A version consists of the signed digest, an anchor, epoch and fee, the flow to the transparent pool of public coins and the input from it, a *descriptor* $A_j$ for each group, two *tachygrams* (published values) for each action, and a commitment to the change. The groups form a ring, and each has two statements.

- The value statement $V_j$ names the anchor, the epoch, the transparent input, and whether $j$ is first (with the flow) or last (with the fee). It also names values that its witness must hash to: $`A_{j-1}`$, $A_j$, the group's tachygrams and, if $j$ is last, the change commitment.
- The signature statement $S_j$ names the signed digest and $A_j$, and its witness must hash to $A_j$.

The signed digest covers the descriptors and no anchor, epoch or fee, so all versions of a plan share it. A version *copies* an honest release if the two differ at most in their anchors.

The attacker $\mathcal{A}$ builds all the chains, and sends pairs of wallet *moves*: show an address, plan a payment, release a version, disclose a note, list a nullifier, or test whether a note is credited. One side of each pair is run. The game stops unless the pairs follow the rules of the model's Corollary 3. Among other things, the sides must agree in counts, flows, fees, anchors, disclosed values and the results of tests, where a test of a value that is not open is read off the releases that the chain copies.

We add to the model that $\mathcal{A}$ may lift proofs, and may make *mints*, commitments that validators hash from values in the clear. Wallets *test* a chain only for a note's commitment and nullifiers, which they look for among the tachygrams, change commitments and mints. They take the first match.

Theorem 7 of [the model's supplement](../systems/hash-signature-ledger-games.md) treats the game without lifts or mints. It takes a fixed hash, the box, fresh randomness for each plan, and notes that are disclosed at once or never. It bounds the advantage by

```math
2Z'(2\epsilon+\epsilon'+3Q'/2^{256}),
```

where $Z'$ is twelve times the number of honest values on both sides, $Q'\ge Z'$ counts all values, $\epsilon$ is a PRF advantage, and $\epsilon'$ is the probability of finding a preimage of a uniform value. We follow its proof, through Games 1 and 2, but drop the part that inspects the attacker's witnesses. We read three facts off what remains, and take them as hypotheses about the game with lifts and mints. They are meant for each side, and for any program that plays the attacker and decides from its view and randomness which chains are accepted. A *tie* is an accidental equality of two honest values, and a *guess* is a secret value that the attacker writes.

- **(M1)** Game 1 answers tests of values that are not open from the releases that the chain copies, and raises a *flag* if the test on the actual values disagrees. It reads no key, and honest witnesses are not computed.
- **(M2)** Game 2 replaces the keyed functions by random ones. Ties apart, this moves the probability of an event that is computed in every hybrid by at most $Z'(2\epsilon+Q'/2^{256})$.
- **(M3)** Game 2 is the same on both sides, and its handles and tested secrets are uniform and independent. A preimage of a handle has probability at most $Z'\epsilon'$, and a guess or a tie at most $2Q'Z'/2^{256}$.

### The game with real proofs

The game $\mathcal{G}$ has no box, and has a uniform $\tau$. A release also shows the result of a last step of `rl`, made with a new hidden $os_1$, on the root that the version fixes. The attacker makes everything else: its own payments, mints, lifts, merges and closes. A pair of moves counts if its chains pass the validator, which runs Check on proofs.

In $`\mathcal{G}_1`$ we plant $\tau=\mathsf{F}(td)$ without showing $td$, and Sim answers, with no inner steps. And $`\mathcal{G}_2`$ is Game 2 of $`\mathcal{G}_1`$, in which wallets hold random values and no key, so that the simulated roots have no known witness.

A *splice* is a version in an accepted chain that, at the time when the moves name it, holds a handle as a tachygram or change commitment, and copies no earlier release. This can be decided from the attacker's view. We need one of two assumptions. Here and below, probabilities are for the worse side.

**Assumption (Y).** In one of $\mathcal{G}$, $`\mathcal{G}_1`$ and $`\mathcal{G}_2`$, a splice has probability at most $\varepsilon_Y$.

**Assumption (X).** The attacker is classical, and there is an efficient extractor $\mathcal{E}$ that reads only its randomness and its view so far. In $\mathcal{G}$, except with probability $\varepsilon_X$, at each move that names accepted chains $\mathcal{E}$ outputs a derivation of each block's object.

A *derivation* is a finite acyclic graph of satisfying tables, each written once and each matching a header in its parents. Its paths end at circuits without slots, at caches, or at the id and root of an earlier release. It is *short* if some $S_j$, or some $V_j$ apart from its anchor, was not released earlier, and yet a fixed efficient decoder finds no arguments that hash as that statement requires. Let $`P_{\mathrm{br}}`$ be the probability in $\mathcal{G}$ of a short derivation while $\tau$ has no preimage. Bounding it calls for collision resistance and *correct circuits*, whose constraints express their apps, but not for the soundness of histories, caches, services, lifts or signatures.

Finally, honest provers may fail. Let $`P_{\mathrm{stop}}`$ be the probability in $\mathcal{G}$ that a wallet's tests pass, and yet signing fails, a signer or inner prover overruns a cap on its work, or the last step gets no valid input. Add to it the probability in $`\mathcal{G}_1`$ that making Sim's bases fails. (Statement 1 of [the study of when honest provers fail](../systems/honest-prover-completeness.md) sketches a bound, under further assumptions.) In $\varepsilon$, take $Q$ to be 8 times the number of releases.

**Theorem 13 (privacy with real proofs).** Let the apps accept the wallets' data. Assume (Z), (S), (C) and (D) for all $\tau$ and $\psi$, and (M1) to (M3). Assume either (Y), with $`\varepsilon^{*}=\varepsilon_Y`$, or (X), with $`\varepsilon^{*}=\varepsilon_X+\delta+P_{\mathrm{br}}`$. Let $\varepsilon_L$ be the model's bound above, for the program $\mathcal{B}$ that runs $\mathcal{A}$, Sim, Check and, under (X), $\mathcal{E}$. Take $\mathsf{prf}$, $\mathsf{col}$ and $\mathsf{prg}$ for programs that run all of these and the wallets once. Then

```math
\mathrm{Adv}_{\mathcal{G}}(\mathcal{A})\le\varepsilon_L+2(\mathsf{prf}+\mathsf{col}+\mathsf{prg}+\varepsilon+P_{\mathrm{stop}}+\varepsilon^{*}).
```

*Proof.* Fix a side and a bit. We bound the probability that $\mathcal{A}$ outputs the bit by that in a last game, common to both sides, plus half the claimed bound. Adding this for one side with bit 1 and the other with bit 0 gives the theorem.

*From $\mathcal{G}$ to $`\mathcal{G}_1`$.* Halt without output at the event of $`P_{\mathrm{stop}}`$. If (Y) is assumed of $\mathcal{G}$, halt also at a splice, before the move's tests. Under (X), halt there if $\mathcal{E}$ fails or a derivation is short. This costs at most $`P_{\mathrm{stop}}+\varepsilon^{*}`$, using Theorem 12(a) under (X).

The halted game is efficient. So we may give the last steps true randomness, then plant $\tau$, and then let Sim answer, always on roots that have valid inputs. These changes cost $\mathsf{prf}+\mathsf{col}$, $\mathsf{prg}$ and $\varepsilon$. Once Sim answers, no release depends on a wallet's signatures or inner steps. So we drop these, and with them the halt at the event of $`P_{\mathrm{stop}}`$, which only raises the probability. The halts that remain read only the attacker's view and randomness. If (Y) is assumed of $`\mathcal{G}_1`$, start halting at splices now.

*From $`\mathcal{G}_1`$ to Game 2.* Now $\mathcal{B}$ computes the objects, acceptance and halts from its view and randomness. Game 1 differs only after the flag. By (M1) and (M2), the event "output or flag" moves to Game 2, which is common to both sides by (M3).

It remains to bound the flag, so let a test disagree in Game 2 before any halt. If it reads no chain, but only addresses and the commitments of named notes, this is a guess, a tie or a preimage, as in the model's proof. Otherwise, since a copy shows the values of its release at its epoch, the chain holds the tested value somewhere else. If that value is secret, this is a guess or a tie, where $Q'$ counts the mints. If it is a handle, then in a mint it gives a preimage, in a copy of a release it gives a tie or a preimage, and anywhere else it makes a splice. Under (Y), a splice has either been halted or costs $\varepsilon_Y$ now.

*Splices under (X).* We argue as in Lemma 10(b) of [the end-to-end analysis of the tower design](../systems/tower-design-end-to-end.md). Let group $j$ of a version hold a handle, and suppose that there is no tie and that no derivation gives a preimage of a handle. Then $V_j$ was released. So $`A_{j-1}`$ is a handle of the same plan, and $`V_{j-1}`$ was released too. Continue around the ring, where the mark "last" aligns the groups. The plan fixes the flow and the transparent input, the epoch fixes all the tachygrams, and the last group fixes the fee and the change. Also $S_j$ was released, and since $A_j$ belongs to the plan, the signed digest is the plan's. So the version copies the release that its last group came from. ∎

All the reductions run $\mathcal{A}$ once. So under (Y) it may be quantum, with classical moves, if every assumption holds against quantum programs. And since splices happen only at moves, any work that it does after its last move bears only on $\mathsf{prf}$, $\mathsf{prg}$ and $\varepsilon_L$.

### What is assumed, and what is reached

Assumption (Y) widens the transaction non-malleability of [Zerocash](https://eprint.iacr.org/2014/349), and Bob's example suggests that some of it is necessary. What the theorem adds is that a question of distinguishing becomes one of forging, much as when [Bellare and Namprempre](https://eprint.iacr.org/2000/025) (Theorem 3.2) get chosen-ciphertext security from the integrity of ciphertexts.

Assumption (X) is a strong form of extraction. Like [other recursive proofs](../../07-recursion.md), ours already assume an extractor, which is given the provers' views and the signatures that they received (Section 7 of [the description of the format](../recursion/self-verifying-proof-format.md)). But $\mathcal{E}$ cannot look inside the honest provers, a setting that [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) study. Instead it stops at released roots, which all have witnesses, as in the true-simulation extractability of [Dodis, Haralambiev, López-Alt and Wichs](https://eprint.iacr.org/2010/154). We can derive neither (X) nor (Y) from the design's own assumption, and we give $`\varepsilon^{*}`$ no value.

*Sketch of how they compare.* The steps of the proof also carry the event "splice" from game to game. So the three forms of (Y) differ by at most twice the other terms, and the branch does no harm here, although it is tied to no root. Assumption (X), with $`P_{\mathrm{br}}`$, bounds all three, but unlike them it is not falsifiable.

The twins of Section 8 have an analogue of (Y). Under further hypotheses, Theorem 6 of [their page](../recursion/proof-cycle-twins.md) bounds splices in $`\mathcal{G}_2`$ with twin proofs and Sim′, though three of the four twins need the signed branch. We cannot carry that bound to real proofs.

Theorem 13 is about the model, which has no circuits of its own and is much simpler than the design. An account has one signer. There are no co-payers or delegates, who hold inner objects and could splice at will. Nor are there holders of viewing keys, services, clones, thefts, late disclosures, honest mints or memos that deliver notes. (The model's Theorem 6 does cover clones, delegation and theft, but it programs the hash that our circuits compute.) In the design, wallets find their notes through memos, and [a wallet that scans the chain](../systems/recursive-pruned-ledger.md) checks the proof of work but not the block proofs. So the theorem covers none of the design's wallets.

Theorem 1 of [the end-to-end analysis of the recursive design](../systems/recursive-design-end-to-end.md) goes further, for a classical attacker and a changed game that counts the versions of a released plan at any epoch and fee. In place of (X) or (Y) it assumes the design's own extractor for a uniform $\tau$, correct circuits, collision resistance, unforgeable signatures and honest owners of transparent inputs. Given Theorem 14 of [the page on memo privacy](../systems/recursive-pruned-ledger-privacy.md), it also reaches model wallets with memos, for one signing mode, one host and no cache. Both are written out in [the privacy and liveness proofs](recursive-privacy-liveness.md).

## 10. Time and faults

**Time.** Theorem 9 covers the number of attempts, the stops and the grinding. It does not cover the time taken to generate the witness, lookups indexed by secret bytes, or the number of steps. That number reflects the signing threshold, the cache's age and the payment's inputs, so a host needs to release after a delay that does not depend on its work. What a prover reports besides its object, such as the elapsed time or the reason for a refusal, must stay on the host.

**Stored work.** A prover might keep the work of checking a proof until it folds that proof. A caller who shares the process could then have work stored for several copies, and afterward learn by timing which copy's work has gone. That names the copy that was folded, whatever the delay. So a process that keeps such work must serve only one trust domain. [The prototype's `step`](../../code/shared/recursive-proof/prover/src/node.rs) starts each attempt and each Check afresh, and [the specification](../systems/recursive-design-specification.md) asks for one trust domain in any case.

**Faults and memory.** If the strings and the input repeat, a fault after $mk_i$ is derived can make our prover use the same masks under new challenges, as in the attacks of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) on deterministic signatures. The prover's check of its own proof misses a fault in an unopened column. The sum of the two messages of round N1 is then free of pads, and tests a guess of the table, as [the supplement](proof-cycle-node-completeness.md) shows by a run. The prototype also does not wipe its masks from memory.

## 11. Tests, Lean and related work

**Tests.** The proof of Theorem 6 names five sets of masks that steer the view, which suggests a direct test. Fix the challenges, draw a uniform target for the view's 50,727 free words, solve for the masks, and run the prover. [With its challenges wired in](../../code/zero-knowledge/proof-cycle-node-hiding/prototype/), the prototype hit the target and had its proof accepted in all 300 runs. These runs covered all twelve masked ids, and 60 of them took the trapdoor branch. Its stops agree with Section 3, and replaying its strings gives the repeats that Theorem 11 predicts. [The supplement](proof-cycle-node-completeness.md) has the details, and the tests of (Z), (S) and (C).

[A toy version](../../code/zero-knowledge/proof-cycle-node-hiding/masked_view.cc) with 8-bit words, written from the text of Section 3, computes the view's distribution exactly. At every good set of challenges tried, two satisfying tables give the same distribution, of the dimension that Theorem 6 predicts. The distributions differ when two elements share a pad, when one of $\lambda_1,\lambda_2,\lambda_3$ is zero, when a table is invalid, or when a mask is dropped and no other can stand in for it.

**Lean.** [The Lean development](../../lean/zero-knowledge/proof-cycle-node-hiding) defines the protocol of Section 3 up to $f_1$ and the opened columns. It treats the tail, the hashes, the proof's encoding, the functions that expand the seed, $V^{\circ}$ and the apps as arbitrary functions. For classical attackers it proves results 1 to 6, Proposition 7(a), results 8 to 10, Theorem 11(a) to (c), and Theorem 12 for true randomness. Assumptions (Z), (S) and (C) enter there as hypotheses about an abstract registry. The registry is proved to take the prototype's slots, layout of $\mathsf{M}$ and order of claims; only toy circuits are shown to satisfy the hypotheses in this form.

For circuit files, [a mechanical check](../../lean/zero-knowledge/proof-cycle-node-hiding/circuit-files/) replaces (Z), (S) and the first half of (C), with the Check and the apps of the soundness theorems. In the real layout, it is proved to give Lemma 8, Theorem 9, Corollary 10, the bounds of Theorem 11, Theorem 12(b), the seeded form of Theorem 12(c) and the variant of Theorem 13 below. The last two count the probability that the check fails at a drawn $\tau$ among their failure terms. As a compiled program the check accepts the prototype's twelve masked circuits, also at one planted $\tau$. A step of each has a valid input, and its table agrees with Lean's on all the words outside the fold and the header. The theorems assume that provers fill this table and compute their messages as stated.

Assumption (D) is built into the game, with its clauses about the branch secret as hypotheses, except that the check shows the fold to ignore the secret. Reductions are explicit but have no running times, and nothing shows their advantages to be small.

The rest is checked in part, or in another form. Proposition 7(b) uses a simple model of T5. Theorem 11(d) takes the classes of alike and equal steps as given and unmasked steps as unsalted. There is a form of Theorem 12(c) for seeded randomness. Theorem 13 is proved in a variant, under each of its two assumptions. In place of (M1) to (M3), it proves the Lean form of the model's bound directly, for a game extended by splices and mints, and in place of $\mathcal{E}$ it takes hash calls as handed over. The folder's README gives the theorems' names.

**Related work.** The masks come from a long line of work. [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608) hide a combination of rows behind a random row, [Xie et al.](https://eprint.iacr.org/2019/317) mask sumcheck with a small polynomial, and [Frigo and shelat](https://eprint.iacr.org/2024/2010) send its messages under committed one-time pads, as we do. [Diamond](https://eprint.iacr.org/2025/1015) gives a zero-knowledge polynomial commitment over binary fields, and [Chiesa, Fenzi and Weissenberg](https://eprint.iacr.org/2026/391) give zero-knowledge proximity tests for interleaved codes.

That hiding the last step suffices is also how [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) and [Bünz et al.](https://eprint.iacr.org/2020/1618) get zero-knowledge proof-carrying data from accumulation. [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/538) accumulate claims about circuits' matrices, as our fold does. [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) study non-interactive provers whose randomness can be reset, in whole or in part, which is the threat of Section 7. Their defense also derives the randomness with a PRF. The coset leaf is a form of the [Halevi–Micali](https://doi.org/10.1007/3-540-68697-5_16) commitment (Definition 18 of [Unruh](https://eprint.iacr.org/2015/361)), with one key for all leaves. [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/506) already derive proofs by proving again, to a bounded depth that the proof shows. Section 8 of [unlinkable re-proofs](unlinkable-reproofs.md) traces both, and the earlier results that witness indistinguishability survives Fiat–Shamir. For Section 9, [Abdolmaleki, Campanelli, Dao and Khoshakhlagh](https://eprint.iacr.org/2025/2037) treat extraction beside simulated proofs under recursion, and Theorem 5.2 of [Arte and Bellare](https://eprint.iacr.org/2020/629) is a general statement that efficiently testable properties survive a change of reference string.
