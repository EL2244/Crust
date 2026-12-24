# Three proofs with one challenge and an oracle-free check

In [Tachyon](../../01-tachyon.md), each wallet proves its own payment, and an *aggregator* replaces the many wallet proofs by one *block proof*. With hashes, the usual way to do this is to prove that each wallet proof verifies. But that verifier derives its challenges by Fiat–Shamir, so the aggregator's circuit has to compute the very hash that we wanted to model as a random oracle. Security then rests on [a heuristic](../../07-recursion.md).

[One way around this](../recursion/native-challenge-aggregation.md) is to keep a digest of each prover message on chain. Validators hash the digests to get the challenges, outside any circuit, and the aggregator proves only the rest of the check, which queries no oracle. The price is a digest for every challenge of every wallet proof. So we look here for wallet proofs that need just one challenge. A single digest stays on chain, and the rest of the proof, its *body*, goes to the aggregator.

The difficulty is that short proofs lean on their rounds. One challenge combines the constraints, the next picks a point at which to test them, and others check that the commitments are well formed. The prover must answer each before it sees the next. Our prover sees everything at once, and we give three ways to keep it honest.

**Lanes** (Sections B and C). The prover commits to its witness under a lattice key. In the security proof we swap this for a *planted* key, which looks the same but has a trapdoor that decrypts the commitments. The random weights that combine the constraints are hidden in that key too, so they need no round of their own. For almost every planted key, once the weights detect an error in the decrypted witness, few challenges have any accepted response (Theorem B6). At the size compared below, the fraction is less than $2^{-153}$.

From this we bound the probability that a quantum attacker gets a block accepted in which some proof does not decrypt to a witness (Theorem C3). That theorem models the challenge hash as a random oracle, and assumes Module-LWE, LWE and a collapsing hash for the digest. It also needs a non-recursive block proof from which the bodies can be extracted without rewinding. A hash-based proof compiled from an oracle proof with small round errors and an efficient extractor, under a second, independent random oracle, has that property (Lemma C4).

**Scalar folds** (Section D). The prover commits to $K$ columns, and opens several combinations of them with integer coefficients and one with coefficients in a ring. Unless they solve Module-SIS, two accepted responses to challenges that differ in one column then give an exact opening of that column, where lattice proofs often open only a multiple of it. In $K+4$ expected runs of a classical prover, we extract a witness or a Module-SIS solution. The knowledge error is $(K+2)/1019^{14}$, which is below $2^{-133}$ for 74 columns (Theorem D5). This is for the interactive protocol, and we only sketch an argument for the version with a digest.

**The grid** (Section E). The prover encodes its witness as a table of rows and columns that must agree wherever they cross, and the challenge opens about two dozen of each. With no assumption at all, we bound the probability that a fixed table passes without yielding a witness (Theorem E). The bound is between $2^{-128}$ and $2^{-130}$ for the three shapes that we built. A real prover commits to the table with hash trees, and the argument for that version is again a sketch. It also needs the first message to encrypt the witness under a key that the security proof can plant, which would add to the costs below.

All three are zero-knowledge for an honest verifier. The grid's openings are simulated perfectly (Lemma E4). For lanes and scalar folds the errors are $2^{-107}$ and $2^{-122}$, plus Module-LWE terms, if an aborted attempt shows nothing (Theorems B8 and D7). Zero knowledge and simulation soundness of the non-interactive proofs against quantum attackers are open (Section F). So our results do not give privacy against the aggregator, or show that a spending key inside the witness prevents theft.

## What one challenge costs

We built [a wallet and a verifier](../../code/short-proofs/single-challenge-proofs) for each scheme. All three prove the same statement of 74 *hash calls* (BLAKE3 compressions), the hashing of a lean payment with two spends and two outputs. A spend takes one call for its nullifier, one for its address key, two for its note commitment and 32 for its path in a binary tree. An output takes one call. The statement checks neither the balance nor *spend authority*, the owner's approval. [The times](../../code/short-proofs/single-challenge-proofs/time.out) are for one core of an Intel Xeon Platinum 8375C, and the lane wallet's is its median before grinding plus the expected search for a nonce (Section G).

| Per wallet proof | Lanes | Scalar folds | Grid |
| --- | --- | --- | --- |
| What the theorem covers | the proof with its digest, against quantum attackers | the interactive protocol, against classical provers | the test of a fixed table, against any prover |
| Error of the one challenge | $2^{-153.8}$ | $2^{-133.6}$ | $2^{-129.3}$ |
| Digest on chain | 29 bytes | 32 bytes | 32 bytes |
| Upload to the aggregator | 2.99 MB | 2.33 MB | 0.38 MB |
| Wallet's time | 0.51 s | 0.25 s | 0.42 s |
| Validator's time to derive the challenge | 0.38 ms | 0.04 ms | 0.005 ms |
| Time to check a body, outside any circuit | 73 ms | 24 ms | 16 ms |

Only the lane scheme has a theorem behind its digest. That digest has 252 bits, and the wallet searches for a nonce that lets it leave 20 of them unsent. A quantum attacker with $2^{64}$ steps, hash evaluations included, then has probability below $2^{-22}$, under a planted key, of getting a block accepted in which some proof does not decrypt to a witness. For the real key the bound covers only failures that can be recognized efficiently without the trapdoor, and adds the advantage of telling the two keys apart. The bound covers a year of $2^{40.5}$ honest proofs, and allows $2^{26}$ steps for making, aggregating and extracting each. It comes from the extension of Theorem C3 by [the clock test](../quantum-proofs/clock-test.md). It takes the digest's hash to be as strong as a random function, the reduction's quantum RAM to be cheap, the Module-LWE and LWE instances to be as hard as [the core-SVP estimate](../../conventions.md#lattices) suggests, and the block proof of Lemma C4 to have round errors of $2^{-160}$ and 256-bit digests. By Theorem C3 alone, 33 bytes rule out even odds and 35 bytes give $2^{-10}$. Section G has these calculations.

So one challenge leaves a short digest, and the cost shows up elsewhere. [The BLAKE3 wallet proof](blake3-leaf-proof.md), with its many challenges, has 89 kB for up to 1,983 calls, so these uploads are 4 to 34 times as long for a far smaller statement. The [wide prover](wide-aggregation-level.md) computes challenges in its circuit, and so relies on the heuristic. It merges hash-based proofs of full payments in about 10 ms each. Here it takes longer than that just to check a body, and the aggregator has to prove that check. There is also just one level of aggregation: a block proof cannot be merged again, or moved to a newer state of the ledger.

An aggregator that may see the witness needs none of this. The wallet sends the inputs of its 74 calls, under 5 kB, the block proof proves the calls directly, in zero knowledge, and no digest stays on chain. So the uploads and the digest pay only for hiding the witness from the aggregator, and Section F leaves that open for the non-interactive proofs.

## A. The model and two tools

Logarithms are to base 2, except $\ln$, and $\Vert\cdot\Vert$ is the Euclidean norm. For odd $q$, $`[x]_q`$ is the representative of $x$ in $(-q/2,q/2)$, and half-integers are read modulo $q$ through the inverse of 2. Samplers and gates are exact unless a precision is stated. Each scheme has its own symbols.

**One-challenge protocols.** The reference string crs is uniform. The prover sends a first message $m$, receives one public challenge, and sends a response. The verifier's test, Check, reads crs, the statement st, $m$, the challenge and the response, and queries no oracle. The *density* of a set of challenges is its probability over the uniform bits from which the challenge is drawn. An extractor is *straight-line* if it finds the witness without rewinding the prover.

**Hiding part of the statement.** Some fields of a statement may be better kept off the chain, such as the *anchor*, which names the state of the ledger that a payment is proved against. They can be moved from st into $m$. But then the prover picks them, and it could prove a perfectly true statement about a tree of its own making. So Check must also test a predicate $\mathrm{Ok}(\mathrm{pub},\text{moved fields})$, where pub is consensus data that validators supply as part of st. For example, pub may be a Merkle root of the admissible anchors, with the path in $m$. That this root is binding is then a separate assumption. The selectors and switching bits that describe the circuit never move.

Ok does not read the challenge, so it only shrinks the accepted set, and every bound below holds as stated for each pair $(\mathrm{st},m)$. The block proof must prove Ok too. The aggregator sees the moved fields, and the simulator takes them as input.

**Special honest-verifier zero knowledge.** A public test on the challenge alone says which challenges are *answerable*, and an honest prover responds only to those. An adversary sees crs, and picks a statement, a witness and an answerable challenge. In one world it gets the prover's $m$ and response, or $\bot$ if the prover aborts. In the other it gets the output of a simulator that has no witness. Its advantage is the difference between its probabilities of outputting 1.

**Module-LWE.** Take a ring $R$, a modulus $q$ and distributions $\chi_s,\chi_e$ on $R$. The advantage is that of a quantum machine in telling $(A,sA+\epsilon)$ from $(A,u)$, where $A$ and $u$ are uniform over $R/q$, and the vectors $s$ and $\epsilon$ have independent entries from $\chi_s$ and $\chi_e$. Each use names the rank of $s$ and the number of samples. LWE is the case $R=\mathbb{Z}$.

**Collapsing** is [Unruh's](https://eprint.iacr.org/2015/361) quantum strengthening of collision resistance (Definition 22 there). A machine submits a classical value, and a register that holds a superposition of valid preimages of it. The register is either measured or left alone, and the machine then outputs a bit. The *gap* is the difference between the two probabilities of 1. We write $`\mathrm{cl}_h(t_1,t_2)`$ for a bound on the gap for the hash $h$, for machines that take time $t_1$ up to the submission and $t_2$ after it.

**Gaussians.** For a positive form $\Sigma$ put $`\rho_{\Sigma}(y)=\exp(-\pi\,y^{\top}\Sigma^{-1}y)`$. When $\Sigma=s^2I$ we write $\rho_s$ and call $s$ the *width*. Applied to a set, $\rho$ is the sum over its points. The distribution $`D_{S,\Sigma,\mu}`$ on a lattice coset $S$ gives $y$ the weight $`\rho_{\Sigma}(y-\mu)`$, and we omit $\mu$ when it is 0. The first lemma collects the standard facts that we need about Gaussian sums.

**Lemma A1 (Gaussian sums).** Let $L\subset\mathbb{R}^N$ be a lattice with dual $`L^{*}`$ and covolume $`\mathrm{vol}\,L`$, and let $c\in\mathbb{R}^N$.

- (a) $`\rho_{\Sigma}(L+c)\le\rho_{\Sigma}(L)=\sqrt{\det\Sigma}\,\rho_{\Sigma^{-1}}(L^{*})/\mathrm{vol}\,L`$.
- (b) If $\Sigma\ge\eta^2I$ and $`\rho_{1/\eta}(L^{*}\setminus 0)\le\epsilon`$, then $`\rho_{\Sigma}(L+c)`$ lies in $`[1-\epsilon,1+\epsilon]\sqrt{\det\Sigma}/\mathrm{vol}\,L`$.
- (c) If the shortest nonzero vector of $L$ is longer than $\sqrt{N}/2$, then $\rho_1(L)\le 1/(1-C_0^N)$, where $`C_0=\frac{1}{2}\sqrt{2\pi}\,\exp(\frac{1}{2}-\frac{\pi}{4})<0.943`$.
- (d) If two distributions have weights $f(y)$ and $f(y)\theta(y)$, with $\theta\in[1-\epsilon,1+\epsilon]$, their statistical distance is at most $2\epsilon$.

*Proof.* Parts (a) and (b) follow from Poisson summation:

```math
\rho_{\Sigma}(L+c)=\frac{\sqrt{\det\Sigma}}{\mathrm{vol}\,L}\sum_{w\in L^{*}}\rho_{\Sigma^{-1}}(w)\exp(2\pi i\langle w,c\rangle).
```

Part (c) is [Banaszczyk](https://doi.org/10.1007/BF01445125)'s argument. By (a), $\rho_t(L)\le t^N\rho_1(L)$ for $t\ge 1$. Each nonzero $y\in L$ has $\rho_1(y)\le\rho_t(y)\exp(-\pi(1-t^{-2})N/4)$. With $t^2=\pi/2$ this gives $\rho_1(L)-1\le C_0^N\rho_1(L)$. For (d), the ratio of the two probabilities is everywhere at least $(1-\epsilon)/(1+\epsilon)\ge 1-2\epsilon$. ∎

The second lemma is a tail bound due to [Hsu, Kakade and Zhang](https://arxiv.org/abs/1110.2842). We use it to show that a trapdoor is short. An integer is *ternary* here if it is 0 with probability 1/2, and otherwise a uniform sign.

**Lemma A2 (tail of a quadratic form).** Let the random vector $x$ satisfy $\mathbb{E}\exp\langle\theta,x\rangle\le\exp(\Vert\theta\Vert^2/4)$ for all $\theta$, and let $M^{\top}M$ have eigenvalues $\sigma_j$. Then for $u>0$,

```math
\Pr\Big[\Vert Mx\Vert^2>\frac{1}{2}\sum\sigma_j+\sqrt{u\sum\sigma_j^2}+u\max\sigma_j\Big]\le\exp(-u).
```

The hypothesis holds if the entries of $x$ are independent, and each is either ternary or $j/\Delta$ for an integer $j$ drawn with weight $\exp(-j^2/\Delta^2)$.

*Proof.* With a standard normal vector $\mathsf{g}$,

```math
\mathbb{E}\exp(\lambda\Vert Mx\Vert^2)=\mathbb{E}\exp\langle\sqrt{2\lambda}M^{\top}\mathsf{g},x\rangle\le\prod(1-\lambda\sigma_j)^{-1/2}.
```

Put $c=\max\sigma_j$, $a=\sqrt{\sum\sigma_j^2/(4u)}$ and $\lambda=1/(a+c)$, and use $-\frac{1}{2}\ln(1-y)\le y/2+y^2/(4(1-y))$. The second terms sum to at most $\lambda au$, so Markov's inequality at an excess of $2au+cu$ gives $\exp(-u)$. As for the hypothesis, a ternary entry is a sum of two independent terms $\pm 1/2$, and $\cosh y\le\exp(y^2/2)$. For the other distribution, complete the square and use Lemma A1(a). ∎

## B. The lane scheme

A payment's circuit is mostly one small circuit run many times, here the BLAKE3 compression function. Lay the $k$ runs side by side and call them *lanes*. Give lane $j$ a point $\alpha_j$ in a field $F$ of $2^e$ elements. For each wire $p$ of the small circuit, take a polynomial $w_p$ whose value at $\alpha_j$ is the bit on that wire in lane $j$.

Now consider one gate, which says that wire 3 is the AND of wires 1 and 2. It holds in every lane exactly when

```math
w_1w_2-w_3=ZQ,\qquad Z=\prod_j(X-\alpha_j),
```

for some polynomial $Q$, the *quotient*. Once the prover is bound to the $w_p$ and to $Q$, the verifier can test this identity at one random point $x$. And $w_p(x)$ is the same linear combination of the lanes for every wire $p$. So a prover that commits linearly to each lane can reveal all the wires at $x$ by opening a combination of its commitments. [Baum et al.](https://eprint.iacr.org/2018/560) use interpolation of this kind in a lattice argument of square-root size, with nine moves. We want three moves, and two things stand in the way.

The first is that the commitments may be malformed, and we have no round in which to prove otherwise. This is where the planted key comes in. Under it, each commitment to a lane is a Module-LWE ciphertext, so the trapdoor decrypts any first message to some table of bits. But a cheating prover can send ciphertexts so noisy that the decryption of a sum is not the sum of the decryptions.

We catch this while evaluating at $x$. Lattice commitments can be combined only with small coefficients, so we split each coefficient in $F$ into its $e$ bits and ask for $e$ combinations. The challenge represents each bit by a *random* small integer of that parity, such as $+1$ or $-1$ for the bit 1. An honest prover does not care which it gets. But the two choices differ by twice a ciphertext, so a prover that can answer both has little freedom in its noise. Lemma B3 shows that, on all but a tiny fraction of the challenges, a prover either fails or is held to the table that the trapdoor decrypts.

The second obstacle is that every constraint has its own quotient. Usually the verifier would send random weights first, and the prover would commit only to the weighted sum of the quotients. That spends a challenge. Instead, our prover commits to all the quotients, under a second key that compresses them. We plant the weights in that key, in such a way that the trapdoor decrypts the weighted sum. The prover cannot see the weights, so they serve as well as weights chosen after it commits. The verifier cannot see them either, and does not need to. It tests each constraint separately, and then every weighted sum holds too.

The scheme thus has two halves. The *wire commitments* hold the lanes, and are combined with small integers. The *ring commitments* hold the quotients, and are combined with small elements of a ring whose residues modulo 2 form $F$. Where the halves share a letter, the ring half's carries a prime.

Planted keys exist only in the security proof. The real key is uniform, and in practice it would be expanded from a public seed, so that nobody holds a trapdoor. That matters, because whoever could substitute a planted key could read the witness in every body. Our theorems take the key as uniform, and covering the expansion would take one more programmable quantum oracle, which the block proof does not evaluate. If the seed is fixed independently of that oracle, the reduction writes the key into the answers that the seed names before the run starts, and loses nothing.

### B.1 Parameters and relation

**The ring and the field.** Let $\ell=163$ and $e=\ell-1$. The number 2 has order $e$ modulo $\ell$, so it stays prime in the cyclotomic ring $`O=\mathbb{Z}[\zeta_{\ell}]`$, and $F=O/2O$ is a field of $2^e$ elements. A bar denotes reduction modulo 2. Fix a basis $b_1,\ldots,b_e$ of $F$ over $`\mathbb{F}_2`$. [A script](../../code/short-proofs/single-challenge-proofs/counts/lemma_constants.py) evaluates the constants that appear in the proofs of Lemmas B2 to B5.

We measure an element of $`K=\mathbb{Q}(\zeta_{\ell})`$ through the $e$ complex embeddings $\sigma$, in two ways:

```math
|y|^2=\frac{1}{e}\sum_{\sigma}|\sigma y|^2,\qquad\mathrm{op}(y)=\max_{\sigma}|\sigma y|.
```

For a vector, $|y|^2$ is the sum over its entries. Then $|ay|\le\mathrm{op}(a)|y|$. The inequality of means gives $|y|\ge|N(y)|^{1/e}$, where $N(\cdot)$ is the algebraic norm. So for a positive integer $q'$, an element of $q'O$ with $`|y|<q'`$ must be zero.

The prover samples in the slightly larger ring $\hat{O}=\mathbb{Z}[Y]/(Y^{\ell}-1)=\mathbb{Z}^{\ell}$, which maps onto $O$. Modulo 2 it has one bit more than $F$: we have $`\hat{O}/2=F\times\mathbb{F}_2`$, where the second factor is the value at $Y=1$. To keep that bit from leaking anything, the prover always makes it 0. The *even class* of $u\in F$ is the coset of $2\hat{O}$ with image $(u,0)$.

**The lanes.** There are $k\ge 7$ lanes, and gates have degree at most $D$, where $D\ge 2$. A further parameter $k'$, with $`1\le k'<k`$ and $k'\le 140$, sets the length of the pieces into which we will cut the quotients. Take $\omega\in F$ of order at least $k$, and put $\alpha_j=\omega^j$ for $1\le j\le k$, so that multiplying by $\omega$ steps to the next lane. Let $Z=\prod(X-\alpha_j)$, and let $L_j$ be the Lagrange basis for the $\alpha_j$.

**The relation.** The prover holds a table of bits $W_j[p]$, for lanes $j\le k$ and *positions* $p\le H$, one position for each wire. The statement gives public bits for each lane, which enter the protocol as their interpolating polynomials. Check rejects a statement whose public values are not bits.

The *layout* lists the constraints. It is fixed with the key and named in the context string ctx of Section C, so the prover chooses no part of it. Each constraint $t$ packs $e$ equations on bits into one equation in $F$, and has a *defect* $\delta_t(j)\in F$ on each lane. There are two kinds.

- A *gate constraint* holds within each lane. It is $`G_t=\sum_ab_aG_{t,a}`$, where each $`G_{t,a}`$ is a polynomial over $`\mathbb{F}_2`$ of total degree at most $D$ in the wires and public bits. Its defect is $\delta_t(j)=G_t(W_j)$.
- A *glue constraint* passes values from one lane to the next. It has $`\mathrm{in}_t=\sum_ab_aW[p_{t,a}]`$ and $`\mathrm{out}_t=\sum_ab_a\,\mathrm{out}_{t,a}`$, where each $`\mathrm{out}_{t,a}`$ is a polynomial over $`\mathbb{F}_2`$ of degree at most 2 in the wires and public bits. It belongs to one *family* $f$, and the layout gives each family one list of selector bits $`\mathrm{sel}_{f,j}`$, with $`\mathrm{sel}_{f,k}=0`$, that says after which lanes it applies. Its defect is $`\delta_t(j)=\mathrm{sel}_{f,j}(\mathrm{in}_t(W_{j+1})-\mathrm{out}_t(W_j))`$, with $\delta_t(k)=0$.

The table $W$ is a witness if all defects vanish. Since the $b_a$ form a basis and all values are bits, a defect vanishes exactly when its $e$ bit equations hold. To connect distant lanes, we use a position that glue copies to every lane, and two gate equations that the layout turns on with public *switching bits*. We write $`\mathrm{sel}_f`$ for the polynomial that interpolates the selector bits of $f$.

### B.2 The protocol

**Keys.** The moduli $q,q'$ are odd, and $d$ is a power of two. The wire key is a pair $A,B$, uniform over $`\mathbb{Z}_q[X]/(X^d+1)`$ and read as integer matrices of sizes $n\times m_0$ and $H\times m_0$. The ring key is a pair $A',B'$, uniform over $O/q'$, of sizes $n'\times H'$ and $V\times H'$. We write $(A;B)$ for one matrix stacked on the other.

Four scales $`\Delta,\Delta',\Delta_1,\Delta'_1\ge 1`$ let one large prime serve as both moduli, and on a first reading all four can be taken to be 1. Commitments are shortened by *rounding*, a public map on residues that adds an integer error to each coefficient.

**Wire commitments.** For lane $j$, the prover draws three Gaussian vectors: $r\in\mathbb{Z}^{m_0}$ of width $s_0$, $\epsilon\in\mathbb{Z}^n$ of width $\Delta_1s_0$, and $\lambda\in W_j+2\mathbb{Z}^H$ of width $2\Delta_1s_0$. So the lane's bits are the parities of $\lambda$. The commitment $T_j$ is the rounding of

```math
(Ar+\epsilon,\;Br+\lambda/2).
```

The prover also makes $e$ *masks* $`T_a^{*}`$, one for each combination that it will open. A mask is made in the same way, with $s_1$ in place of $s_0$ and with $\lambda$ drawn from all of $\mathbb{Z}^H$. Starred letters belong to masks. The parities of the masks randomize the wire polynomials away from the lanes:

```math
w_p=\sum_jW_j[p]L_j+ZY_p\in F[X],\qquad Y_p=\sum_ab_a\bar{\lambda}_a^{*}[p].
```

**Quotients, cut into pieces.** For a gate constraint put $Q_t=G_t(w)/Z$, of degree at most $(D-1)k$. For a glue constraint put $`J_t=\mathrm{in}_t(w)`$, of degree at most $k$. The prover cuts each of these polynomials into pieces of degree at most $k'$. The verifier will see the value of each piece at $x$, so neighboring pieces share a random term that cancels in the whole. With $k'=2$, for example, a quartic $P$ becomes

```math
P=(P_0+P_1X+\mu X^2)+X^2\big((P_2-\mu)+P_3X+P_4X^2\big).
```

In general, a polynomial $P$ with degree bound $\Delta_P$ has $V_P=\lceil\Delta_P/k'\rceil$ pieces. Piece $v$, for $`0\le v<V_P`$, occupies one of the $H'$ positions of the ring key, which we call $(P,v)$. Draw $`\mu_0,\ldots,\mu_{V_P-2}`$ uniformly in $F$, and put $`\mu_{-1}=0`$ and $`\mu_{V_P-1}=P_{V_Pk'}`$. The entries at position $(P,v)$ are

```math
u_0=P_{vk'}-\mu_{v-1},\qquad u_i=P_{vk'+i}\quad(0<i<k'),\qquad u_{k'}=\mu_v,
```

so that $\sum_vX^{vk'}\sum_iu_i[P,v]X^i=P$. Unused positions hold 0. The vector $u_i\in F^{H'}$ thus collects the $i$-th coefficient of every piece.

A glue constraint looks at the next lane, so the verifier needs $J_t$ at $\omega x$ as well as at $x$. This second value gets a mask of its own. Draw $y''$ uniformly in $F^{H'}$, and for each glue constraint put

```math
J''_t=J_t(\omega X)+Z\sum_v(\omega X)^{vk'}y''[J_t,v],\qquad Q_t=\mathrm{sel}_f\cdot(J''_t-\mathrm{out}_t(w))/Z.
```

The polynomial $`J''_t`$ has degree below $2k$. The quotient $Q_t$ has degree bound $2k$, and is cut into pieces like the others.

**Ring commitments.** The prover lifts each $u_i$ to a Gaussian vector $U_i\in\hat{O}^{H'}$ in its even class, with width $`2s'_0`$ on the coefficients. It also draws two masks: $U'$ in the even class of 0, with width $2s'$, and $U''$ in the even class of $y''$, with width $2s''$. For each of these vectors $U$ it rounds $(A';B')U+\text{noise}$ in $O/q'$, where the noise in $\hat{O}^{n'+V}$ has width $`\Delta'_1s'_0`$, $`\Delta'_1s'`$ or $`\Delta'_1s''`$ respectively. The results are $`T'_0,\ldots,T'_{k'}`$, $`T'_{*}`$ and $`T''_{*}`$.

The first message $m$ lists the rounded commitments of both halves.

**The challenge** is a point $x$, together with small lifts of the coefficients that evaluate the commitments there. Its parts are drawn from independent bits.

- (i) The point $x$ is uniform in $F$. Check rejects if $xZ(x)=0$.
- (ii) An $e\times k$ integer matrix $C$ evaluates the wires. Take uniform signs $`\varepsilon_{aj},\varsigma_{aj}`$. Then $`C_{aj}=\varepsilon_{aj}`$ if coordinate $a$ of $L_j(x)/Z(x)$ is 1, and $`C_{aj}=\varsigma_{aj}+\varepsilon_{aj}`$ if it is 0.
- (iii) Elements $c_i\in O$ with $`\bar{c}_i=x^i/Z(x)`$, for $0\le i\le k'$, evaluate the pieces at $x$. We write $c_i=2\chi_i$, where $\chi_i$ is half-integral. It ranges over a coset of $O$ in $\frac{1}{2}O$, on which its *ideal distribution* has weight $\exp(-\pi|\chi|^2/s^2)$. From here on $s=\sqrt{e}$. The sampler gives each value at most $1+2^{-20}$ times its ideal probability, and may fail. Check rejects if it fails, or if some $\mathrm{op}(\chi_i)$ exceeds $\tau_0=3.6e/\sqrt{2\pi}$.
- (iv) Elements $`c''_i\in\hat{O}`$ evaluate the pieces at $\omega x$. Each is the fixed lift of $(\omega x)^i/Z(x)$ that has at most $\ell/2$ nonzero coefficients, alternately 1 and $-1$. It exists because the two lifts with coefficients 0 and 1 are complementary.

Where $c_i$ acts on $\hat{O}$, we lift it so that $|c_i(1)|\le\ell/2$, by adding a multiple of $\sum Y^i$.

To sample $\chi_i$, draw $y$ from the corresponding coset of $\mathbb{Z}^{\ell}$ with weight $\exp(-\pi\ell\Vert y\Vert^2/e^2)$. Its image $\chi$ has $`|\chi|^2=(\ell/e)\Vert y_{\perp}\Vert^2`$, where $`y_{\perp}`$ is the part of $y$ orthogonal to the all-ones vector. So $\chi$ appears with its ideal weight times $`f=\sum_{n\in\mathbb{Z}}\exp(-\pi\ell^2(n+y(1)/\ell)^2/e^2)`$, a function of $\chi$ that varies by a factor below 1.2. Accept with probability $(\min f)/f$, and fail after a fixed number of tries.

**The response** opens the masked combinations:

```math
z_a=r_a^{*}+\sum_jC_{aj}r_j,\qquad z'=U'+\sum_ic_iU_i,\qquad z''=U''+\sum_ic''_iU_i,
```

with $z'$ and $z''$ in $\hat{O}^{H'}$. There is no rejection sampling. The prover aborts if its integer values break one of the norm bounds below.

**Check** first tests that these are short openings. It then reads values in $F$ from their parities, and tests the polynomial identities on those values.

- (N1) For each $a$, let $`(\nu_a^0,\nu_a^1)=T_a^{*}+\sum_jC_{aj}T_j-(A;B)z_a`$, with $\nu_a^0$ centered, and let $`t_a=[2\nu_a^1]_q`$. Require $\Vert(\Delta z_a,\nu_a^0)\Vert\le\beta_0$, and $|t_a[p]|\le\beta_1$ for every $p$.
- (N2) Read $z'$ in $O$, and let $`(\nu'_A,\nu'_B)`$ be a representative over $O$ of $`T'_{*}+\sum c_iT'_i-(A';B')z'`$, fixed by a public rule or a hint. Require that $`|(\Delta'z',\nu'_A)|\le\beta'_0`$, and that every entry of $`\nu'_B`$ has $`|\cdot|\le\beta'_1`$. Require the same of $`T''_{*}`$, $c''$ and $z''$.
- (P) Read the values $`\hat{w}_p=Z(x)\sum_ab_a\bar{t}_a[p]`$ of the wires, $\hat{P}=Z(x)\sum_vx^{vk'}\bar{z}'[P,v]$ of each cut polynomial, and $`\hat{J}''_t=Z(x)\sum_v(\omega x)^{vk'}\bar{z}''[J_t,v]`$. Evaluate the public polynomials at $x$. For a gate constraint, require $`G_t(\hat{w})=Z(x)\hat{Q}_t`$. For a glue constraint, require $`\hat{J}_t=\mathrm{in}_t(\hat{w})`$ and $`\mathrm{sel}_f(x)(\hat{J}''_t-\mathrm{out}_t(\hat{w}))=Z(x)\hat{Q}_t`$.

In the upload, the mask commitments travel as short hints from which the verifier rebuilds them. That is only an encoding of $m$.

**Lemma B1 (completeness).** Let $`\beta_0,\beta_1<q/2`$, and let (N2) use the prover's integer representative. If $W$ is a witness, all the $Q_t$ are polynomials, and Check accepts whenever the challenge passes its tests and the prover does not abort.

*Proof.* At $X=\alpha_j$, the value of $w$ is $W_j$, and for $`j<k`$ that of $`J''_t`$ is $`\mathrm{in}_t(W_{j+1})`$. So at the lanes, the numerators of the $Q_t$ equal the defects, which vanish. The integer vector $t_a$ is $`\lambda_a^{*}+\sum C_{aj}\lambda_j`$ plus twice a rounding error. Since $`\sum_ab_a\bar{C}_{aj}=L_j(x)/Z(x)`$, this gives $`\hat{w}_p=w_p(x)`$. Likewise $\bar{z}'=\sum u_ix^i/Z(x)$ gives $\hat{P}=P(x)$, and $\bar{z}''=y''+\sum u_i(\omega x)^i/Z(x)$ gives $`\hat{J}''_t=J''_t(x)`$. ∎

### B.3 Soundness

The proof moves the key through three *modes*. In mode 0 it is uniform, as in real use.

In mode 1 the wire key is planted: $B=SA+E$ over the ring, where $S$ has ternary coefficients and those of $E/\Delta$ have the Gaussian distribution of Lemma A2. The *phase* of a wire commitment $T=(T^A,T^B)$ is

```math
\phi=[2(T^B-ST^A)]_q.
```

For an honest commitment, this is $\lambda$ plus twice a small error, so its parities are the lane's bits. The extractor $\mathrm{Ext}(S,m)$ reads every first message in this way, honest or not, and outputs the table $`W_j=\bar{\phi}_j`$.

In mode 2 the ring key is planted too. Draw a uniform weight $\varrho_t\in F$ for every constraint $t$. Lift it to $`\tilde{\varrho}_t\in O`$ in the power basis, with random signs, so that its coefficients are ternary. Each of the $V$ rows of $B'$ will read one weighted sum of pieces, given by a vector $\tilde{\varrho}^{(\cdot,v)}\in O^{H'}$:

- For $`v<V_Q=\lceil\max(D-1,2)k/k'\rceil`$, row $(0,v)$ reads piece $v$ of the quotients. Its vector has $`\tilde{\varrho}_t`$ at $(Q_t,v)$, for each $t$ that has such a piece, and 0 elsewhere.
- For each family $f$ and $`v<V_J=\lceil k/k'\rceil`$, row $(f,v)$ reads piece $v$ of that family's $J_t$. Its vector has $`\tilde{\varrho}_t`$ at $(J_t,v)$, for each $t$ in $f$, and 0 elsewhere.

The row itself is $S'A'+E'+\tilde{\varrho}^{(\cdot,v)}/2$. The vectors $S'$ and $E'$ are fresh for each row, and their coefficients in the power basis are distributed like those of $S$ and $E$, with $\Delta'$ for $\Delta$. The trapdoor td consists of $S$, $E$, $\tilde{\varrho}$ and each row's $S'$ and $E'$.

We write $\mathrm{False}(\mathrm{td},\mathrm{st},m)$ when the hidden weights detect an error, that is, when the defects of $\mathrm{Ext}(S,m)$ have $\sum_t\varrho_t\delta_t(j)\ne 0$ on some lane $j$. Our aim is to show that few challenges can then be answered.

#### What the trapdoor reads from a response

The norm checks tie a response to the phases, provided that the trapdoor is short. Put $N=n+m_0$ and $N'=n'+H'$, let $`N_{\varrho}`$ be the number of constraints, and set

```math
\Gamma^2=\frac{N}{2}+\sqrt{75N}+75,\qquad{\Gamma'}^2=\frac{\ell}{2}\big(N'+\sqrt{156N'}+78\big),\qquad\Gamma_{\varrho}^2=\frac{\ell}{2}\big(N_{\varrho}+\sqrt{156N_{\varrho}}+78\big).
```

The trapdoor is *good* if every integer row of $(E/\Delta,S)$ has norm at most $\Gamma$, and if every row of $B'$ has $\Vert\sigma(E'/\Delta',S')\Vert\le\Gamma'$ and $`\Vert\sigma\tilde{\varrho}^{(\cdot,v)}\Vert\le\Gamma_{\varrho}`$ at every embedding $\sigma$. A good trapdoor gives one size bound for each half:

```math
\Omega=\beta_1+2\Gamma\beta_0\quad\text{for wires},\qquad\Omega'=2\beta'_1+(2\Gamma'+\Gamma_{\varrho}/\Delta')\beta'_0\quad\text{in the ring}.
```

The next lemma says that an accepted response makes each challenged combination of the phases small, and that its parity agrees with what Check reads.

**Lemma B2 (reading).**

- (a) The trapdoor is good except with probability $`\varepsilon_{\mathrm{key}}=(H/d)\exp(-75)+eV\exp(-78)`$. This is below $2^{-99}$ for $H/d\le 148$ and $V\le 35$.
- (b) Suppose that it is good and (N1) holds. Then for all $a,p$ there is an integer $`\mathsf{v}_a[p]\equiv\phi_a^{*}[p]+\sum_jC_{aj}\phi_j[p]`$ modulo $q$, with $`|\mathsf{v}_a[p]|\le\Omega`$ and $`\bar{\mathsf{v}}_a[p]=\bar{t}_a[p]`$.
- (c) Fix a row of $B'$, and write $\varrho$ for its vector of weights in $F^{H'}$. Let $\varphi_i,\varphi',\varphi''\in O/q'$ be the phases $2(T^B-S'T^A)$ of $`T'_i,T'_{*},T''_{*}`$ on that row. Suppose that the trapdoor is good and (N2) holds. Then there is $\mathsf{v}'\in O$ with $\mathsf{v}'\equiv\varphi'+\sum c_i\varphi_i$ modulo $q'$, $|\mathsf{v}'|\le\Omega'$ and $\bar{\mathsf{v}}'=\varrho\cdot\bar{z}'$. Likewise there is $\mathsf{v}''$ for $\varphi''$, $c''$ and $z''$.

*Proof.* (a) The $d$ integer rows that come from one ring row are signed permutations of each other, so we apply Lemma A2, with $M=I$, only $H/d$ times. For an embedding, the map from $\ell$ coefficients to the real and imaginary parts has orthogonal rows of squared norm $\ell/2$. Dropping a coefficient does not raise the singular values, so $M^{\top}M$ has at most $2N'$ nonzero eigenvalues ($`2N_{\varrho}`$ for the weights), each at most $\ell/2$. There are $e/2$ conjugate pairs of embeddings, and two vectors for each row.

(b) Take $`\mathsf{v}_a=t_a+2(Ez_a-S\nu_a^0)`$ and use Cauchy–Schwarz.

(c) Take $`\mathsf{v}'=2\nu'_B+2(E'\cdot z'-S'\cdot\nu'_A)+\tilde{\varrho}^{(\cdot,v)}\cdot z'`$, with the entry of $`\nu'_B`$ for that row. Then use $`|a\cdot y|\le\max_{\sigma}\Vert\sigma a\Vert\,|y|`$, which is Cauchy–Schwarz at each embedding. ∎

#### The wire half

We would like to conclude that $`\mathsf{v}_a=\phi_a^{*}+\sum_jC_{aj}\phi_j`$ over the integers, and so modulo 2. But we know this only modulo the odd number $q$, and a cheating prover picks its phases freely.

Take one lane and one position, and suppose that the prover makes both phases equal to $1/2$ modulo $q$, a residue of size about $q/2$. For $C=\pm 1$ the combination $\frac{1}{2}+\frac{C}{2}$ is 1 or 0. Both are small, yet they have different parities, though the two values of $C$ stand for the same bit. For even $C$, however, the combination is a half-integer, which is far from small.

This is essentially the only trick. A prover that is to survive the random signs must make *twice* each phase small, which leaves small integers and half-integers. Half-integers then pass only when the bits of the challenge satisfy a parity condition, and taken over all $e$ responses, that condition is a polynomial equation in $x$.

**Lemma B3 (two lifts certify the wires).** Suppose either that $q>4\Omega(1+2k)$, or that $`q\ge 200\,\Omega`$ and $eH\le 2^{22}$. Fix all the phases. Say that a challenge *passes* if $Z(x)\ne 0$ and there are integers $`\mathsf{v}_a[p]`$ with the congruence and the size bound of Lemma B2(b). Then one of the following holds.

1. The passing challenges have density at most $(k+1)2^{-e}$.
2. Outside a set of density $2^{-e}$, every passing challenge has $`Z(x)\sum_ab_a\bar{\mathsf{v}}_a[p]=w_p(x)`$ for all $p$, where $`w_p=\sum_j\bar{\phi}_j[p]L_j+Z\sum_ab_a\bar{\phi}_a^{*}[p]`$.

*Proof.* The integers $`\mathsf{v}_a[p]`$ are unique, since $`2\Omega<q`$. Put $`u_j=[2\phi_j]_q`$ and $`u_a^{*}=[2\phi_a^{*}]_q`$. Given $x$, the rows $C_a$ are independent.

*Step 1: the doubled phases are small.* Suppose that $|u_j[p]|>2\Omega$ for some $j,p$. Flipping $`\varepsilon_{aj}`$ moves the combination by $\pm u_j[p]$. If both signs passed, $u_j[p]$ would be congruent, and hence equal, to a difference of size at most $`2\Omega<q/2`$. So each $a$ passes with probability at most 1/2, and the density is at most $2^{-e}$. We may therefore assume that all $|u_j[p]|\le 2\Omega$.

*Step 2: their combinations do not wrap around $q$.* Call $(a,p)$ a *wrap* if $`|\sum_jC_{aj}u_j[p]|\ge q/2-2\Omega`$. The sum is at most $4k\Omega$, so under the first bound on $q$ there is no wrap. Under the second there is a trade-off: the longer the vector $`u[p]=(u_j[p])_j`$, the likelier a wrap, but the less likely it is that the other responses pass. Put $\gamma=\Vert u[p]\Vert/\Omega$.

To bound the probability of passing, fix $p$, $a$, $x$ and the signs $\varsigma$. Choose an interval $[\tau_1,\tau_2]\subset(0,\pi/4)$ of length at least 0.032. It contains $\theta\Omega$ for some $\theta\in(2\pi/q)\mathbb{Z}$, since these values are at most $2\pi/200$ apart. The combination of the phases, call it $\mathsf{s}$, is congruent to a constant plus $`\sum_j(\varepsilon_{aj}-1)u_j[p]/2`$. Since $|\cos y|\le\exp(-y^2/2)$ for $`|y|<\pi/2`$,

```math
|\mathbb{E}\exp(i\theta\mathsf{s})|\le P,\qquad|\mathbb{E}\exp(2i\theta\mathsf{s})|\le P^4,\qquad\text{where }P=\exp(-\tau_1^2\gamma^2/8).
```

Passing forces $\cos\theta\mathsf{s}\ge\cos\tau_2$. By Markov's inequality for $(1+\cos y)^2=\frac{3}{2}+2\cos y+\frac{1}{2}\cos 2y$, the pair $(a,p)$ passes with probability at most

```math
\pi_{\gamma}=\frac{\frac{3}{2}+2P+\frac{1}{2}P^4}{(1+\cos\tau_2)^2}.
```

The intervals $[0.70,0.74]$, $[0.66,0.70]$, $[0.60,0.64]$, $[0.55,0.59]$ and $[0.58,0.612]$ give 0.749, 0.647, 0.585, 0.542 and 0.495, for $\gamma$ at least 4, 5, 6, 7 and 8. So if some $p$ has $\gamma\ge 8$, the density of passing challenges is below $2^{-e}$, and we are done.

Otherwise we bound the wraps. The sum has at most two independent signs for each $u_j[p]$, so by Hoeffding's inequality $(a,p)$ wraps with probability at most $2\exp(-98^2/(4\gamma^2))$. The other $e-1$ responses pass independently of this. For $\gamma$ in $[0,4]$, $[4,5]$, $[5,6]$, $[6,7]$ or $[7,8]$, take the tail at the upper end and $`\pi_{\gamma}^{e-1}`$ at the lower end, or 1 on the first interval. Multiplied by $2^{22}$ pairs $(a,p)$, the product is at most $2^{-193}$, $2^{-182}$, $2^{-174}$, $2^{-172}$ or $2^{-173}$. So the passing challenges that have a wrap have density at most $2^{-e}$. They are the exceptional set.

*Step 3: there are no half-integers.* Without a wrap, $`2\mathsf{v}_a-\sum_jC_{aj}u_j`$ is smaller than $q/2$ and congruent to $`u_a^{*}`$, so the two are equal. Reduce this equation modulo 2, multiply by $b_aZ(x)$ and sum over $a$. We find that $x$ is a root of

```math
Z\sum_ab_a\bar{u}_a^{*}[p]+\sum_j\bar{u}_j[p]L_j,
```

which is fixed by the phases and has degree at most $k$. If it is nonzero for some $p$, the first case holds. If it is zero for all $p$, then all the $u_j$ and $`u_a^{*}`$ are even, because $Z,L_1,\ldots,L_k$ are independent and so are the $b_a$. Then $u_j/2=\phi_j$ and $`u_a^{*}/2=\phi_a^{*}`$, so $`\mathsf{v}_a=\phi_a^{*}+\sum C_{aj}\phi_j`$ over $\mathbb{Z}$. Reducing modulo 2 again gives the second case. ∎

#### The ring half

Here the prover has more room. Comparing two passing challenges no longer shows that twice each phase is small. It shows only that twice each phase is a *fraction* modulo $q'$, one small element of $O$ divided by another. To see what that is worth, think of integers again. A small coefficient times $1/7$ is small only when the coefficient is divisible by 7, so about one challenge in seven passes. With a fairly large integer in place of $1/7$, only the smaller coefficients pass.

We measure both effects, the denominator and the size, by one number, the *height* of the doubled phases. If it is $2^e$ or more, a challenge passes with probability at most about $25\cdot 2^{-e}$. A height below $2^e$ leaves no room for a factor of 2 in their denominator, because 2 is a prime of norm $2^e$. The doubled phases can then be reduced modulo 2, and that serves us as well as their being small. The phases themselves may still have one factor of 2 in the denominator. That is the trick with half-integers again, and again a polynomial equation in $x$ catches it.

Take an index set $I$, a vector of fractions $\xi\in K^I$, and an $O$-module $\Lambda\subset O^I$ of full rank. The role of the denominator is played by the ideal $\mathfrak{a}$ that annihilates $O^I/\Lambda$. With $\mathsf{b}=\Omega'/s$, the height is

```math
\mathcal{H}=N(\mathfrak{a})\prod_{\sigma}\mathsf{w}_{\sigma},\qquad\mathsf{w}_{\sigma}^2=1+\Vert\sigma\xi\Vert^2/\mathsf{b}^2.
```

Put $N_0=2^e-1$. Part (a) of the next lemma says that a large height rarely passes. Parts (b) and (c) give a common denominator $a$, short when the height is small, that lets us turn congruences into equations.

**Lemma B4 (heights).** Let $|I|\le 141$, and let $`\chi=(\chi_i)_{i\in I}`$ have independent entries with the ideal distribution.

- (a) For every coset of $\Lambda$ and every $y\in K$, the probability that $\chi$ lies in the coset and $|y+\xi\cdot\chi|\le\Omega'$ is at most $25/\min(\mathcal{H},N_0)$. A single $\chi_i$ takes each value with probability below $2^{-490}$.
- (b) Some nonzero $a\in\mathfrak{a}$ has $`|\sigma a|\mathsf{w}_{\sigma}\le\tau`$ for all $\sigma$, where $`\tau=\sqrt{2e/\pi}\,\mathcal{H}^{1/e}`$.
- (c) For such an $a$, and $\gamma_0=2.05\sqrt{e/(2\pi)}$, the probability that $|a\xi\cdot\chi|>\tau\gamma_0\Omega'$ is at most $2^{-175}$.

*Proof.* We need three constants. The discriminant of $O$ is $\pm\ell^{\ell-2}$, so $O$ has covolume $\upsilon^e$ for $|\cdot|$, where $`\upsilon^2=\ell^{(\ell-2)/e}/e<1`$. With $C_0$ from Lemma A1, put $`\eta_0=C_0^e/(1-C_0^e)<2^{-13.9}`$ and $`\kappa=((1+\eta_0)/(1-\eta_0))^{141}<1.019`$.

*One coordinate.* Let $J\ne 0$ be an ideal, and let $`h_{\sigma}\ge s^{-2}`$ be reals that are equal on conjugate embeddings. Put $`\Theta=\sum_{c\in J}\exp(-\pi|\sqrt{h}\,c|^2)`$ and $`\mathsf{n}=N(J)\prod_{\sigma}s\sqrt{h_{\sigma}}\ge 1`$. We claim that

```math
\Theta\le(1+\eta_0)(s/\upsilon)^e/\min(\mathsf{n},N_0).
```

The lattice $\sqrt{h}J$ has covolume $(\upsilon/s)^e\mathsf{n}$. Its dual is $`e\,h^{-1/2}`$ times the conjugate of $J^{-1}O^{\vee}$, where $O^{\vee}$ is the dual of $O$ under the trace. By the inequality of means, nonzero dual vectors have length at least $(s/\upsilon^2)\mathsf{n}^{-1/e}$. If $\mathsf{n}\le N_0$ this exceeds $\sqrt{e}/2$, and Lemma A1(a) and (c) give the claim. If $\mathsf{n}>N_0$, we shrink the lattice until $\mathsf{n}=N_0$, which only raises $\Theta$. In the other direction, for $J=O$ and $h=s^{-2}$, Lemma A1(b) shows that the normalizer of $\chi_i$ is at least $(1-\eta_0)(s/\upsilon)^e>2^{490}$.

(a) On the event in question, $1\le\exp(\pi-\pi|y+\xi\cdot\chi|^2/{\Omega'}^2)$. Completing the square bounds the event's weight by $\exp(\pi)$ times a shifted Gaussian sum over $\Lambda$, whose form at $\sigma$ is the Hermitian matrix $`M_{\sigma}=(\mathrm{Id}+(\sigma\xi)^{*}(\sigma\xi)/\mathsf{b}^2)/s^2`$.

We take this sum one coordinate at a time. Order $I$, and let $J_i$ be the ideal of $i$-th entries of those members of $\Lambda$ whose earlier entries vanish. Eliminating from the last entry, write the form as $`\sum_ih_{i,\sigma}|\sigma c_i+\text{terms in earlier entries}|^2`$. The pivots have $`h_{i,\sigma}\ge s^{-2}`$, since $`M_{\sigma}\ge s^{-2}\mathrm{Id}`$, and $`\prod_is^2h_{i,\sigma}=\mathsf{w}_{\sigma}^2`$. Given the earlier entries, $c_i$ runs over a coset of $J_i$. Now sum from the last entry, each time removing the shift by Lemma A1(a) and applying the claim to $J_i$ and $h_i$. The probability is at most $`\exp(\pi)\kappa/\prod_i\min(\mathsf{n}_i,N_0)`$, and $`\exp(\pi)\kappa<25`$.

Since all $`\mathsf{n}_i\ge 1`$, the product is at least $`\min(\prod\mathsf{n}_i,N_0)`$. If a vector's first $i-1$ entries vanish and we multiply it by an element of $J_i$, then subtracting a member of $\Lambda$ clears entry $i$ too. So $\prod J_i\subset\mathfrak{a}$, and $`\prod\mathsf{n}_i\ge\mathcal{H}`$.

(b) Apply Minkowski's theorem to the product of $e/2$ closed discs of radii $`\tau/\mathsf{w}_{\sigma}`$. It needs $`\tau^e/\prod_{\sigma}\mathsf{w}_{\sigma}\ge(2/\pi)^{e/2}\ell^{(\ell-2)/2}N(\mathfrak{a})`$, which holds because $`\upsilon<1`$.

(c) The map $\chi\mapsto a\xi\cdot\chi$ has real rank at most $e$ and norm at most $\tau\mathsf{b}$. So the event implies $|\Pi\chi|>\gamma_0s$ for a projector $\Pi$ of rank $e$. The form $(\mathrm{Id}-\vartheta\Pi)/s^2$ has an inverse of at least $s^2\mathrm{Id}$, so Lemma A1(a) gives $\mathbb{E}\exp(\pi\vartheta|\Pi\chi|^2/s^2)\le\kappa(1-\vartheta)^{-e/2}$. With $\vartheta=1-2.05^{-2}$, Markov's inequality bounds the probability by $`\kappa(2.05^2\exp(1-2.05^2))^{e/2}<2^{-175}`$. ∎

We can now prove the ring half's counterpart of Lemma B3. It says a little more, since the responses at $x$ and at $\omega x$ turn out to read the same coefficients $`\mathsf{u}_i`$. That is what ties one lane to the next.

**Lemma B5 (one reading for both ring responses).** Let $q'>8\tau_0\Omega'$. Fix $\varphi_i,\varphi',\varphi''$, and give the $\chi_i$ their ideal distribution. Say that a challenge *passes* if it passes the tests in (i) and (iii), and some $\mathsf{v}'\equiv\varphi'+\sum c_i\varphi_i$ has $|\mathsf{v}'|\le\Omega'$. Then one of the following holds.

1. A challenge passes with probability at most $4k2^{-e}+2^{-175}$.
2. There are $`\mathsf{u}_i,\mathsf{y}',\mathsf{y}''\in F`$, fixed by the phases, with two properties. Outside a set of probability $2^{-175}$, every passing challenge has $`\bar{\mathsf{v}}'=\mathsf{y}'+\sum\mathsf{u}_ix^i/Z(x)`$. And whenever $`\mathsf{v}''\equiv\varphi''+\sum c''_i\varphi_i`$ and $|\mathsf{v}''|\le\Omega'$, we have $`\bar{\mathsf{v}}''=\mathsf{y}''+\sum\mathsf{u}_i(\omega x)^i/Z(x)`$.

*Proof.* We use two numerical facts. Since $k\ge 7$, we have $`25/N_0<4k2^{-e}`$. And $\tau_0>\sqrt{2e/\pi}(1+\gamma_0)$, the two sides being about 233 and 116.

*The phases are fractions.* Put $\psi_i=2\varphi_i$, so that $c_i\varphi_i=\chi_i\psi_i$. Suppose that for some $i$, no two passing challenges differ in $\chi_i$ alone. Then passing is no likelier than a single value of $\chi_i$, and the first case holds. Otherwise each $i$ has such a pair. Marking differences with a dot, the pair has $\dot{\chi}\in O\setminus 0$ and $\dot{\chi}\psi_i\equiv\dot{\mathsf{v}}$, with $\mathrm{op}(\dot{\chi})\le 2\tau_0$ and $|\dot{\mathsf{v}}|\le 2\Omega'$. The ratio $\xi_i=\dot{\mathsf{v}}/\dot{\chi}\in K$ is the same for all pairs and all $x$, because the difference of the cross products of two pairs lies in $q'O$ and has size at most $`8\tau_0\Omega'<q'`$.

For an index set $I$, let $\Lambda_I$ be the module of those $c\in O^I$ with $\xi\cdot c\in O$ and $\xi\cdot c\equiv\psi\cdot c$ modulo $q'$, and let $\mathcal{H}(I)$ be the resulting height. The ideal $`\Lambda_{\{i\}}`$ contains $\dot{\chi}$, so it is nonzero. The annihilator for $I$ is the intersection of these ideals. An intersection contains the product, so $`\mathcal{H}(I\cup\{i\})\le\mathcal{H}(I)\mathcal{H}(i)`$. None of this needs $\dot{\chi}$ to be a unit modulo $q'$. There are now three possibilities.

*Some $\mathcal{H}(i)>N_0$.* Fix $x$ and the other entries of $\chi$. The passing values of $\chi_i$ lie in one coset of $`\Lambda_{\{i\}}`$ and share the value of $\mathsf{v}'-\xi_i\chi_i$. Lemma B4(a) gives the first case.

*All $\mathcal{H}(i)\le N_0$, but the total height exceeds $N_0$.* Take the shortest prefix $I$ with $\mathcal{H}(I)>N_0$. Then $\mathcal{H}(I)\le N_0^2$, and so $`\tau<4\sqrt{2e/\pi}`$. Take $a$ from Lemma B4(b), and call a challenge *typical* if it avoids the event of B4(c). Fix $x$ and the entries of $\chi$ outside $I$. For two typical passing challenges, $a\dot{\mathsf{v}}-a\xi\cdot\dot{\chi}$ lies in $q'O$ and has size at most $`2\tau(1+\gamma_0)\Omega'<q'`$, so it is 0. Hence $\dot{\chi}\in\Lambda_I$, and the two share the value of $\mathsf{v}'-\xi\cdot\chi$. Again B4(a) gives the first case.

*The total height is at most $N_0$.* Now $`\tau<2\sqrt{2e/\pi}`$. Take $a$ and the typical challenges for the full index set. If no typical challenge passes, we are done. For those that do, $2a\mathsf{v}'-a\xi\cdot c$ is congruent to $2a\varphi'$ and has size at most $`2\tau(1+\gamma_0)\Omega'<q'/2`$. So

```math
\Upsilon'=2\mathsf{v}'-\xi\cdot c
```

is one and the same element of $K$ for all of them, whatever $x$ is. Since $`N(\mathfrak{a})\le N_0<N(2O)`$, the ideal $\mathfrak{a}$ has a member outside the prime $2O$. So the $\xi_i$ and $\Upsilon'$ can be reduced modulo 2, and $x$ is a root of $`\bar{\Upsilon}'Z+\sum\bar{\xi}_iX^i`$.

We finish as for the wires. If this polynomial is nonzero, at most $k$ values of $x$ remain, and the first case holds. If it is zero, then $\bar{\Upsilon}'$ and all the $`\bar{\xi}_i`$ vanish, because $`k'<k`$. So $\xi_i/2$ and $\Upsilon'/2$ can also be reduced modulo 2, and we call their residues $`\mathsf{u}_i`$ and $\mathsf{y}'$. The first property follows from $\mathsf{v}'=\Upsilon'/2+\sum(\xi_i/2)c_i$.

For the second, $`|c''_i|^2\le\ell^2/(2e)`$. So for every $x$ we have $|a\xi\cdot c''|\le\tau\mathsf{b}\sqrt{(k'+1)\ell^2/(2e)}\le 2\tau\gamma_0\Omega'$, since $k'\le 140$. The same argument then shows that $\Upsilon''=2\mathsf{v}''-\xi\cdot c''$ is fixed, and we take $\mathsf{y}''$ to be the residue of $\Upsilon''/2$. ∎

#### Putting the halves together

With both halves in hand, a prover that passes the norm checks is answering from polynomials that its first message fixed, apart from a few exceptional challenges. What is left is to count roots, which is part (a) of the theorem, and to show that the prover cannot aim at the hidden weights, which is part (b).

**Theorem B6 (soundness of the lane scheme).** Assume the bounds on $q$ and $q'$ of Lemmas B3 and B5.

(a) For every good td and every $(\mathrm{st},m)$ with $\mathrm{False}(\mathrm{td},\mathrm{st},m)$, the challenges that admit an accepted response have density at most

```math
\varepsilon=1.001\big((\max(D+1,4)\,k+1)\,2^{-e}+V2^{-175}\big).
```

(b) Let a machine of time $T$ read crs and output any number of tuples, each a statement, a first message, a challenge and a response. Fix an efficient test for a tuple to be *accepted*, which includes Check and reads no trapdoor. The *named* tuple is the first accepted one for which $\mathrm{Ext}(S,m)$ is not a witness. Suppose that in mode 1 there is one with probability $b_1$. Then in mode 2, the probability that a tuple is named, that it has False and that td is good is at least

```math
b_1-2^{-e}-V\mathrm{Adv}'_{\mathrm{pl}}-\varepsilon_{\mathrm{key}}.
```

(c) The probability of an efficiently decided event that reads no trapdoor changes by at most $`(H/d)\mathrm{Adv}_{\mathrm{pl}}`$ between modes 0 and 1.

Here $`\mathrm{Adv}_{\mathrm{pl}}`$ and $`\mathrm{Adv}'_{\mathrm{pl}}`$ are the Module-LWE advantages for the two planted keys. The first has rank $n/d$ and $m_0/d$ samples, and the second is over $O$, with rank $n'$ and $H'$ samples. Both are taken at time $T$ plus the time to find the named tuple.

*Proof.* (a) Moving to the ideal distribution costs a factor of $`(1+2^{-20})^{141}<1.001`$. By Lemma B2, a challenge with an accepted response passes in the sense of Lemma B3, and in that of Lemma B5 for every row of $B'$. If any of these gives its first case, we are done. Otherwise we discard the exceptional sets, of total probability at most $2^{-e}+V2^{-175}$.

Now $\hat{w}=w(x)$ for the polynomials $w$ of Lemma B3, and $w(\alpha_j)$ is lane $W_j$ of $\mathrm{Ext}(S,m)$. Let $`\mathsf{u}_{i,f,v}`$, $`\mathsf{y}'_{f,v}`$ and $`\mathsf{y}''_{f,v}`$ be the values that Lemma B5 gives for row $(f,v)$, where $f$ is a family or 0. We put the pieces back together:

```math
R_f=\sum_vX^{vk'}\sum_i\mathsf{u}_{i,f,v}X^i,\qquad M'_f=\sum_vX^{vk'}\mathsf{y}'_{f,v},\qquad M''_f=\sum_v(\omega X)^{vk'}\mathsf{y}''_{f,v}.
```

Multiply the equations (P) by the weights $\varrho_t$ and sum them. The equations $`\hat{J}_t=\mathrm{in}_t(\hat{w})`$ of family $f$ show that $x$ is a root of

```math
\Psi_f=R_f+ZM'_f-\sum_{t\in f}\varrho_t\,\mathrm{in}_t(w),
```

and those that contain a quotient show that it is a root of

```math
\Psi_0=\sum_{\mathrm{gates}}\varrho_tG_t(w)+\sum_f\mathrm{sel}_f\cdot\Big(R_f(\omega X)+ZM''_f-\sum_{t\in f}\varrho_t\,\mathrm{out}_t(w)\Big)-Z(R_0+ZM'_0).
```

These polynomials are fixed by $(\mathrm{td},\mathrm{st},m)$. Since $`(V_J-1)k'<k`$, $`(V_Q-1)k'<\max(D-1,2)k`$ and $`k'<k`$, their degrees are at most $\max(D+1,4)k$.

Suppose that they were all zero. Then $`\Psi_f(\alpha_{j+1})=0`$ would give $`R_f(\omega\alpha_j)=\sum_{t\in f}\varrho_t\,\mathrm{in}_t(W_{j+1})`$ for $`j<k`$. With this and $`\mathrm{sel}_{f,k}=0`$, the equation $\Psi_0(\alpha_j)=0$ would read $\sum_t\varrho_t\delta_t(j)=0$ for every $j$, contrary to False. So one of them is nonzero, and $x$ is among its roots.

(b) In mode 1, write each row of $B'$ as a uniform vector plus $\tilde{\varrho}^{(\cdot,v)}/2$. Then $\varrho$ is independent of the run, and so of the named tuple, which has some $\delta_t(j)\ne 0$. So False fails for that tuple with probability at most $2^{-e}$. Deciding whether a tuple is named and has False takes $S$ and $\varrho$, but not $S'$. We can therefore replace the uniform vectors by $S'A'+E'$, one row at a time. Last, subtract the probability in Lemma B2(a).

(c) Replace the $H/d$ ring rows of $B$ one at a time. ∎

For 74 lanes with $D=3$ and $V=12$, the density $\varepsilon$ is about $2^{-153.8}$. One hidden $\varrho$ serves all proofs, since no party reads it. So the bound in (b) pays nothing for guessing which proof or which constraint is false.

Extraction takes place in mode 1. Part (c) carries the conclusion back to the real key for events that can be decided without the trapdoor.

### B.4 Zero knowledge against a fixed challenge

A response $`z_a=r_a^{*}+\sum_jC_{aj}r_j`$ says something about the vectors $r_j$ that hide the lanes. Rejection sampling or enormous masks would remove this leak. Like [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623), we let it happen and show that enough randomness is left. Given the responses, the $r_j$ are still jointly Gaussian, though narrower and off center. If that Gaussian is wide enough in every direction, we can split from it a fresh Module-LWE secret, which makes the commitment look uniform.

How much is left depends on the challenge. Fix $\eta>0$, and put $`\epsilon=\rho_{1/\eta}(\mathbb{Z}\setminus 0)`$. A challenge is *answerable* if it passes Check's tests in (i) and (iii), and two tests on the widths:

```math
\frac{1}{s_0^2}+\frac{\Vert C\Vert_{\mathrm{op}}^2}{s_1^2}\le\frac{1}{4\eta^2},\qquad\frac{1}{(s'_0)^2}+\sum_i\Big|\frac{c_i(\zeta)}{s'}\Big|^2+\sum_i\Big|\frac{c''_i(\zeta)}{s''}\Big|^2\le\frac{1}{4\eta^2}.
```

The second must hold at each of the $\ell$ roots $\zeta$ of $Y^{\ell}-1$. In the next lemma, think of $v$ as the randomness, $y$ as the masks and $M$ as the challenge.

**Lemma B7 (what a response leaves hidden).** Let $M$ be a $\kappa_2\times\kappa_1$ integer matrix, $\Sigma_1$ a positive form, $L\supset\mathbb{Z}^{\kappa_2}$ a lattice and $\Delta_1\ge 1$. For real vectors $c$ and $c_1$, draw $`v\sim D_{c+\mathbb{Z}^{\kappa_1},\Delta_1s_0}`$ and $`y\sim D_{c_1+L,\Delta_1^2\Sigma_1}`$ independently, and put $z=y+Mv$. Suppose that $s_0^{-2}I+M^{\top}\Sigma_1^{-1}M\le I/(4\eta^2)$, and put $\epsilon_1=(1+\epsilon)^{\kappa_1}-1$.

- (a) The distribution of $z$ is within $2\epsilon_1$ of $`D_{c_1+Mc+L,\Delta_1^2(\Sigma_1+s_0^2MM^{\top})}`$.
- (b) That of $(z,v)$ is within $2\epsilon_1$ of that of a pair $(z,v'+v'')$, where $`v'\sim D_{\mathbb{Z}^{\kappa_1},\sqrt{2}\eta\Delta_1}`$ is independent of $(z,v'')$.

*Proof.* Put $\Sigma^{-1}=\Delta_1^{-2}(s_0^{-2}I+M^{\top}\Sigma_1^{-1}M)$. The pair $(z,v)$ runs over a product of two cosets. Completing the square writes its weight as the weight in (a) times $`\rho_{\Sigma}(v-\mu(z))`$, for a center $\mu(z)$. By Lemma A1(b) the sum over $v$ hardly depends on that center, and A1(d) gives (a).

For (b), draw $`v''\sim D_{c+\mathbb{Z}^{\kappa_1},\Sigma_2,\mu(z)}`$ with $\Sigma_2=\Sigma-2\eta^2\Delta_1^2I\ge 2\eta^2\Delta_1^2I$. The weight of $v'+v''=v$ is $`\rho_{\Sigma}(v-\mu(z))`$ times a shifted Gaussian sum over $\mathbb{Z}^{\kappa_1}$, whose inverse form is $I/(2\eta^2\Delta_1^2)+\Sigma_2^{-1}\le I/\eta^2$. Apply Lemma A1(b) and (d) again. ∎

The error grows with the number of Gaussian coefficients to be hidden, which is $N_c=k(n+m_0+H)+(k'+1)\ell(H'+n'+V)$.

**Theorem B8 (zero knowledge of the lane scheme).** Let $`N_c\epsilon<10^{-3}`$. In mode 0, the advantage against special honest-verifier zero knowledge is at most

```math
k\,\mathrm{Adv}_{\mathrm{hd}}+(k'+1)\mathrm{Adv}'_{\mathrm{hd}}+4.01N_c\epsilon.
```

Both Module-LWE advantages are taken at the adversary's time plus that of one proof. The first has rank $m_0/d$ and $(n+H)/d$ samples, with Gaussian coefficients of width $\sqrt{2}\eta$ in the secret and $\sqrt{2}\eta\Delta_1$ in the noise. The second has rank $H'$ and $n'+V$ samples. Its Gaussians are the same, with $`\Delta'_1`$ for $\Delta_1$, but are drawn in $\hat{O}$ and reduced to $O$, as in [Ducas and Durmus](https://eprint.iacr.org/2012/235).

*Proof.* Extend each response by the same combination of the noises and of the vectors $\lambda/2$. An unrounded mask commitment is then the key applied to the extended response, minus the challenged combination of the unrounded $T_j$ or $`T'_i`$. So the first message, the response and the decision to abort are all functions of the extended responses and the unrounded $T_j$ and $`T'_i`$, and it is enough to simulate those. The extended wire responses contain $`\theta_a=\lambda_a^{*}+\sum C_{aj}\lambda_j`$, and so determine $`\hat{w}=Z(x)\sum b_a\bar{\theta}_a=w(x)`$.

*The ring half.* Fix the randomness of the wire half, and the classes of all the vectors $U$ modulo 2. At each position, apply Lemma B7 with $`v=(U_i/2)_i`$, $y=(U'/2,U''/2)$, $L=\mathbb{Z}^{2\ell}$ and scale 1. Apply it also to each position of the noise, with scale $`\Delta'_1`$. The matrix $M$ is made of circulant blocks, which the roots $\zeta$ diagonalize, so an answerable challenge meets the hypothesis.

By (b), each $`T'_i`$ is a Module-LWE sample for the uniform matrix $2(A';B')$, plus a term independent of that sample's secret and noise. We replace these $k'+1$ samples by uniform vectors, in a reduction that knows the witness. By (a), the ring responses now depend on the witness only through the classes of $z'$ and $z''$ in $\hat{O}/2$. The $`\mathbb{F}_2`$ parts of these are 0, since the even classes form an ideal. To see that the parts in $F$ are uniform subject to (P), draw them in this order.

1. For each $J_t$, the map from $`\mu_0,\ldots,\mu_{V_P-2}`$ to the first $V_P-1$ classes of $z'$ is triangular, with diagonal $x^{k'}/Z(x)\ne 0$. So those classes are uniform, and the last is fixed by $`\hat{J}_t=\mathrm{in}_t(\hat{w})`$.
2. The mask $y''$ makes $\bar{z}''$ uniform on the same positions.
3. Now (P) fixes the value of each $Q_t$ at $x$, from $\hat{w}$ and $\bar{z}''$, and the first argument applies to its pieces.
4. The rest of $y''$ makes the rest of $\bar{z}''$ uniform, and $\bar{z}'=0$ on unused positions.

So the ring half can be sampled from $\hat{w}$ and the challenge.

*The wire half.* Apply Lemma B7 with $M=C$ to each coordinate of $r$ and of the noise, taking $L=\mathbb{Z}^e$ and $c=0$. Apply it also to each coordinate of $\lambda/2$, taking $L=\frac{1}{2}\mathbb{Z}^e$ and $c=W[p]/2$. By (b), we can replace $k$ samples for $(A;B)$ by uniform vectors. Since $Mc\in L$, the distribution in (a) does not depend on $W$. Nothing now reads the witness, so this is the simulator. The statistical errors sum to at most $4.01N_c\epsilon$. ∎

### B.5 A variant with half the responses

The wire half needs $e$ responses because an integer modulo 2 carries just one of the $e$ bits of a coefficient in $F$. An Eisenstein integer carries two. Most of Check's work lies in the values $t_a[p]$, each of which it must bound and reduce modulo 2. At 74 lanes the variant halves the integers involved, from 1.33 to 0.66 million, for an upload that is 13% longer (Section G).

The Eisenstein integers are $\Lambda_3=\mathbb{Z}[\varpi]$, where $\varpi^2+\varpi+1=0$, and we measure them by the complex absolute value. Their residues modulo 2 form $`\mathbb{F}_4`$, which lies in $F$ because $e$ is even. The scheme changes as follows.

- **Keys.** Take $A,B$ over $`\mathbb{Z}_q[X]/(X^d-X^{d/2}+1)`$. With $X^{d/2}=-\varpi$, this ring is free over $\Lambda_3/q$, with basis $1,\ldots,X^{d/2-1}$. The Gaussians and norms of the wire half are on $\Lambda_3$, and $`[\cdot]_q`$ is a shortest representative.
- **The table.** It holds *cells* $`W_j[p]\in\mathbb{F}_4`$, for $p\le H/2$. The two bits of a cell $W$ are $y+y^2$ for $y=W$ and $y=\varpi W$. So $D$, which now counts the degree in cells, is twice the degree in bits. Gate constraints are packed as before.
- **The basis.** The masks, $Y_p$, $`\hat{w}_p`$, the challenge's coordinates and the glue constraints use a basis $`b'_1,\ldots,b'_{e/2}`$ of $F$ over $`\mathbb{F}_4`$, so there are $e/2$ responses. Each $`\mathrm{out}_{t,a}`$ has coefficients in $`\mathbb{F}_4`$ and degree at most 2 in the cells.
- **The challenge.** Each coordinate has four equally likely lifts $`C_{aj}`$. Those of 0 are $`\{0,2,2\varpi,2\varpi^2\}`$, and those of $\varpi^i$ are $`\varpi^i\{\pm 1,\pm\sqrt{-3}\}`$.
- **The trapdoor.** With $\lambda_0=1-\varpi$, the extractor reads a phase $\phi$ as $`[\lambda_0\phi]_q`$ modulo 2, divided by $`\bar{\lambda}_0`$. The bound for a good trapdoor becomes $\Gamma^2=N/2+\sqrt{94N}+113$.

**Lemma B9 (the variant).** If $`q>4\sqrt{3}\,\Omega(1+2k)`$, then Lemmas B1 to B3 and Theorems B6 and B8 hold for the variant, with $b'$ in place of $b$, and with the extractor's new reading in place of $\bar{\phi}$ for both lanes and masks.

*Proof.* Lemma B1 and Theorem B6 need no change, since gate values are bits and glue values lie in $`\mathbb{F}_4`$. In Lemma B2, multiplication by $X$ permutes the coefficients in $\Lambda_3$ up to units. The form $|u-v\varpi|^2=u^2+uv+v^2$ has eigenvalues $3/2$ and $1/2$, which gives the new $\Gamma$.

For Lemma B3, two lifts of one coordinate differ by $2\delta$, where $\delta$ is a unit or a unit times $\lambda_0$. If both pass, with values that differ by $\dot{\mathsf{v}}$, then $2\lambda_0\phi_j\equiv(\lambda_0/\delta)\dot{\mathsf{v}}$ has a representative of size at most $2\sqrt{3}\Omega$. So if some $2\lambda_0\phi_j[p]$ has no such representative, at most one lift in four passes in each response, and the density is at most $4^{-e/2}$. Otherwise call the representatives $u_j$. Then $`2\lambda_0\mathsf{v}_a-\sum C_{aj}u_j`$ is congruent to $`2\lambda_0\phi_a^{*}`$ and has size at most $`2\sqrt{3}\Omega(1+2k)<q/2`$, so it is the only representative $`u_a^{*}`$ that small. The last step of the proof of Lemma B3 now applies over $`\mathbb{F}_4`$, with $`u_j/2=[\lambda_0\phi_j]_q`$, because $\lambda_0$ is a unit modulo 2.

In Lemma B7 and Theorem B8, replace $\mathbb{Z}$ by $\Lambda_3$ and transposes by adjoints. The dual of $\Lambda_3$ has the form $\frac{4}{3}(u^2+uv+v^2)$. So its nonzero vectors have a Gaussian weight of about $6\exp(-4\pi\eta^2/3)$, which is less than $\epsilon$ whenever $`\epsilon<10^{-3}`$. ∎

## C. One digest, against quantum attackers

We now replace the verifier by a random oracle. If the oracle read the whole first message, an attacker would simply be searching for one of the few challenges that Theorem B6 leaves it. But validators see only a digest. So the attacker might fix a digest, learn its challenge, and only then look for a first message that suits it.

Classically, we would rewind such an attacker, give it another challenge and collect a collision. A quantum attacker may hold a superposition of first messages, one for each challenge, and never show us two. So we use collapsing instead. Our reduction runs the attacker once forward and once backward, and can tell from this whether the first message was measured in between.

### The format

Consensus fixes a context string ctx. It holds the network, a format identifier, the layout, a digest of crs, and all sizes and bounds. These include the widths in the test for an answerable challenge, and the numbers $g$, $g_h$ and $g_s$ below.

The first message is long, and the aggregator has to prove that it leads to the digest. We shrink it first by two SIS hashes, which are linear maps, and call this the *prehash*. Take a prime $Q$, and add to crs two uniform keys $`B_i\in\mathbb{Z}_Q^{n_i\times M_i}`$. They are drawn over rings $`\mathbb{Z}_Q[X]/(X^d+1)`$, where the degree may be 1. The input $x_1$ is an integer vector that determines $m$, whose longest entries are each split in two. The vector $x_2$ holds digits that recompose to $B_1x_1$ modulo $Q$. An ordinary hash $h$ then gives the digest, of $\sigma_h$ bits:

```math
\mathsf{d}=h(\mathrm{ctx},B_2x_2,\mathrm{salt},\mathrm{nonce}).
```

Check now also requires $`\Vert x_i-x_i^0\Vert\le\beta_{h,i}`$, for fixed centers $x_i^0$ and bounds $`\beta_{h,i}\le Q/8`$. Without the bound on $x_1$, our scheme could be forged. One would fix $B_1x_1$, read the challenge, simulate a proof for it, and solve linear equations to make the first message fit. Our [toy implementation](../../code/short-proofs/single-challenge-proofs/lanes/lanes.py) carries this out.

The challenge comes from a random oracle $G$ with long answers, which no proved relation evaluates. Validators query it at the *point* $y=(\mathrm{ctx},\mathrm{st},\mathsf{d})$. An answer is *valid* if its first $g$ bits are zero, and the rest of it is the challenge. So the prover has to *grind*, that is, to search for a nonce that gives a valid answer.

A proof is *accepted* if the equations that lead from $x_1$ to $\mathsf{d}$ hold, $G(y)$ is valid and Check passes. Only $\mathsf{d}$ stays on chain. The body $(x_1,x_2,\mathrm{salt},\mathrm{nonce},\text{response})$ goes to the aggregator, who proves those equations and Check for the challenges that validators compute outside the circuit. If fields of the statement were moved into $m$, Check includes Ok.

Grinding lets the prover leave some bits unsent. It searches for a digest that also has $g_h$ zero bits, and omits those together with $`g_s<g`$ others. A validator tries the $2^{g_s}$ completions and takes the first that has a valid answer, and the prover grinds on until that one is its own. With $g=12$ and $g_h=g_s=10$, about $2^{22}$ tries save 20 bits. An attacker on this format is an attacker on the full one with $2^{g_s}$ more queries per proof, so we analyze the full one.

**The block proof** is one non-recursive proof, with an oracle $G'$ independent of $G$. Its statement is a list of triples of a statement, a digest and a challenge, and its witness is a list of bodies that meet the equations and Check under crs. It has *extraction error* $\kappa_S$ if a straight-line extractor returns an accepted body for every wallet proof in every accepted block, except with probability $\kappa_S$, whether or not the keys are planted. The extractor is unitary, with its measurements deferred, and the simulation of $G'$ counts in the time $T$ below. The norm bounds in Check are those that this proof enforces. Lemma C4 gives such a proof.

### Running the attacker backward

We gather into one machine $\mathcal{A}$ the attacker, the honest parties, this extractor and the search for the named tuple of Theorem B6(b). One register holds $\mathsf{k}=(\mathrm{crs},\mathrm{td})$, which is sampled classically and used only as a control. The oracle is part of the quantum state: each point has a *cell* that holds its answer, and that starts in the uniform superposition $|+\rangle$.

The machine is a list of unitary steps $`U_0,\ldots,U_{T_0-1}`$, each worth at most one hash call. At most $q_G$ of them, at fixed times, are queries. For a program whose query times depend on its data, every step counts as a query. A query is controlled on the input register and on the value of the cell that it names, and the other steps touch no cell. The final state $\phi$ has the named proof in its output registers. Let $\Pi_y$ be the test that the output names the point $y$, is accepted and has False, and that td is good. Computing this test takes $\tau$ steps, and we put $T=T_0+\tau$.

A reduction keeps the cells in [Zhandry's](https://eprint.iacr.org/2018/276) compressed form, which stores only those that queries have disturbed. It uses quantum RAM, and we charge it $c$ hash calls per step. [The cost of such a step](../quantum-proofs/table-filling-extraction.md#the-cost-of-a-clock-step) is 1 if only hash calls count, 2 to 4 for a RAM program, about 8 for a list of gates if a word of memory is fetched at unit cost, and about $2^9$ if addresses are charged by the bit. We quote $c=1$, 3 and 8. Our tests also measure one cell after each query, with about $2^{18}$ one-qubit gates, and we take the largest value to cover that. An answer can be longer, just over $2^{21}$ bits if our wallet's sampler uses all its tries. So we compress it in pieces of $2^{18}$ bits, and let a query read one piece. Since a piece is in its uniform superposition if and only if nothing is stored for it, a measurement needs those gates at most for the first piece, which holds the $g$ zero bits.

Suppose that the attacker can find a first message for any challenge. When it finishes, its first message is entangled with the cell of $y$. Running it backward undoes the entanglement and restores the cell to its uniform state. But suppose that we measure the first message before turning around. That confines the cell to the few answers that suit this message, and no step can spread it out again, since queries only read it. So on the way back we keep asking whether the cell is uniform.

**Lemma C1 (one rewind).** Let $\mathcal{A}$ satisfy $\Pi_y$ for some $y$ with probability $b'$. Suppose that for each $(\mathsf{k},y,m)$, the valid answers that allow $\Pi_y$ have density at most $\varepsilon$ among all valid answers. Then there is a test that runs $\mathcal{A}$ once and measures $y$ and $\Pi_y$, in time $c(T+\tau)$, and goes on, in time $cT_0$, to output 1 with probability at least $(b')^2/(q_G+1)$. If $x_1$ is also measured at that moment, the test outputs 1 with probability at most $4(q_G+1)\,2^{-g}\varepsilon b'$.

This is the test of Theorem 1(c) of [the page on the clock test](../quantum-proofs/clock-test.md).

*Proof.* On the cell of $y$, let $P=|+\rangle\langle+|$. The test outputs 0 if $\Pi_y$ fails. Otherwise it measures $P$, and then undoes the steps in reverse order, measuring $P$ again after each query that it undoes. It outputs 1 as soon as one of these measurements accepts, and 0 if none does.

We view everything from the end of the run, writing $X^{(t)}$ for the conjugate of an operator $X$ by $`U_{T_0-1}\cdots U_t`$. Let $`t_1<\ldots<t_n`$ be the query times, and put $`t_{n+1}=T_0`$ and $P_j=P^{(t_j)}$. Let $X_j$ be the conjugated projector for "query $j$ names $y$", and $`X_{n+1}`$ that for "the output names $y$". If the vector $u$ enters the test, then measurement $j$ accepts the part $`\mathsf{a}_j`$ and leaves $`\mathsf{r}_j`$, where

```math
\mathsf{r}_{n+2}=u,\qquad\mathsf{a}_j=P_j\mathsf{r}_{j+1},\qquad\mathsf{r}_j=\mathsf{r}_{j+1}-\mathsf{a}_j.
```

So $`u=\sum\mathsf{a}_j+\mathsf{r}_1`$, and the output 1 has weight $`\mathsf{a}=\sum\Vert\mathsf{a}_j\Vert^2=\Vert u\Vert^2-\Vert\mathsf{r}_1\Vert^2`$. A projector that is diagonal on the cell commutes with every step, even if it is controlled on $\mathsf{k}$.

*Without the measurement,* $u=\Pi_y\phi$. The cell began in $|+\rangle$, so $\phi$ lies in the range of $P^{(0)}=P_1$, and is orthogonal to $`\mathsf{r}_1`$. For $j\le n$ we have $`P_{j+1}\mathsf{r}_{j+1}=0`$, and so $`\mathsf{a}_j=(P_j-P_{j+1})\mathsf{r}_{j+1}`$. Only query $j$ separates these two projectors, so their difference, which is self-adjoint, vanishes off $X_j$. Hence $`\mathsf{a}_j=X_j\mathsf{a}_j`$, and this holds for $j=n+1$ too. Therefore

```math
\Vert u\Vert^2=\langle\phi|u\rangle=\sum_j\langle X_j\phi|\mathsf{a}_j\rangle.
```

Now sum over $y$. Since $\sum_y\Vert X_j\phi\Vert^2\le 1$, Cauchy–Schwarz gives $(b')^2\le(q_G+1)\sum_y\mathsf{a}$.

*With the measurement,* let $u$ be a unit vector in which $m$ is fixed, and let $\Xi$ project the cell on the answers that allow $\Pi_y$. These have density at most $2^{-g}\varepsilon$ among all answers. Then $u=\Xi u$ and $\Vert P\Xi\Vert^2\le 2^{-g}\varepsilon$, so $\Vert P_ju\Vert^2\le 2^{-g}\varepsilon$ for every $j$. Thus

```math
\mathsf{a}/2\le 1-\Vert\mathsf{r}_1\Vert\le\sum_j|\langle P_ju|\mathsf{a}_j\rangle|\le\sqrt{(q_G+1)\,2^{-g}\varepsilon\mathsf{a}}.
```

So $\mathsf{a}\le 4(q_G+1)\,2^{-g}\varepsilon$, and the test gets this far with probability $b'$. ∎

### The prehash collapses

If the map from first messages to digests is collapsing, no efficient test should notice that measurement. For $h$ we assume this. For SIS hashes, [Liu and Zhandry](https://eprint.iacr.org/2019/262) derive collapsing properties from LWE, and we need a concrete version.

Multiply each preimage $x$ by the phase $\exp(2\pi i\langle u,x\rangle/Q)$. If $u$ is uniform, this has the same effect as measuring $x$. If $u=B^{\top}s+\epsilon$, the secret contributes the same phase to all preimages, and only the noise disturbs the state. We pay a factor of 4 to cancel almost all of that disturbance.

**Lemma C2 (short preimages collapse).** Let $B$ be uniform in $`\mathbb{Z}_Q^{n\times M}`$, and let the valid inputs be the integer vectors with $\Vert x-x^0\Vert\le\beta$, where $\beta\le Q/8$. Let $\varsigma\ge 1$ satisfy $\exp(-4\pi^2\varsigma^2\beta^2/Q^2)=1/2$. Then the gap for $x\mapsto Bx$ is at most

```math
4\,\mathrm{Adv}+4M\exp(-\pi^2\varsigma^2).
```

Here Adv is the advantage against LWE, or Module-LWE if the key is drawn over a ring, with one uniform secret of dimension $n$, $M$ samples and noise of weight $\exp(-j^2/(2\varsigma^2))$. It is taken at the machine's total time plus $O(M)$ operations.

This is a case of Theorem 3 of [quantum extraction for one lattice fold](../quantum-proofs/quantum-lattice-fold-extraction.md).

*Proof.* Put $y=x-x^0$, $c'=2\pi^2\varsigma^2$ and $\mathsf{g}(y)=\exp(-c'\Vert y\Vert^2/Q^2)$. Then $\mathsf{g}(y+y')\mathsf{g}(y-y')=\mathsf{g}(y)^2\mathsf{g}(y')^2$, and $\mathsf{g}^2\ge 1/2$ on valid inputs. Let $\varrho$ be the submitted state, with blocks $`\varrho_{x,x'}`$, let $\varrho^{\mathrm{m}}$ be its measured form, and let $\mathsf{O}$ be the machine's final $\pm 1$ observable. The gap is half the absolute value of the mean of $`\mathrm{tr}\,\mathsf{O}(\varrho-\varrho^{\mathrm{m}})`$.

The noise will damp each block by about $\mathsf{g}(y-y')$, so the reduction supplies the other factors of the identity. On input $(B,u)$ it does the following.

1. Filter the state with amplitude $\mathsf{f}(y)=1/(2\mathsf{g}(y)^2)$, and output 0 on rejection.
2. Draw a real Gaussian vector $\epsilon'$ of standard deviation $\varsigma$, and measure with the two operators $\cos\vartheta$ and $i\sin\vartheta$, where $\vartheta=2\pi\langle\epsilon',y\rangle/Q$.
3. Apply the phase $\exp(2\pi i\langle u,x\rangle/Q)$.
4. Output the machine's bit plus the outcome of step 2, modulo 2.

These operations are all diagonal. So the probability of 1 is a constant minus $`\frac{1}{2}\mathrm{tr}\,\mathsf{O}\tilde{\varrho}`$, where $`\tilde{\varrho}_{x,x'}=\mathsf{K}(x,x')\varrho_{x,x'}`$. Since $\mathbb{E}\cos(\vartheta+\vartheta')=\mathsf{g}(y+y')$, the factor is

```math
\mathsf{K}=\mathsf{f}(y)\mathsf{f}(y')\,\mathsf{g}(y+y')\,\mathbb{E}_u\exp(2\pi i\langle u,x-x'\rangle/Q).
```

For uniform $u$, only $x=x'$ survives, because valid vectors are distinct modulo $Q$. Then $\tilde{\varrho}=\varrho^{\mathrm{m}}/4$. For $u=B^{\top}s+\epsilon$, the secret drops out because $Bx=Bx'$. With $\mathsf{t}=y/Q$ and $\Theta=\sum_j\exp(-c'j^2)$, Poisson summation in each coordinate gives

```math
\mathsf{K}=\frac{1}{4}\Theta^{-M}\sum_{j\in\mathbb{Z}^M}\exp(-c'\Vert j\Vert^2)\exp(2c'\langle j,\mathsf{t}\rangle)\exp(-2c'\langle j,\mathsf{t}'\rangle).
```

The term $j=0$ gives nearly $\varrho/4$. The coordinates of $\mathsf{t}$ are at most 1/8 in size, so term $j$ of the sum contributes a trace norm of at most $\prod_i\exp(-c'(j_i^2-|j_i|/2))$. Put $\iota=\exp(-\pi^2\varsigma^2)$. Both the total over $j\ne 0$ and $1-\Theta^{-M}$ are at most $\epsilon_M=(1+2.001\iota)^M-1$. So $\mathrm{Adv}\ge(\mathrm{gap}-\epsilon_M)/4$. Finally $\epsilon_M\le 4M\iota$, unless $4M\iota>1$ and there is nothing to prove. For a key over a ring, the transpose is the conjugate transpose, which is uniform too. ∎

### The bound

**Theorem C3 (soundness against quantum attackers).** Take the lane scheme in this format, with the bounds of Theorem B6 or Lemma B9, and a block proof with extraction error $\kappa_S$. Suppose that in mode 1, with probability $b$, an attacker gets a block proof accepted for which extraction fails, or for which some extracted $\mathrm{Ext}(S,m)$ is not a witness. Put

```math
b'=b-\kappa_S-2^{-e}-V\mathrm{Adv}'_{\mathrm{pl}}(cT)-\varepsilon_{\mathrm{key}},\qquad\mathrm{cl}(t_1,t_2)=\mathrm{cl}_h(t_1,t_2)+\sum_{i\le 2}\big(4\mathrm{Adv}_i(t_1+t_2)+4M_i\exp(-\pi^2\varsigma_i^2)\big),
```

where $\varsigma_i$ and $`\mathrm{Adv}_i`$ are those of Lemma C2 for level $i$ of the prehash, with its $O(M_i)$ extra operations. If $b'>0$, then with $t_1=c(T+3\tau)$,

```math
\frac{(b')^2}{q_G+1}-4(q_G+1)\,2^{-g}\varepsilon\,b'\le\mathrm{cl}(t_1,cT).
```

Moreover, let an event imply this failure and be decidable without td, within the time $T$. Then its probability under the uniform crs is at most $`b+(H/d)\mathrm{Adv}_{\mathrm{pl}}(cT)`$.

*Proof.* By Theorem B6(b), some $\Pi_y$ holds in mode 2 with probability at least $b'$, and the left side grows with $b'$ wherever it is positive. Valid answers carry a uniform challenge, so Theorem B6(a) gives the hypothesis of Lemma C1. Measuring $x_1$ therefore lowers the probability that the test outputs 1 by at least the left side.

Now insert that measurement in three stages, from the digest down. First measure the input of $h$, which we compute into a register and then uncompute, in at most $\tau$ steps each way; its image $\mathsf{d}$ is classical. That makes $B_2x_2$ classical, so we can measure $x_2$, and in turn $x_1$. When $\Pi_y$ holds, each register is valid, and when it fails we submit a fixed valid input and output 0. So each stage is one collapsing game, which takes time at most $t_1$ up to the submission and $cT$ after it. Its reduction samples the rest of $\mathsf{k}$ and runs $\mathcal{A}$ once, so the game's key is used once. The second bound of Lemma C1 still holds when the other registers are measured too. The last claim is Theorem B6(c). ∎

That last claim is what the theorem says about the real key. The event might be, for example, that an accepted block contains a statement that can be efficiently recognized as false. No table is a witness for such a statement, whatever the trapdoor decrypts.

Solving the inequality for $b'$ shows the two ways to win:

```math
b'\le 4(q_G+1)^2\,2^{-g}\varepsilon+\sqrt{(q_G+1)\,\mathrm{cl}(t_1,cT)}.
```

The first term has the shape of a Grover search for a lucky challenge. The second sets the length of the digest, which Section G computes. Bounds for random functions give only a heuristic value for $`\mathrm{cl}_h`$, because the block proof evaluates $h$. The number of proofs enters only through $T$ and $q_G$. And since $\mathcal{A}$ runs once, the theorem also holds on average over a keyed $h$, whose key we put into $\mathsf{k}$.

**The extension.** A longer test can be more sensitive, and so allow a shorter digest. Theorem 1(a) of [the page on the clock test](../quantum-proofs/clock-test.md) walks back and forth over the attacker's history for $L\ge 2$ steps. Its test also runs $\mathcal{A}$ once and measures $y$ and $\Pi_y$ before anything else, so it can stand in for Lemma C1, provided that $4000\le q_G\le T$. With the quantities $\Phi$, $\kappa$ and $\vartheta_L$ defined there, taken at success probability $b'$, the same three stages give

```math
b'\Big(\max\Big(1-\frac{\Phi}{4L^2},\frac{\vartheta_L}{\vartheta_L+\Phi}\Big)-\vartheta_L\kappa\varepsilon\Big)\le\mathrm{cl}\big(t_1,c(T+L+\tau)\big).
```

### A block proof

No oracle appears in the relation that the block proof proves, so a hash-based proof will serve if it has a straight-line extractor against quantum attackers, under a random oracle independent of $G$. We use the compiler and the bound of [the page on depth-bounded attackers](../quantum-proofs/depth-bounded-quantum-soundness.md).

**Lemma C4 (a block proof).** Take a public-coin interactive oracle proof for the block proof's relation, whose round errors, in the sense of Section A.1 of that page, are at most $\varepsilon'$ for every crs, with an efficient extractor, whose time counts in the $T$ of Theorem C3. Compile it as in Section A.2 there, with the random oracle $G'$ and digests of $\sigma'$ bits, and put $p'=2^{-\sigma'}$. If all parties together, validators included, make at most $T'$ queries to $G'$, where $T'p'\le 2^{-20}$, it has extraction error

```math
\kappa_S\le 6{T'}^2\varepsilon'+6.02\,{T'}^3p'+2T'p'.
```

*Proof.* Fix $\mathsf{k}$. The game of Section A.3 of that page bounds only the use of $G'$. So the attacker, the honest parties and $G$, which is independent of $G'$, form one attacker in it. The queries with which validators check a block proof are its logged queries, and the accepted block proofs are its records. In $\mathcal{A}$, each logged value is copied to a fresh register, which later steps use only as a control. Validators fill in the challenges from valid answers of $G$, so a witness for a record is a list of accepted bodies. Theorem 1(b) of that page bounds the probability that its extractor fails on some record.

That extractor simulates $G'$ in registers of its own, so it touches no cell of $G$, and it measures the database once, at the end. Computing its output reversibly from the database into fresh registers gives the output the same distribution. The bound holds for each $\mathsf{k}$, and so in every mode. ∎

Blocks differ in size, and each shape of block proof has its own relation and tree of positions. Fix the shapes before $G'$ is drawn, and give them disjoint tags and one digest length, as in Section H of that page. A query then changes the walks of one shape only, so Lemma 5(c) there, and with it Theorem 1(b), holds for all the shapes together. The bound is unchanged, with $\varepsilon'$ the largest round error.

The FRI stack of [our round-by-round theorems](round-knowledge-soundness.md) (Theorem A) is such an oracle proof, for any relation that is written correctly as tables of constraints. The keys and the block's statements, digests and challenges are public columns. The verifier computes their encodings from crs and the statement, so they are honest, as that theorem requires of its key. Drawing field elements and indices from longer bit strings makes them uniform up to a factor that is as close to 1 as we like. A larger extension field and more indices lower the round error. When agreement is asked on more than $(1+\rho)/2$ of the positions, the extractor decodes uniquely, in time quasi-linear in the length of the trace. A circuit checks the norms exactly, so the bounds in Check need no slack.

What remains open is the cost. At 74 lanes, Check bounds 1.3 million integers and reads their parities, multiplies in $F$ as well as modulo $Q$, and hashes. A block proof that is built for this mix should be much faster than a general one. Our tables count neither its bytes on chain nor its check. With unique decoding an index is worth less than one bit, so a round error of $2^{-160}$ takes 176 indices at rate $1/16$, before any grinding. Validators also have work for each wallet proof. They hash and encode its challenge as part of the block's statement, and expanded it has about 20,000 small integers. At the 50,000 proofs per second of Section G, deriving the challenges alone takes 19 cores.

## D. Scalar folds

Our second scheme uses ordinary compressing commitments, and extracts the witness by rewinding. The prover commits to $K$ columns of integers, and reveals *folds*: masked linear combinations of the columns, with coefficients from the challenge. A *scalar* fold has integer coefficients, so it acts on each *cell* of a column separately, and the verifier can evaluate quadratic forms on it. Three ideas make one challenge enough.

**Coprime denominators.** Rewind the prover to a *fork*, two accepted responses whose challenges differ in one column. If that column's coefficient changed by 3, the difference of the folds opens three times its commitment. So we get the column only as a fraction. But suppose that in a second fold the coefficient changed by 5. Unless the prover has solved Module-SIS, the two fractions are equal, and a number that can be written over both 3 and 5 is an integer. Random integers share a factor too often to rely on this. So we add one fold with coefficients in a ring, whose nonzero differences are coprime to *every* small nonzero integer.

**Constraints that cannot cancel.** An integer $x$ has $x(x-1)\ge 0$, so the single equation $\sum x_i(x_i-1)=0$ says that every $x_i$ is a bit, as in [Lyubashevsky, Nguyen and Plançon](https://eprint.iacr.org/2022/284). It needs no random weights, and so no challenge. It does need integers, since the fraction 1/2 would give a negative term.

**Cross terms inside the columns.** On a fold of two columns, a quadratic form takes the value $c_1^2Q(W_1)+2c_1c_2Q(W_1,W_2)+c_2^2Q(W_2)$, and the middle term is in the way. The prover stores $2Q(W_1,W_2)$ in a spare cell of column 2, and 0 in the same cell of column 1. That cell of the fold, times $c_1$, is just what the verifier must subtract. We will arrange that the squares cannot be canceled in the same way.

The results of this section are for the interactive protocol and classical attackers.

### The ring and the relation

Let $p=2p'+1\ge 7$, with both $p$ and $p'$ prime, let $R=\mathbb{Z}[\zeta_p]$ with the power basis, and let $q>p$ be prime. We write elements of $R$ as polynomials in $\zeta_p$. For a vector $x$ over $R$, write $\Vert x\Vert$ for the norm of its coefficients, and $`|x|^2=p^{-1}\sum_{\sigma}\Vert\sigma x\Vert^2`$, summing over the $p-1$ embeddings. Then $|x|\le\Vert x\Vert$ by Parseval's identity, and $|gx|\le\mathrm{op}(g)|x|$, where $`\mathrm{op}(g)=\max_{\sigma}|\sigma g|`$. By the inequality of means, a nonzero element of $qR$ has $|x|\ge q\sqrt{1-1/p}$.

The key is $[A\mid I]$, with $A$ uniform in $R_q^{n\times H}$. A *solution* to Module-SIS is a nonzero $x\in R^{H+n}$ with $[A\mid I]x=0$ modulo $q$ and $|x|\le\varrho$, where $`\varrho<q\sqrt{1-1/p}`$.

The columns share one layout. Column $j$ has *data cells* $w_j\in\mathbb{Z}^{n_d}$, and its *tests* are the entries of $x_j=Uw_j+u_j$. A vector $`J_j\in\{0,1\}^{n_t}`$ has 1 where a test should be a bit, and 0 where it should be zero. We center the tests as $X_j=2x_j-J_j$, so that $X^2-J^2=4x(x-J)$ is zero for a test that holds and positive for one that fails.

Tests get fixed weights, and can be linked between columns.

- Test $\pi$ has a base weight $`\omega_{\pi}\ge 0`$. A *type class* $\tau$ adds weights $`\omega_{\pi}^{\tau}\ge 0`$ in certain columns, which it lists as a set $`\mathcal{W}_{\tau}`$ of pairs $(j,j)$. We call the total $`\omega_{j,\pi}`$, and test $(j,\pi)$ is *active* if this is positive.
- A *link class* $\tau$ has two maps $`P_{\tau},P'_{\tau}`$ that select tests, and a symmetric set $`\mathcal{W}_{\tau}`$ of ordered pairs of columns. Each $`(i,j)\in\mathcal{W}_{\tau}`$ and each selected index $\kappa$ give one *link*, between $`(P_{\tau}X_i)_{\kappa}`$ and $`(P'_{\tau}X_j)_{\kappa}`$. Whenever the number $\mathrm{inc}(j,\pi)$ of link ends at a test is positive, we require $`2\omega_{j,\pi}>\mathrm{inc}(j,\pi)`$.

The data cells form a witness if they obey four rules.

- (R1) Each active test has $`x_j[\pi]\in\{0,J_j[\pi]\}`$. This also gives us gates. For bits $a$ and $b$, requiring $a+b-2y$ to be a bit forces $y=ab$, and that bit is their exclusive or.
- (R2) $Lw_j=t_j$ modulo $q'$, where every prime factor of $q'$ is at least $p$.
- (R3) Each link, with ends $(X,J)$ and $(X',J')$, has $XX'=JJ'$. Given (R1), this makes two bits equal if $J=J'=1$, and is otherwise vacuous.
- (R4) For each $\nu$, we have $`\sum_j\lambda_j(L_{\nu}w_j+u_{\nu,j})=0`$ for all $\lambda$ in a lattice $`\Lambda_{\nu}\subseteq\mathbb{Z}^K`$. These are linear equations between columns. The lattice is the common kernel of integer forms $`\psi_{\kappa}^{\nu}`$, which must be a basis for all the integer forms that vanish on it.

The integer vectors $u_j$, $t_j$ and $`u_{\nu,j}`$ form the statement, and lie in fixed ranges. The parameters fix the rest: the integer matrices $U$, $L$ and $`L_{\nu}`$, the integer weights, the classes and the $J_j$.

### The quadratic forms

The cross terms are large, so we store them as digits. A *slot* is a list of cells $`d_0,\ldots,d_{m-1}`$, read as the linear functional $\sum 2^{bi}d_i$. Each column has slots $`\mathsf{g}_i^{\tau}`$, $`\mathsf{u}_i^r`$ and $`\mathsf{h}_{\kappa}^{\nu}`$, for $i\le K$ and $r\le\rho$, and one slot $`\mathsf{l}_k`$ for each form below. The whole column $W_j\in R^{H+n}$ packs $w_j$, the slots, and the randomness that hides them: $n_b$ ring elements $r_j$, and the last $n$ entries $e_j$.

A form takes a pair $\Omega=(z,c)\in R^{H+n}\times\mathbb{Z}^K$, to be thought of as a fold and its coefficients. With the matrices reading the data cells of $z$, put

```math
\hat{J}=\sum c_jJ_j,\qquad\hat{X}=2\Big(Uz+\sum c_ju_j\Big)-\hat{J},\qquad\hat{x}_{\nu}=L_{\nu}z+\sum c_ju_{\nu,j}.
```

There are three kinds of auxiliary form:

```math
C_{\tau}=\langle P_{\tau}\hat{X},P'_{\tau}\hat{X}\rangle-\sum_ic_i\mathsf{g}_i^{\tau}(z),\qquad N_{\nu}=\Vert\hat{x}_{\nu}\Vert^2-\sum_{\kappa}\psi_{\kappa}^{\nu}(c)\mathsf{h}_{\kappa}^{\nu}(z),\qquad A_r=\sum_ic_i\mathsf{u}_i^r(z).
```

For a type class, the first term of $`C_{\tau}`$ is instead $`-\sum\omega_{\pi}^{\tau}(\hat{X}_{\pi}^2-\hat{J}_{\pi}^2)`$. All are meant to vanish on every combination of the columns. Then $`C_{\tau}`$ ties the slots $\mathsf{g}$ to inner products between columns, $`N_{\nu}`$ enforces (R4), and $A_r$ makes the matrix $`\mathsf{u}_i^r(W_j)`$ antisymmetric, so that its diagonal is zero.

The main form adds up all the tests and links. Let $`\phi_j=\sum\mathsf{g}_i^{\tau}`$, over all classes and $`(i,j)\in\mathcal{W}_{\tau}`$. Its value on column $j$ should be $`f_j=\sum\langle P_{\tau}J_j,P'_{\tau}J_i\rangle`$, summed over link classes and $`(j,i)\in\mathcal{W}_{\tau}`$. Choose a base $\mathsf{m}$ with $K\le\mathsf{m}^{\rho}$, let $\delta_i^r$ be the digits of $i-1$ in that base, and put $\Lambda=\mathrm{lcm}(1,\ldots,\mathsf{m}-1)$. Then

```math
M_0=\Lambda\Big(\sum_{\pi}\omega_{\pi}(\hat{X}_{\pi}^2-\hat{J}_{\pi}^2)+\sum_ic_i(f_ic_i-\phi_i(z))\Big)-\sum_{r,i}\delta_i^rc_i\mathsf{u}_i^r(z).
```

By antisymmetry, the coefficient of $c_ic_j$ in the last sum is $`\sum_r(\delta_i^r-\delta_j^r)\mathsf{u}_i^r(W_j)`$. Two different columns differ in some digit, so this can cancel any cross term, but never a square.

We list all these integer quadratic forms as $Q_k$, and write $Q_k(\cdot,\cdot)$ for their symmetric bilinear forms. None reads the cells of $`\mathsf{l}_k`$, $r$ or $e$. Put $\Omega_j=(W_j,\epsilon_j)$, where $\epsilon_j$ is the $j$-th unit vector. The prover's claim is that all the numbers $`E_{ij}^k=Q_k(\Omega_i,\Omega_j)\in\frac{1}{2}\mathbb{Z}`$ are zero.

### The protocol

**The challenge** gives column $j$ a *symbol* $`c_j=(c_{aj})_{a<\ell}`$, which has an entry in $S=[-p',p']$ for each of $\ell$ scalar folds. The symbol also determines one large integer, and the coefficient for the ring fold:

```math
\hat{c}_j=\sum_ap^ac_{aj},\qquad g_j=\sum_{\kappa<p'}s_{\kappa}\mathsf{c}(c_j)_{\kappa}X^{\kappa}.
```

Here $`\mathsf{c}:S^{\ell}\to\{0,1\}^{p'}`$ is an injective code, and the $`s_{\kappa}`$ are fixed signs. In a polynomial, $X$ is the indeterminate and not a test; in $R$ it stands for $\zeta_p$.

The symbols are independent and uniform in a set $`S^{*}\subseteq S^{\ell}`$ of size $N$, and $\mathsf{T}\ge 2$ bounds $\mathrm{op}(g-g')$ over this set. For example, with $p=1019$ and $\ell\le 25$, we can encode each entry as 3 ones among 20 bits. Then $`S^{*}=S^{\ell}`$ gives $N=p^{\ell}$ and $\mathsf{T}=6\ell$. Filtering the symbols can give a smaller $\mathsf{T}$, but each must be filtered on its own, so that they stay independent.

**The prover** draws Gaussian masks $Y_a\in R^{H+n}$ for $`a<\ell`$, and a mask $`Y_{*}`$ over $\mathbb{Z}[X]/(X^p-1)$. It puts $\hat{Y}=\sum p^aY_a$, fills the slots as in Lemma D1, and draws the coefficients of $r_j$ and $e_j$ uniformly from $`\{-1,0,1\}`$. Its first message is

```math
T_j=[A\mid I]W_j,\quad y_a=[A\mid I]Y_a,\quad y_{*}=[A\mid I]Y_{*},\quad y'_a=LY_a\bmod q',\quad v_k=Q_k(\hat{Y},0)-\mathsf{l}_k(\hat{Y}).
```

Its responses are $`z_a=Y_a+\sum c_{aj}W_j`$ and $`z_{*}=Y_{*}+\sum g_jW_j`$, subject to the rejection sampling described before Theorem D7.

**The verifier** reads $`z_{*}`$ in $R$, and joins the scalar folds into one fold with large coefficients, $\hat{z}=\sum p^az_a$. It checks that each $\Vert z_a\Vert\le\beta_s$, that $`|z_{*}|\le\beta_r`$, and that

```math
[A\mid I]z_a=y_a+\sum c_{aj}T_j\pmod q,\qquad[A\mid I]z_{*}=y_{*}+\sum g_jT_j\pmod q,
```

```math
Lz_a=y'_a+\sum c_{aj}t_j\pmod{q'},\qquad Q_k(\hat{z},\hat{c})-\mathsf{l}_k(\hat{z})=v_k\quad\text{over }\mathbb{Z}.
```

The bound for Module-SIS is $\varrho=2(p\beta_r+\mathsf{T}\beta_s)$, which is at least $4\beta_s$.

**Lemma D1 (completeness).** For a witness, the slots can be given integer values that make all $`E_{ij}^k=0`$, and with these the verifier's equations hold for every challenge.

*Proof.* The $`E_{ij}^k`$ vanish exactly when $Q_k$ vanishes on every $\sum c_j\Omega_j$, and there $\hat{X}=\sum c_jX_j$. Set $`\mathsf{g}_i^{\tau}(W_j)=\langle P_{\tau}X_j,P'_{\tau}X_i\rangle`$ for a link class, or $`-\sum\omega_{\pi}^{\tau}(X_iX_j-J_iJ_j)[\pi]`$ for a type class. Then $`C_{\tau}=0`$, and $\phi_j(W_j)=f_j$ by (R1), (R3) and the symmetry of $`\mathcal{W}_{\tau}`$.

Let $`x_{\nu,j}=L_{\nu}w_j+u_{\nu,j}`$. By (R4), the form $`c\mapsto\sum_ic_i\langle x_{\nu,i},x_{\nu,j}\rangle`$ vanishes on $`\Lambda_{\nu}`$, so it is an integer combination of the $`\psi_{\kappa}^{\nu}`$. Take its coefficients as the $`\mathsf{h}_{\kappa}^{\nu}(W_j)`$, and $`N_{\nu}=0`$.

In the bracket of $M_0$, the coefficient of $c_j^2$ is now 0 by (R1). For $i\ne j$, let $`S_{ij}`$ be that of $c_ic_j$. Set $`\mathsf{u}_i^r(W_j)=\Lambda S_{ij}/(\delta_i^r-\delta_j^r)`$ for the least $r$ with $\delta_i^r\ne\delta_j^r$, and the other slots $\mathsf{u}$ to 0. These matrices are antisymmetric, so $A_r=0$, and they cancel the cross terms, so $M_0=0$.

Last, $`\mathsf{l}_k(W_j)=2Q_k((\hat{Y},0),\Omega_j)`$ stores the cross term with the mask. This is not circular, since no form reads that slot. Expanding $Q_k$ at $`(\hat{Y},0)+\sum\hat{c}_j\Omega_j`$ gives the verifier's last equation, and the others are linear. ∎

### Extraction

Fix a first message. A *line* for column $j$, or $j$-line, is a set of $N$ challenges that agree outside that column. An *opening* of the column is a $W_j\in R^{H+n}$ with $[A\mid I]W_j=T_j$, $\Vert W_j\Vert\le 2\beta_s$ and $Lw_j=t_j$. A bar now marks the difference between two transcripts, and $`\bar{c}_a`$ is the difference in $`c_{aj}`$.

**Lemma D2 (one fork gives an exact opening).** From two accepted transcripts at different challenges of a $j$-line, we can efficiently compute either a solution, or an opening $W_j$ with $`\bar{z}_a=\bar{c}_aW_j`$ for all $a$.

*Proof.* The vector $`\bar{c}_a\bar{z}_{*}-\bar{g}\bar{z}_a`$ is in the kernel of the key, and has norm at most $2p\beta_r+2\mathsf{T}\beta_s$. So we may suppose that it is zero for all $a$. Take an $a$ for which $`\bar{c}=\bar{c}_a`$ is nonzero. Then $`|\bar{c}|<p`$.

This is where we need $p'$ to be prime. The order modulo $p$ of a prime $`l<p`$ divides $2p'$, and it is not 1 or 2, because neither 1 nor $p-1$ is prime. So modulo $l$, every factor of the cyclotomic polynomial $\Phi_p$ has degree at least $p'$. But $\bar{g}$ has degree below $p'$, and coefficients $0,\pm 1$ that are not all zero. It is therefore a unit modulo every such $l$, and $\bar{g}R+\bar{c}R=R$.

Write $1=\iota\bar{g}+\iota'\bar{c}$, and put $`W=\iota\bar{z}_{*}+\iota'\bar{z}_a`$. Then $`\bar{c}W=\bar{z}_a`$ and $`\bar{g}W=\bar{z}_{*}`$. Any other $a'$ has $`\bar{g}\bar{z}_{a'}=\bar{c}_{a'}\bar{g}W`$, and we can cancel $\bar{g}$ because $R$ is a domain. Finally $W$ is an opening, since $\bar{c}$ is a unit modulo $q$ and $q'$, and $`\Vert W\Vert\le\Vert\bar{z}_a\Vert\le 2\beta_s`$. ∎

**Lemma D3 (positivity).** If the $W_j$ are integral and all $`E_{ij}^k=0`$, then (R1), (R3) and (R4) hold.

*Proof.* At $\Omega_j$, the form $A_r$ gives $`\mathsf{u}_j^r(W_j)=0`$, and then $M_0$ gives $`\sum\omega_{\pi}(X_j^2-J_j^2)[\pi]+f_j-\phi_j(W_j)=0`$. For a link class, $`C_{\tau}`$ gives $`\mathsf{g}_i^{\tau}(W_j)+\mathsf{g}_j^{\tau}(W_i)=\langle P_{\tau}X_i,P'_{\tau}X_j\rangle+\langle P_{\tau}X_j,P'_{\tau}X_i\rangle`$ for all $i,j$. For a type class it gives $`\mathsf{g}_j^{\tau}(W_j)=-\sum\omega_{\pi}^{\tau}(X_j^2-J_j^2)[\pi]`$. Sum over $j$, using the symmetry of $`\mathcal{W}_{\tau}`$:

```math
\sum_{j,\pi}\omega_{j,\pi}(X_j^2-J_j^2)[\pi]+\sum_{\mathrm{links}}(JJ'-XX')=0.
```

A link's term can be negative, but the weights at its ends make up for it, because

```math
2(JJ'-XX')=\big((X-X')^2-(J-J')^2\big)-(X^2-J^2)-(X^{\prime 2}-J^{\prime 2}).
```

Each of the three brackets is nonnegative, since $X\equiv J$ modulo 2 and $`J\in\{0,1\}`$. So the sum is $`\sum(\omega_{j,\pi}-\mathrm{inc}(j,\pi)/2)(X^2-J^2)`$ plus nonnegative terms, with coefficients that are positive at active tests and zero at the others. Every term must vanish, which gives (R1) and (R3). For (R4), take $`\lambda\in\Lambda_{\nu}`$. The value of $`N_{\nu}`$ at $\sum\lambda_j\Omega_j$ is then $`\Vert\sum\lambda_jx_{\nu,j}\Vert^2`$, so this is 0. ∎

It remains to catch a prover whose openings have some $`E_{ij}^k\ne 0`$. Along a line, the verifier's last equation is a quadratic in $`\hat{c}_j`$, and a nonzero quadratic has at most two roots.

**Lemma D4 (lines).** Fix openings $W_1,\ldots,W_K$ and a form $Q=Q_k$, with $`\mathsf{l}=\mathsf{l}_k`$. For an accepted transcript, put $\Omega=(\hat{z},\hat{c})$ and $`\mathcal{D}_j=2Q(\Omega,\Omega_j)-\mathsf{l}(W_j)`$. We can efficiently compute a solution from any of these sets of accepted transcripts at distinct challenges:

- (a) three on a $j$-line, if $`E_{jj}\ne 0`$;
- (b) two on a $j$-line, if $`E_{jj}=0`$ and the first has $`\mathcal{D}_j\ne 0`$;
- (c) two on an $i$-line, if $`E_{ij}\ne 0`$ and both have $`\mathcal{D}_j=0`$.

*Proof.* Apply Lemma D2 to the first transcript and another on the same $j$-line. If it gives an opening other than $W_j$, the difference between the two is a solution, as $4\beta_s\le\varrho$. So unless we have a solution, the second transcript's pair is $\Omega+t\Omega_j$, where $t$ is the difference in $`\hat{c}_j`$. Since $`c_j\mapsto\hat{c}_j`$ is injective, $t$ is nonzero, and different challenges give different $t$. The value of $Q-\mathsf{l}$ moves by $`t\mathcal{D}_j+t^2E_{jj}`$, yet it equals $v_k$ both times. So $`\mathcal{D}_j+tE_{jj}=0`$. In (a) this cannot hold for two values of $t$, and in (b) it cannot hold for one. In (c), the step $t\Omega_i$ would move $`\mathcal{D}_j`$ by $`2tE_{ij}\ne 0`$. ∎

**Theorem D5 (knowledge soundness).** Let a deterministic classical prover, with its statement and first message fixed, be accepted with probability $\varepsilon$. There is an extractor that runs it at most $K+4$ times in expectation, and outputs a witness or a solution with probability at least $\varepsilon-(K+2)/N$.

*Proof.* Let $\mathcal{A}$ be the set of accepted challenges. A *search* starts from a challenge in a target set $\mathcal{A}'$. It draws the other points of one of its lines without replacement, until it has found $`m\in\{1,2\}`$ more targets or has exhausted the line. If the line holds $a>m$ targets, the search succeeds in $mN/a$ expected draws, and otherwise it fails after $N-1$. But a uniform point of that line is a target only with probability $a/N$. So if we draw a uniform challenge and search only when it is a target, we expect at most $m$ draws, and we start and fail with probability at most $m/N$.

In the first phase, the extractor draws a uniform challenge, and stops if it is rejected. Otherwise it searches each of the $K$ lines for one more point of $\mathcal{A}$. This takes at most $1+K$ expected runs, and all the searches succeed with probability at least $\varepsilon-K/N$. Lemma D2 then gives a solution, or openings, which satisfy (R2). If they hold a witness, we are done. Otherwise some $`E_{ij}^k\ne 0`$, by Lemma D3.

The second phase draws fresh challenges until one is accepted, which takes $1/\varepsilon$ expected runs. This challenge is uniform in $\mathcal{A}$, whatever the openings are. If some $`E_{jj}^k\ne 0`$, search its $j$-line for two more points of $\mathcal{A}$. Otherwise fix a nonzero $`E_{ij}^k`$. If $`\mathcal{D}_j\ne 0`$, search the $j$-line for one more point of $\mathcal{A}$. If $`\mathcal{D}_j=0`$, search the $i$-line for one that also has $`\mathcal{D}_j=0`$. By the bounds above, divided by $\varepsilon$, the search takes at most $2/\varepsilon$ expected runs and fails with probability at most $2/(N\varepsilon)$. If it succeeds, Lemma D4 gives a solution.

The second phase starts with probability at most $\varepsilon$, so it adds at most 3 expected runs. When the claimed bound is positive, the extractor succeeds with probability at least $(\varepsilon-K/N)(1-2/(N\varepsilon))\ge\varepsilon-(K+2)/N$. ∎

Randomized provers and adaptively chosen statements follow by averaging.

### The encryption row

A reduction may also want to read part of the witness without rewinding. One more key row provides such an *encrypted witness*. As with lanes, the real row is uniform, and only the reduction, which plants it, can decrypt.

Add a row $\mathsf{b}\in R_q^H$ to the key, so that it has $n+1$ rows, and give each column one more entry $`e'_j`$, drawn and masked like those of $e_j$. The commitment gains the entry $`t'_j=\mathsf{b}W_j^A+e'_j`$, where $W^A$ denotes the first $H$ entries. The new entries of the responses have their own bounds, $`\beta'_s`$ in $\Vert\cdot\Vert$ and $`\beta'_r`$ in $|\cdot|$. Choose $\mu$ positions $`h_0,\ldots,h_{\mu-1}\le H`$ to be read. Let $\mathsf{e}$ have $2^{\kappa}$ at $`h_{\kappa}`$ and 0 elsewhere, and let $\Delta$ be the integer nearest to $q/2^{\mu}$. The planted row is

```math
\mathsf{b}=\mathsf{s}A+\mathsf{E}+\Delta\mathsf{e},\qquad\Vert(\mathsf{E},\mathsf{s})\Vert\le\Gamma.
```

It looks uniform by Module-LWE of rank $n$ with $H$ samples, and $A$ itself stays uniform.

**Lemma D6 (decryption).** Let $`2(p\beta'_r+\mathsf{T}\beta'_s)<q\sqrt{1-1/p}`$ and $`4\beta_s\Gamma+2\beta'_s+2^{\mu}\beta_s<q/2^{\mu+1}`$. Let the row be planted, and let $W_j$ be an opening from Lemma D2. Then rounding each coefficient of $`2^{\mu}(t'_j-\mathsf{s}T_j)/q`$ gives $`\sum_{\kappa}2^{\kappa}W_j[h_{\kappa}]`$ modulo $2^{\mu}$. So if these cells are bits, they are a function of $\mathsf{s}$ and the first message.

*Proof.* If the old entries of $`\bar{c}_a\bar{z}_{*}-\bar{g}\bar{z}_a`$ vanish, the new row puts the new entry in $qR$, and by the first condition it is zero. So the proof of Lemma D2 gives an integral $e'$ with $`\Vert e'\Vert\le 2\beta'_s`$ and $`t'_j=\mathsf{b}W_j^A+e'`$. Then $`t'_j-\mathsf{s}T_j\equiv\Delta\mathsf{M}+\eta`$, with the message $`\mathsf{M}=\sum 2^{\kappa}W_j[h_{\kappa}]`$ and the noise $\eta=\mathsf{E}W_j^A-\mathsf{s}e_j+e'$.

A coefficient in the power basis is the difference of two coefficients modulo $X^p-1$. So by Cauchy–Schwarz, those of $\mathsf{E}W_j^A-\mathsf{s}e_j$ are at most $2\Gamma\cdot 2\beta_s$. Those of $\mathsf{M}$ are at most $2^{\mu+1}\beta_s$. Since $|2^{\mu}\Delta-q|\le 2^{\mu-1}$, the second condition puts each coefficient of $2^{\mu}(\Delta\mathsf{M}+\eta)-q\mathsf{M}$ below $q/2$. ∎

### Zero knowledge

We hide the folds by [Lyubashevsky's](https://eprint.iacr.org/2011/537) rejection sampling, and two things need care. The slots $`\mathsf{l}_k`$ depend on the masks, so the shift that we must hide depends on the mask that hides it. And the shift must be short for every witness, whatever values land in the slots.

For the second point we give the digits mean zero, as [Genise, Micciancio and Polyakov](https://eprint.iacr.org/2018/946) do. An integer $y$ enters a slot from the low end. With $y_0=y\bmod 2^b\in[0,2^b)$, the digit $d$ is $y_0-2^b$ with probability $y_0/2^b$, and $y_0$ otherwise. Then $y$ becomes $(y-d)/2^b$, and the top digit is whatever remains at the end.

Split the cells into blocks $\mathsf{k}$ of whole ring elements, with the slots $`\mathsf{l}_k`$ in blocks of their own. In block $\mathsf{k}$, the integer masks $Y_a$ have weight $`\exp(-\Vert Y\Vert^2/(2\sigma_{\mathsf{k}}^2))`$, and $`Y_{*}`$ has the same with $`\sigma'_{\mathsf{k}}`$. Blocks are of two kinds.

- *Fixed* blocks hold data cells or top digits. Each cell has a public center $`o\in\{0,\frac{1}{2}\}`$, and every witness must have $`\sum_j\Vert W_j-o\Vert^2\le F_{\mathsf{k}}^2`$ on the block. So an integer that the relation leaves free must be stored as bits.
- *Random* blocks hold the lower digits, with $`\varkappa_{\mathsf{k}}^2=4^{b-1}`$, or else $r$ and $e$, with $`\varkappa_{\mathsf{k}}^2=2/3`$. These numbers will serve as variances, and here $o=0$.

A very long mask could overflow the slots $`\mathsf{l}_k`$. Taking norms over the cells outside those slots' blocks, put $\beta_Y=\beta_s+p'\max\sum_j\Vert W_j\Vert$. If some $\Vert Y_a\Vert>\beta_Y$, the attempt is bound to fail its norm check, and the prover sets all the $`\mathsf{l}_k(W_j)`$ to 0. The bounds $`F_{\mathsf{k}}`$ cover every other case.

Divide each coordinate by its $`\sigma_{\mathsf{k}}`$ or $`\sigma'_{\mathsf{k}}`$, and write $Y$ and $z$ for all the masks and responses so scaled. Let $`\mathcal{N}_c`$ be the linear map from the columns to the scaled shifts $`(\sum c_{aj}W_j,\sum g_jW_j)`$, and put $`\mathsf{o}=\mathcal{N}_c(o,\ldots,o)`$. Let $\mathcal{N}'$ be its restriction to the random blocks, each multiplied by $`\varkappa_{\mathsf{k}}`$. Let $s_1$ be the largest singular value of $`(c_{aj})`$, and $\mathsf{G}^2$ the maximum of $\sum|g_j(\xi)|^2$ over $\xi^p=1$. For positive parameters $\alpha$, $\theta$ and $\upsilon$, a challenge is *answerable* if

```math
\sum_{\mathrm{fixed}}F_{\mathsf{k}}^2\Big(\frac{s_1^2}{\sigma_{\mathsf{k}}^2}+\frac{\mathsf{G}^2}{(\sigma'_{\mathsf{k}})^2}\Big)+\Vert\mathcal{N}'\Vert_F^2+2\sqrt{\upsilon}\,\Vert\mathcal{N}^{\prime\top}\mathcal{N}'\Vert_F+2\upsilon\Vert\mathcal{N}'\Vert_{\mathrm{op}}^2\le\alpha^{-2},
```

where $\Vert\cdot\Vert_F$ is the Frobenius norm. Put $\ln M=\theta/\alpha+1/(2\alpha^2)$. The prover sends $z$ with probability $\min(1,\exp((\Vert Y\Vert^2-\Vert z-\mathsf{o}\Vert^2)/2)/M)$, and only if the norm checks pass. Otherwise it aborts, and the next attempt draws everything afresh, including $r$ and $e$.

The simulator draws $z$ with probability $\mathsf{f}(z)/M$, where $\mathsf{f}(z)=\exp(-\Vert z-\mathsf{o}\Vert^2/2)/\sum_Y\exp(-\Vert Y\Vert^2/2)$, and otherwise aborts. It applies the norm checks, draws uniform $T_j$, and solves the verifier's equations for $y$, $y'$ and $v$.

**Theorem D7 (zero knowledge of scalar folds).** Fix a statement, a witness and an answerable challenge before the prover draws its randomness. Let the view be the first message and the responses, or only $\bot$ after an abort. With a uniform key, the advantage in telling the real view from the simulated one is at most

```math
\frac{\exp(-\theta^2/2)+\exp(-\upsilon)}{M}+K\,\mathrm{Adv}_{\mathrm{hid}}.
```

Here $`\mathrm{Adv}_{\mathrm{hid}}`$ is the Module-LWE advantage for rank $n_b$, one sample for each key row, and coefficients uniform in $`\{-1,0,1\}`$.

*Proof.* Let $\chi$ be the randomness for the digits, $r$ and $e$. Put $z'=z-\mathsf{o}=Y+\mathsf{v}$, where $`\mathsf{v}=\mathcal{N}_c(W)-\mathsf{o}`$ is the shift. Split these vectors in two: part 1 is the scalar folds outside the $\mathsf{l}$ blocks, and part 2 is the rest. Given $\chi$, the part $\mathsf{v}^1$ is fixed, and $\mathsf{v}^2$ is a function of $Y^1$. So the dependence is triangular: $Y\mapsto z$ is a bijection, and $\mathsf{v}$ is a function of $(\chi,z^1)$. Before the norm checks, the prover keeps $z$ with probability at most $\mathsf{f}(z)/M$. Equality holds unless $-\langle z',\mathsf{v}\rangle+\Vert\mathsf{v}\Vert^2/2>\ln M$, in which case we call $z$ *bad*.

*A short shift is rarely bad.* A shifted Gaussian sum is at most the centered one, by Lemma A1(a). Summing the Gaussian at $z'+\lambda\mathsf{v}$ over $z^2$ and then over $z^1$ gives $\sum_z\mathsf{f}(z)\exp(-\lambda\langle z',\mathsf{v}\rangle-\lambda^2\Vert\mathsf{v}\Vert^2/2)\le 1$. Take $\lambda=\theta\alpha$. For a bad $z$ with $\Vert\mathsf{v}\Vert\le 1/\alpha$, the exponent exceeds $\theta^2/2$. So these $z$ have a total weight under $\mathsf{f}$ of at most $\exp(-\theta^2/2)$.

*The shift is rarely long.* Now fix $z$ and let $\chi$ be uniform. The blocks are orthogonal, and by Parseval's identity and the definition of $s_1$, a fixed block contributes to $\Vert\mathsf{v}\Vert^2$ at most its term in the test above. Order the random cells with the digits of $\mathsf{l}$ last. Given the earlier cells, a digit has mean 0 and range $2^b$, so Hoeffding's lemma bounds its moment generating function by $\exp(4^{b-1}\lambda^2/2)$. A cell of $r$ or $e$ has $(1+2\cosh\lambda)/3\le\exp(\lambda^2/3)$. So the vector $d$ of random cells, each divided by its $`\varkappa_{\mathsf{k}}`$, has $\mathbb{E}\exp\langle x,d\rangle\le\exp(\Vert x\Vert^2/2)$. Apply Lemma A2 to $d/\sqrt{2}$ and $\mathcal{N}'$. Except with probability $\exp(-\upsilon)$, the test's last three terms bound $\Vert\mathcal{N}'d\Vert^2$, and so $\Vert\mathsf{v}\Vert\le 1/\alpha$.

At the cost of the first term, we may therefore draw $z$ as the simulator does, independently of $\chi$ and the witness. If the norm checks pass, then all $\Vert Y_a\Vert\le\beta_Y$ outside the $\mathsf{l}$ blocks. So Lemma D1 applies, and $(y,y',v)$ is determined by $z$, the $T_j$ and the challenge. Since no form reads $r$ or $e$, the other cells of $W_j$ are then functions of the witness, $z$ and the randomness for the digits. So $T_j$ is a known value plus a fresh Module-LWE sample, and $K$ hybrids make them all uniform. ∎

With $\alpha=\theta=13$ and $\upsilon=85$, we get $M=2.73$, and the first term is below $2^{-122}$ per attempt.

### Making it cheaper

The commitments $T_j$, $y_a$ and $`y_{*}`$ may be rounded. The verifier then uses its first two equations to define the last $n$ entries of each response, and checks the norms on the result. The soundness proofs hold word for word for the rounded values. The shorter view is a function of the full one, so Theorem D7 holds too. A cell that the layout fixes to zero in every column, whatever the witness, needs no mask in the scalar folds, since its shift is zero, and the verifier reads it as 0.

Forms can also be merged. Suppose that $`|2E_{ij}^k|\le\mathsf{B}_k`$ whenever all $\Vert W_j\Vert\le 2\beta_s$, and sum the forms with the weights $\Theta_1=1$ and $`\Theta_{k+1}=\Theta_k(\mathsf{B}_k+1)`$. Reducing modulo $\Theta_2,\Theta_3,\ldots$ in turn shows that the sum has $`E_{ij}=0`$ only if every term does.

The last equation still has very large integers in it. The *two-field variant* checks it in two finite fields instead. Let $q_1=q=q'$ and $q_2$ be distinct primes above $p^{\lceil\ell/4\rceil}$, for which each $`\mathbb{E}_i=\mathbb{F}_{q_i}[\mathsf{X}]/(\mathsf{X}^4-3)`$ is a field, and put $`\mathbb{E}=\mathbb{E}_1\times\mathbb{E}_2`$. In $\hat{c}$, $\hat{z}$ and $\hat{Y}$, replace $p^a$ by $\mathsf{X}^{a\bmod 4}p^{\lfloor a/4\rfloor}$. Pack the forms in fours, as $`Q^u=\sum_{k<4}\mathsf{X}^kQ_{4u+k}`$, and give $\mathsf{l}^u$ eight slots, one for each coordinate of $\mathbb{E}$. The verifier checks $Q^u-\mathsf{l}^u=v^u$ in $\mathbb{E}$, and $`L\hat{z}=\hat{y}'+\sum\hat{c}_jt_j`$ in $`\mathbb{E}_1`$.

**Lemma D8 (two fields).** If $`|2E_{ij}^k|<q_1q_2`$ whenever all $\Vert W_j\Vert\le 2\beta_s$, then the results D1 to D7 hold for the variant.

*Proof.* Let $t$ be the difference in $`\hat{c}_j`$ between two symbols. Its coordinates $`\sum_ip^i\bar{c}_{4i+s}`$ are smaller than $q_1$ and $q_2$. They are not all zero, since every $`|\bar{c}_a|<p`$ and some $`\bar{c}_a\ne 0`$. So $t$ is a unit of $\mathbb{E}$, as is 2, and the proof of Lemma D4 goes through; in (a), the difference of two shifts is again such a $t$. Likewise $t(Lw_j-t_j)=0$ gives (R2). If $`E_{ij}^u=0`$, then $q_1q_2$ divides each $`2E_{ij}^k`$, which must be zero, so Lemma D3 applies. For Theorem D7, the $\mathsf{l}^u$ are still functions of $Y^1$, and they hold residues, so they are bounded without the rule on $\beta_Y$. ∎

### Parameters and a wallet

We take $p=1019$, $n=3$, $n_b=4$, $b=4$, $\rho=2$, $\mathsf{m}=9$ and $\ell=14$. With $`S^{*}=S^{\ell}`$ there are $2^{139.9}$ symbols, so the knowledge error is at most $2^{-133.6}$ for $K\le 74$. The primes are $q_1=2^{50}-36\cdot 2^{24}+1$ and $q_2=2^{50}-63\cdot 2^{24}+1$. The trapdoor of the encryption row has centered binomial coefficients of variance 3/2. Section G says how the ranks are sized.

[Our wallet](../../code/short-proofs/single-challenge-proofs/folds) runs the two-field variant, with the encryption row at $\mu=1$, on 74 columns of one BLAKE3 call each. A column has 16,465 data cells. An exclusive or costs one cell and one test, as in (R1), and its result stays a linear form. A sum of words has cells for its 32 bits and its carries, and is one row of $L$. Values pass from a call to the next through two ports, which even and odd columns use in opposite ways. Two type classes tie the ports to a column's input and output, and two rules (R4) equate them across columns. Two link classes share a spend's key and its random value between calls. With the slots and the randomness, $H=25$.

[A script](../../code/short-proofs/single-challenge-proofs/counts/fold_shape.py) sizes the masks for the test before Theorem D7, at $\alpha=\theta=13$ and $\upsilon=85$. It finds $\beta_s=2^{34.2}$, $\beta_r=2^{29.1}$ and $\varrho=2^{42.0}$, and confirms the conditions of Lemmas D6 and D8. [The Gaussian samplers](../../code/short-proofs/single-challenge-proofs/common/gauss.h) stop at 16 standard deviations, where the tail is below $`e^{-128}<2^{-184}`$, and close decisions are made in 320-bit integers. So the samplers and the rejection step follow the stated distributions to within $2^{-180}$ for each draw.

The wallet is made non-interactive in the format of Section C, with $g=12$ and a digest of 32 bytes, all of them sent. No theorem here covers that length. A body has 2.33 MB, of which 1.13 MB are the commitments $T_j$ and 1.12 MB the scalar folds. The $y_a$ and $`y_{*}`$ travel as short hints, and the verifier's equations supply $y'$ and $v$. All of them are still part of $x_1$, so a failed equation for $y'$ or $v$ shows as a wrong digest. An attempt succeeds about once in $M=2.73$ tries, and a proof takes 0.25 s on average.

### A sketch for the version with a digest

Theorem C3 does not apply to scalar folds, because the dangerous challenges depend on the extracted openings, and not on the first message alone. A quantum proof might instead fork column by column, repair the attacker's state after each fork, and finish with Lemma D4. It would need a repair loop like that of Theorem H1 of [the page on two-challenge proofs](../recursion/registered-escrow-leaves.md), and [the short clock test](../quantum-proofs/clock-test.md). It would also need $[A\mid I]$ to be collapsing on short vectors, from Module-LWE with known spherical noise, and Lemma D6 to decide whether a proof is false.

We leave this open, along with classical Fiat–Shamir for the scheme, and a size of $\tilde{O}(\sqrt{\text{gates}})$ for general circuits. Any such version must put the statement and all the parameters into the oracle's input. It must also allow for the malleability of $`z_{*}`$, to which anyone can add a multiple of $\Phi_p$.

## E. The grid

The third scheme is built from codes. Its first message is a large table, and the challenge opens a few of the rows and a few of the columns. For most of this section the verifier has the table as an oracle, and the results need no assumption.

Start again from lanes, with a polynomial in $Y$ for each wire, whose values at the lanes' points are the bits on that wire. Write $W$ for the list of these polynomials, and $\Phi_0,\Phi_1,\ldots$ for the gates, such as $\Phi_0(W)=W_1W_2-W_3$. Make the gates the coefficients of one polynomial in a second variable:

```math
\Psi(X,Y)=\sum_pX^p\,\Phi_p(W(Y)).
```

All gates hold in all lanes exactly when $\Psi(X,h)=0$ at each lane's point $h$. The table describes $\Psi$ twice. *Row* $y$ holds the value of every wire at $y$, from which the verifier computes $\Psi(X,y)$ by running the gates. *Column* $x$ holds $\Psi(x,Y)$, in a format that can only express polynomials that vanish on the lanes. So every row obeys the gates, and every column says that no gate fails. The verifier checks that they agree on $\Psi(x,y)$ wherever an opened row crosses an opened column.

The powers of $x$ are the random weights that would usually cost a round. The prover need not wait for them, because it has written down a column for every $x$ in advance. This is affordable only if there are few choices of $x$, at most $2^{16}$ for us, so a single crossing proves little. The main work is to show how fast the error falls as more rows and columns are opened.

The full scheme adds three things. It checks that the wires are bits, it lets values pass between lanes, and it masks the openings.

### The relation

**Fields and points.** Let $\mathbb{K}=GF(2^s)$, with basis $`\beta_0,\ldots,\beta_{s-1}`$ over $GF(2)$, and call its elements *symbols*. There are $m$ lanes, at the points $`\mathcal{H}=\{h_1,\ldots,h_m\}\subset\mathbb{K}`$, and $Z(Y)=\prod_l(Y-h_l)$. Gates have degree $`D\in\{2,3\}`$, and the verifier will open $t_r$ rows and $t_c$ columns. A masked wire, a gate applied to masked wires, and its quotient by $Z$ will have degrees in $Y$ below

```math
d_W=m+t_r,\qquad d_P=D(d_W-1)+1,\qquad d_Q=d_P-m,
```

respectively, so that $d_Q\ge d_W\ge 2$. To write such polynomials down, we fix a set $\mathcal{H}^{+}\supset\mathcal{H}$ of $d_W$ points, with Lagrange basis $L_h$, and a set $\mathcal{H}'$ of $d_Q$ points outside $\mathcal{H}$.

**Lanes and routes.** Lane $l$ holds bits $w_l[p,u]$, with $`u<s`$, at each position $`p<k_0`$, and some public symbols $`\mathrm{pub}_l`$. It has $P$ *outputs*, where $1\le P\le k_0$. Output $`\mathrm{Out}_p`$ is a $\mathbb{K}$-linear form in the lane's bits, the same form in every lane, and we put $`\mathrm{Out}_p=0`$ for $p$ outside $[0,P)$. Outputs travel by *routes*. Route $i$ has a public $m\times m$ matrix $M_i$ over $\mathbb{K}$, which says which lanes feed which. It also has an offset $o_i$, with $o_i+P\le k_0$, which says at what position the outputs arrive.

To leave room for masks, we extend the positions up to $k=k_0+t_c+\max_io_i$. A set $\mathcal{F}$, with $[k_0,k)\subseteq\mathcal{F}\subseteq[0,k)$, lists the *free* positions, where nothing is required. The others are *claimed*. Each claimed $p$ has a polynomial $\Phi_p$ over $\mathbb{K}$, of total degree at most $D$ in the lane's bits and public symbols. Each lane has public constants $c_l[p]$, the coefficients of a polynomial $c_l(X)$ of degree below $k_0$. A *witness* is an assignment of the bits with

```math
\Phi_p(w_l,\mathrm{pub}_l)=\sum_i\sum_{l'}M_i[l,l']\,\mathrm{Out}_{p-o_i}(w_{l'})+c_l[p]\qquad\text{for all lanes }l\text{ and claimed }p.
```

Everything here but the witness comes from the parameters and the statement. One equation can carry $s$ Boolean gates $\gamma_u$, as $\Phi_p=\sum_u\beta_u\gamma_u$, provided that the public symbols they read are bits. A route moves all $P$ outputs at once, so unwanted ones must land on free positions below $k_0$, which we call *windows*.

### The table and the test

To show that the wires are bits, the prover encodes its witness in two directions. Across the lanes, it interpolates each wire. Along each lane, it packs $s$ bits to a symbol and makes the symbols the coefficients of a polynomial in $X$. Every symbol unpacks into bits, so the second encoding cannot describe anything else, and the verifier need only check that the two agree.

In detail, the prover fills strings of bits $`\mathsf{b}_r[p,u]`$, for $`p<k_0+t_c`$, and each string $r$ has a polynomial $\lambda_r$. There is one string $r=h$ for each $h\in\mathcal{H}$, with $\lambda_r=L_h$. For each extra point $h\in\mathcal{H}^{+}\setminus\mathcal{H}$ there are $s$ masking strings $r=(h,u')$, with $`\lambda_r=\beta_{u'}L_h`$. The prover sets $`\mathsf{b}_{h_l}[p,u]=w_l[p,u]`$ for $`p<k_0`$, and draws all other bits uniformly. The two encodings are

```math
W_{p,u}(Y)=\sum_r\mathsf{b}_r[p,u]\lambda_r(Y),\qquad U_r(X)=\sum_{p<k_0+t_c}X^p\sum_u\mathsf{b}_r[p,u]\beta_u.
```

Next come the routes. A column sees all the lanes at once, so it can apply $M_i$, and a shift by $o_i$ positions is just multiplication by $X^{o_i}$. Draw uniform masks $\tau_j(Y)$, for $`j<t_c`$, of degree below $d_W$. The masked outputs $V$, and all that arrives at lane $l$, are

```math
V=\sum_{p<P}X^p\mathrm{Out}_p(W)+X^{k_0}\sum_{j<t_c}X^j\tau_j,\qquad I_l(X)=\sum_iX^{o_i}\sum_{l'}M_i[l,l']V(X,h_{l'})+c_l(X).
```

Last come the gates, which on lane $l$ should now equal $I_l$ rather than 0. Let $\mathrm{pub}(Y)$ interpolate the public symbols on $\mathcal{H}$, and put

```math
\Psi=\sum_{p\notin\mathcal{F}}X^p\Phi_p(W,\mathrm{pub})+\sum_{p\in\mathcal{F}}X^p\theta_p.
```

Here $\theta_p(Y)$ absorbs whatever arrives at a free position. It has degree below $d_P$, is uniform on $\mathcal{H}'$, and at $h_l$ equals the coefficient of $X^p$ in $I_l$.

- **Row $y$** lists all $`W_{p,u}(y)`$, $\tau_j(y)$ and $\theta_p(y)$. There is one for each $y$ in a set $`\mathcal{D}_Y\subseteq\mathbb{K}\setminus\mathcal{H}`$ of size $n_Y\ge t_r$.
- **Column $x$** lists all $U_r(x)$, the values $V(x,h)$ for $h\in\mathcal{H}^{+}$, and the values $\Psi(x,h')$ for $h'\in\mathcal{H}'$. There is one for each $x$ in a set $`\mathcal{D}_X\subseteq\mathbb{K}\setminus\{0\}`$ of size $n_X\ge\max(k,t_c)$.

So a row has about one symbol for each wire, and a column a few for each lane. At $s=16$ a column has fewer than $3m+19t_r$ symbols if $D=2$, and fewer than $4m+20t_r$ if $D=3$.

**The test.** A *table* is any assignment of symbols to these entries. From row $y$ the verifier computes polynomials $V^y(X)$ and $\Psi^y(X)$ by the formulas above, of degrees below $k_0+t_c$ and $k$. From column $x$ it interpolates $V_x(Y)$, of degree below $d_W$, and computes values $`I_{x,l}`$ by the formula for $I_l(x)$. Then it interpolates $\Psi_x(Y)$, of degree below $d_P$, from the listed values on $\mathcal{H}'$ and the value $`I_{x,l}`$ at each $h_l$. This is how a column is made to assert the relation. The crossing $(x,y)$ *passes* if

```math
\text{(T1)}\ \sum_{p,u}x^p\beta_u\otimes W_{p,u}(y)=\sum_rU_r(x)\otimes\lambda_r(y),\qquad\text{(T2)}\ V^y(x)=V_x(y),\qquad\text{(T3)}\ \Psi^y(x)=\Psi_x(y).
```

Equation (T1) is in $`\mathbb{K}\otimes_{GF(2)}\mathbb{K}`$, where $\alpha\otimes\alpha'$ is the $s\times s$ matrix of products of a bit of $\alpha$ and a bit of $\alpha'$. A product in $\mathbb{K}$ would not do, since $s$ wires that are not bits can add up to the right symbol.

The challenge is $t_c$ columns and $t_r$ rows, independent and uniform, and the verifier accepts if all $t_rt_c$ crossings pass. They should be drawn by rejection sampling. If $n_Y$ lies strictly between $2^{15}$ and $2^{16}$, as in two of the shapes below, reducing 16 bits modulo $n_Y$ makes some rows twice as likely as the rest, and a cheater that aims at those gains up to $t_r$ bits.

**Lemma E1 (completeness).** In an honest table every crossing passes.

*Proof.* Bits move across the tensor sign, so both sides of (T1) equal $`\sum\mathsf{b}_r[p,u]\,x^p\beta_u\otimes\lambda_r(y)`$. Since $V$ has degree below $d_W$ in $Y$, the column recovers it, which gives (T2). For claimed $p$ we have $`p-o_i<k_0`$, so no mask arrives there, and the coefficient of $X^p$ in $I_l$ is the right side of the relation. For free $p$ it is $\theta_p(h_l)$. As $I_l$ has degree below $k$, this shows $\Psi(X,h_l)=I_l(X)$. And $\Psi$ has degree below $d_P$ in $Y$, so $\Psi_x=\Psi(x,\cdot)$, which gives (T3). ∎

### Few failures give a witness

We first show that if few crossings fail in a large enough part of the table, that part yields a witness. The method is that of [Polishchuk and Spielman](https://doi.org/10.1145/195058.195132). Find a polynomial $A$ of low degree that vanishes at the failures. After multiplication by $A$ the rows and columns agree everywhere, so they come from one polynomial $B$. Then divide $A$ out again, by the following fact, in the form proved by [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) (Lemma 4.3 there).

**Fact.** Let $A\ne 0$ and $B$ be polynomials in $X,Y$ over a field, of degrees at most $(a_X,a_Y)$ and $(a_X+\delta_X,a_Y+\delta_Y)$. Suppose that for $b$ values $x$, $B(x,Y)$ is $A(x,Y)$ times a polynomial of degree at most $\delta_Y$, and that for $a$ values $y$, $B(X,y)$ is $A(X,y)$ times a polynomial of degree at most $\delta_X$. If $`(a_X+\delta_X)/b+(a_Y+\delta_Y)/a<1`$, then $A$ divides $B$, and $B/A$ has degrees at most $(\delta_X,\delta_Y)$.

**Lemma E2 (one component).** Take $b$ distinct points $\xi$ with polynomials $`C_{\xi}(Y)`$ of degree at most $\delta_Y$, and $a$ distinct points $y$ with polynomials $R_y(X)$ of degree at most $\delta_X$. Let $A\ne 0$ have degrees at most $(e_X,e_Y)$ and vanish wherever $`R_y(\xi)\ne C_{\xi}(y)`$. If $`(e_X+\delta_X)/b+(e_Y+\delta_Y)/a<1`$, there is a polynomial $\mathsf{P}$ of degrees at most $(\delta_X,\delta_Y)$ with $`C_{\xi}=\mathsf{P}(\xi,\cdot)`$ whenever $A(\xi,\cdot)\ne 0$, and $R_y=\mathsf{P}(\cdot,y)$ whenever $A(\cdot,y)\ne 0$. This leaves out at most $e_X$ points $\xi$ and $e_Y$ points $y$.

*Proof.* Let $B$, of degree below $a$ in $Y$, interpolate the polynomials $A(X,y)R_y(X)$. Its degree in $X$ is at most $`e_X+\delta_X<b`$. For each $\xi$, the polynomials $B(\xi,Y)$ and $`A(\xi,Y)C_{\xi}(Y)`$ have degree below $a$ and agree on $a$ points, so they are equal. For $i>e_Y+\delta_Y$, the coefficient of $Y^i$ in $B$ thus vanishes at $b$ points, and is zero. The Fact gives $\mathsf{P}=B/A$, and we cancel $A(\xi,\cdot)$ or $A(\cdot,y)$. Finally, a nonzero coefficient of $A$ has at most $e_X$ roots as a polynomial in $X$, and likewise for $Y$. ∎

Since the columns hold the bits, they are where we read the witness. To *interpolate from $k$ columns*, take for each $r$ the polynomial of degree below $k$ through their entries $U_r(x)$. Unpack its coefficients into bits $`\mathsf{b}_r^{*}[p,u]`$, and output $`w_l^{*}[p,u]=\mathsf{b}_{h_l}^{*}[p,u]`$ for $`p<k_0`$. In the next lemma, condition (i) lets us find $A$, condition (ii) lets us divide by it, and condition (iii) leaves enough good rows to check the gates.

**Lemma E3 (grid).** Take any table, and $a$ rows and $b$ columns of it with $F$ failing crossings among them. Let $e_X,e_Y\ge 0$ be integers, $a'=a-e_Y-d_Q+1$ and $b'=\min(e_X,F/a')$. Suppose that

```math
\text{(i)}\ F<(e_X+1)(e_Y+1),\quad\text{(ii)}\ \frac{k-1+e_X}{b}+\frac{d_Q-1+e_Y}{a}<1,\quad\text{(iii)}\ a-\frac{F}{b-b'-k+1}\ge d_P.
```

Then interpolating from any $k$ of these columns with fewest failures on these rows gives a witness.

*Proof.* We split the test into $s+2$ components, each of which compares a row polynomial with a column polynomial, and apply Lemma E2 to each.

*The components.* The map $`\alpha\otimes\alpha'\mapsto(\alpha^{2^j}\alpha')_{j<s}`$ is injective. Indeed, every tensor has the form $`\sum\beta_u\otimes\alpha'_u`$, and the matrix $(\beta_u^{2^j})$ is invertible because distinct field automorphisms are linearly independent. So (T1) amounts to $s$ equations in $\mathbb{K}$. Equation $j$ says that $`R_y(\xi)=C_{\xi}(y)`$ at $\xi=x^{2^j}$, where

```math
R_y(X)=\sum_{p,u}X^p\beta_u^{2^j}W_{p,u}(y),\qquad C_{\xi}(Y)=\sum_rU_r(x)^{2^j}\lambda_r(Y).
```

The $b$ points $\xi$ are distinct. By (i) and linear algebra, some $A_j\ne 0$ of degrees at most $(e_X,e_Y)$ vanishes at $(x^{2^j},y)$ for every failing crossing. By (ii), Lemma E2 applies to each equation. With $A_0$ it applies to (T2) as well, and gives $`\mathsf{P}_V`$ of degrees below $(k_0+t_c,d_W)$.

For (T3) we divide by $Z$. Build the polynomials $I_l(X)$ from $`\mathsf{P}_V`$, and let $I(X,Y)$, of degrees below $(k,m)$, take the value $I_l(X)$ at $h_l$. Let $I_x(Y)$ interpolate the values $`I_{x,l}`$ in the same way. The last component has $R_y=(\Psi^y-I(\cdot,y))/Z(y)$, of degree below $k$, and $C_x=(\Psi_x-I_x)/Z$, a polynomial of degree below $d_Q$. If $`V_x=\mathsf{P}_V(x,\cdot)`$, then $I_x=I(x,\cdot)$, and a passing crossing has $R_y(x)=C_x(y)$. Otherwise $A_0(x,\cdot)=0$. So Lemma E2 applies with $A_0$, and gives $`\mathsf{P}_Q`$ of degrees below $(k,d_Q)$.

Call a row or column *good in a component* if it equals the restriction of that component's $\mathsf{P}$, and *good* if this holds in all $s+2$.

*The chosen columns are good.* Take a bad column, and pick a component in which it is bad, the last one only if the column is good for (T2). At least $a-e_Y$ rows are good in that component, and the column's polynomial agrees with the correct one on at most $d_Q-1$ of them. So the column fails on at least $a'$ rows. Now put $\mu=k-1+e_X$ and $\nu=d_Q-1+e_Y$. Condition (ii) says that $(b-\mu)a'>\mu\nu$, with both factors on the left positive. As $k,d_Q\ge 2$, we have $\mu\nu\ge(e_X+1)(e_Y+1)>F$, and so $`F<(b-k+1)a'`$. Hence at most $b-k$ columns fail $a'$ times or more, and the $k$ chosen columns are good.

*Enough rows are good.* Take a row that is bad in some component. The polynomial $A_j$ used there vanishes identically on at most $e_X$ columns, and at most $F/a'$ columns are bad. So at least $b-b'$ columns are good in this component, and for (T2) too if it is the last. The row fails on at least $b-b'-k+1>0$ of them. By (iii), at least $d_P$ rows are good.

*Good rows hold the extracted bits.* For $`p<k`$ put $`W_{p,u}^{*}=\sum_r\mathsf{b}_r^{*}[p,u]\lambda_r`$. It has degree below $d_W$, and for $`p<k_0`$ its value at $h_l$ is $`w_l^{*}[p,u]`$. Let $y$ be a good row, and read $`W_{p,u}(y)`$ as 0 for $p\ge k_0+t_c$. Write $`W_{p,u}(y)-W_{p,u}^{*}(y)=\sum_{u'}\epsilon_{p,u,u'}\beta_{u'}`$ with bits $\epsilon$. Equation (T1) holds at the $k$ chosen columns, since in each component both sides are values of the same $\mathsf{P}$. So for each $u'$ the polynomial $`\sum_pX^p\sum_u\epsilon_{p,u,u'}\beta_u`$ has $k$ roots, and $\epsilon=0$.

*The bits are a witness.* For $`p<k_0`$, the coefficient of $X^p$ in $`\mathsf{P}_V`$ agrees with $`\mathrm{Out}_p(W^{*})`$ on the good rows. Both have degree below $d_W$, so they are equal. For claimed $p$, the coefficient of $X^p$ in $`I+Z\mathsf{P}_Q`$ agrees with $`\Phi_p(W^{*},\mathrm{pub})`$ on the good rows. Both have degree below $d_P$, so they too are equal. At $Y=h_l$ this is the relation. ∎

### The error of the test

Imagine revealing the challenge columns one at a time, and keeping only the rows that have passed with all of them so far. While many rows survive and they yield no witness, Lemma E3 says that many of their crossings fail. So the next column is likely to eliminate a good share of them. In the end few should be left, and the verifier accepts only if all $t_r$ challenge rows are among those few.

**The extractor** reads the whole table and the challenge. Let $N_j$ be the set of rows of $`\mathcal{D}_Y`$ that pass with the first $j$ challenge columns. For each $`j<t_c`$, it interpolates from the $k$ columns of $`\mathcal{D}_X`$ with fewest failures on $N_j$, breaking ties in a fixed order, and outputs the result if that is a witness. It tests $n_Xn_Y$ crossings, at most $2^{31}$ for the shapes below.

**The recursion.** Let $S(a,b)$ be 1 plus the largest $F$ for which some $e_X,e_Y$ meet (i) to (iii), or 0 if there is none or $a=0$. So $a$ rows and $b$ columns that yield no witness have at least $S(a,b)$ failures. We share these out among the columns, and think of $g_b(a)$ as the number of rows that the $b$-th best column eliminates. Formally, for $0\le a\le n_Y$ take any reals $`g_1(a),\ldots,g_{n_X}(a)`$ with $`\sum_{i\le b}g_i(a)\le\max_{b''\le b}S(a,b'')`$ for all $b$. Then take functions $`\mathcal{V}_i`$ on $`\{0,\ldots,n_Y\}`$ with

```math
\mathcal{V}_0(a)\ge(a/n_Y)^{t_r},\qquad\mathcal{V}_{i+1}(a)\ge\frac{1}{n_X}\sum_{b\le n_X}\hat{\mathcal{V}}_i\big(a-g_b(a)\big),
```

where $`\hat{\mathcal{V}}_i\ge 0`$ is convex and nondecreasing on the reals, and at least $`\mathcal{V}_i`$ on $`\{0,\ldots,n_Y\}`$. The value $`\mathcal{V}_i(a)`$ will bound a cheater's success with $a$ rows left and $i$ columns to come.

**Theorem E (soundness of the grid).** For every statement and every table, the probability over the challenge that the verifier accepts and the extractor outputs no witness is at most $`\mathcal{V}_{t_c}(n_Y)`$. In particular, a false statement is accepted on a set of challenges that the table fixes, of density at most $`\mathcal{V}_{t_c}(n_Y)`$.

*Proof.* Start from a set $N$ of rows and draw $i$ columns, shrinking $N$ to the passing rows after each. Let $\pi_i(N)$ be the probability that interpolation fails on each set met before a draw, and that $t_r$ uniform rows all lie in the last set. The theorem concerns $`\pi_{t_c}(\mathcal{D}_Y)`$. We show $`\pi_i(N)\le\mathcal{V}_i(|N|)`$ by induction, the case $i=0$ being clear.

Let $a=|N|$, and let interpolation fail on $N$, since otherwise $`\pi_{i+1}(N)=0`$. Sort the columns' failure counts on $N$ as $`f_1\le\ldots\le f_{n_X}`$, in the extractor's order. For $b\ge k$, its $k$ columns have fewest failures among the first $b$. Conditions (i) and (iii) stay true when $F$ decreases, so Lemma E3 gives $`\sum_{j\le b}f_j\ge S(a,b)`$. For $`b<k`$ we have $S(a,b)=0$ by (ii). These sums grow with $b$, so $`\Delta_b=\sum_{j\le b}(g_j-f_j)\le 0`$ for all $b$.

By induction, $`\pi_{i+1}(N)\le n_X^{-1}\sum_b\varphi(f_b)`$, where $`\varphi(t)=\hat{\mathcal{V}}_i(a-t)`$ is convex and nonincreasing. It remains to replace $f_b$ by $g_b$. Let $\sigma_b$ be the right derivative of $\varphi$ at $f_b$, and $`\sigma_{n_X+1}=0`$, so that $`\sigma_1\le\ldots\le\sigma_{n_X+1}`$. Then $\varphi(g_b)\ge\varphi(f_b)+\sigma_b(g_b-f_b)$, and summation by parts gives $`\sum_b\sigma_b(g_b-f_b)=\sum_b\Delta_b(\sigma_b-\sigma_{b+1})\ge 0`$. ∎

### Zero knowledge

The masks are just large enough for one challenge. Each wire has $t_r$ random values to cover the opened rows, and each polynomial in $X$ has $t_c$ random coefficients to cover the opened columns.

**Lemma E4 (perfect special honest-verifier zero knowledge).** For every challenge, the opened rows and columns of an honest table have the same distribution for all witnesses, and it can be sampled efficiently from the statement.

*Proof.* Add points until there are $t_r$ distinct rows and $t_c$ distinct columns, which only enlarges the view. The matrix $`\mathsf{X}=(x^{k_0+j})_{x,\,j<t_c}`$ is invertible, as the $x$ are distinct and nonzero. Draw the prover's randomness in five groups. Given the earlier groups, each makes one part of the view uniform.

1. For $`p<k_0`$, the wire $`W_{p,u}`$ is a fixed polynomial plus $Z$ times a uniform polynomial of degree below $t_r$. So its row values are uniform.
2. For each $r$, the bits with $p\ge k_0$ form $t_c$ uniform symbols. Through $\mathsf{X}$ they make the entries $U_r(x)$ uniform.
3. For each $h\in\mathcal{H}^{+}$, the values $\tau_j(h)$ make the entries $V(x,h)$ uniform.
4. For free $p$ outside $[k_0,k_0+t_c)$, the polynomial $\theta_p$ is one fixed by earlier groups, plus $Z$ times a uniform polynomial of degree below $d_Q\ge t_r$. So its row values are uniform.
5. For each $h'\in\mathcal{H}'$, the values $`\theta_{k_0+j}(h')`$, for $`j<t_c`$, make the entries $\Psi(x,h')$ uniform.

What remains in row $y$ is $`W_{k_0+j,u}(y)`$, $\tau_j(y)$ and $`\theta_{k_0+j}(y)`$, for $`j<t_c`$. By Lemma E1 these satisfy (T1), (T2) and (T3) at the $t_c$ columns. Those are linear systems with matrix $\mathsf{X}$, in the case of (T1) one for each coordinate of the right factor, and their other terms follow from the statement and the five parts. So the simulator draws the five parts uniformly and solves for the rest. ∎

A second challenge on the same table would give up to $st_r$ binary equations in the $m$ bits of each wire, so a table must be opened only once.

### Shapes and costs

Rows grow with the number of wires, and most of BLAKE3's wires come from additions, half of which add three words. Gates of degree 3 can check such a sum from its result alone, with no wires for carries or for a partial sum.

**Lemma E5 (three-operand adder, degree 3).** Let $\mathsf{a},\mathsf{a}',\mathsf{a}'',\mathsf{o}$ be $n$-bit words. Over $GF(2)$ put $`\mathsf{s}_i=\mathsf{a}_i+\mathsf{a}'_i+\mathsf{a}''_i`$, $`\mathsf{j}_0=0`$, $`\mathsf{j}_{i+1}=\mathrm{maj}(\mathsf{a}_i,\mathsf{a}'_i,\mathsf{a}''_i)`$ and $`\kappa_i=\mathsf{o}_i+\mathsf{s}_i+\mathsf{j}_i`$. Then $\mathsf{o}$ is the sum of the three words modulo $2^n$ if and only if $\kappa_0=0$ and $`(\mathsf{o}_i+\mathsf{j}_i)(\mathsf{o}_i+\mathsf{s}_i)+\kappa_i=\kappa_{i+1}`$ for $`i<n-1`$.

*Proof.* Three bits sum to their parity plus twice their majority, so the sum of the words is $\mathsf{s}+\mathsf{j}$ modulo $2^n$. The left side of the gate is $`(\kappa_i+\mathsf{s}_i)(\kappa_i+\mathsf{j}_i)+\kappa_i=\mathrm{maj}(\mathsf{s}_i,\mathsf{j}_i,\kappa_i)`$. So the equations say that $\kappa$ is the carry sequence of $\mathsf{s}+\mathsf{j}$, which holds exactly when the $`\mathsf{o}_i=\mathsf{s}_i+\mathsf{j}_i+\kappa_i`$ are the digits of that sum. ∎

[Our wallet](../../code/short-proofs/single-challenge-proofs/grid) takes $s=16$ and $D=3$, with one call per lane. A lane has 257 words of wires, 224 of them for the sums, and $k_0=528$. One route passes two 256-bit values, the second of which stays fixed through a spend, from each lane to the next, so there are no windows. The larger shape has 20 spends in place of two. We [evaluate the recursion](../../code/short-proofs/single-challenge-proofs/counts/grid_bound.c) at every integer $a$, in floating point with a small margin for rounding.

The costs are for a table committed with hash trees. These use TurboSHAKE's permutation, the 12-round Keccak of [Bertoni et al.](https://eprint.iacr.org/2023/342), and we count the permutations that check one body, each of which absorbs 136 bytes. The challenge comes from a digest of 32 bytes, with $g=12$.

| BLAKE3 calls $m$ | $k$ | Rows opened | Columns opened | $-\log\mathcal{V}$ | Table | Upload | Permutations | Wallet | Check |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 74 | 557 | 17 of 64,512 | 29 of 32,768 | 129.3 | 1.17 GB | 0.38 MB | 3,083 | 0.42 s | 16 ms |
| 74 | 556 | 23 of 16,384 | 28 of 16,384 | 128.1 | 0.31 GB | 0.49 MB | 3,933 | 0.12 s | 22 ms |
| 722 | 552 | 27 of 64,512 | 24 of 32,768 | 128.9 | 1.35 GB | 0.68 MB | 5,375 | 0.65 s | 47 ms |

A row holds every wire of a lane, about 17 kB, so the upload grows slowly with the number of calls but never gets small. A smaller table is faster to encode, but more of its rows must be opened.

The bound is close to tight. If the relation lets a cheater choose the error at one position in every lane, it can make $d_P-1$ rows of our table pass with every column, and then wins with probability $((d_P-1)/n_Y)^{t_r}$. For all three shapes the bound is within 6 bits of that.

### Committing to the table: a sketch

The wallet makes every row and column a salted leaf of a hash tree with 512-bit nodes. The first message holds ctx, the statement, the top nodes and the nonce, and the challenge comes from its digest. The digest must cover the statement and the top nodes, because Theorem E fixes the statement and the table before the challenge is drawn. Our oracle reads only ctx and the digest, so Check must test that the first message holds the ctx and the statement that validators supply. The response is the openings. The table is then bound only computationally. So the first message no longer fixes the bad challenges, Section C does not apply, and no theorem covers the 32-byte digest. We sketch what a proof would need.

**Recovering the table.** With an interactive challenge the scheme is [Kilian](https://doi.org/10.1145/129712.129782)'s protocol, which [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334) prove sound against quantum provers for any collapsing hash, and for which [another page](../quantum-proofs/quantum-kilian-rewinding.md) counts the runs. With a digest, a quantum reduction would likewise fill in the table by rewinding the prover, and then use Theorem E. Theorem H1 of [the page on two-challenge proofs](../recursion/registered-escrow-leaves.md) gives such a procedure. It takes on the order of $n^{2.5}$ tests for $n=n_X+n_Y$ leaves, and is stated for $n\le 2^{16}$, which only our second shape meets. A one-challenge variant of [filling without state repair](../quantum-proofs/table-filling-extraction.md) should make this linear in $n$, up to logarithms. In that page's worked example, which has two rounds, the theorems ask for tree nodes of about 400 bits and round digests of about 210. At those widths they cover only provers that are accepted with probability 0.45.

**An encrypted witness.** Neither procedure for a digest extracts straight-line. They bound the acceptance of statements that an efficient test can recognize as false, and one cannot tell by looking at a payment whether the note that it spends exists. So the first message must also encrypt the witness, under a key that the security proof can plant, in such a way that every accepted proof decrypts correctly. As in Section B, nobody would hold a trapdoor for the real key. Proving the encryption would add to the costs above, and the grid would then also rest on the security of its encryption scheme.

**Privacy.** With true randomness and a public random matrix, salts can make the leaves statistically hiding, as in Lemma 11 and Theorem F1 of [the page on two-challenge proofs](../recursion/registered-escrow-leaves.md). Lemma E4 should then give witness indistinguishability for every hash function, at distance $\sqrt{2N'n2^{512-768}}\approx 2^{-100}$ for $N'=2^{37}$ proofs and 768-bit salts. But that hides nothing when the witness is unique, and it is vacuous once the first message holds a ciphertext of the witness.

## F. The prover's randomness, and the gap in zero knowledge

Each of our schemes hides its witness for one challenge only. In the lane scheme, subtracting two responses to the same first message cancels the masks, and leaves $e$ linear equations in the $k$ vectors $r_j$. With 162 equations and 74 lanes, [solving them](../../code/short-proofs/single-challenge-proofs/lanes/lifts.py) opens every wire commitment. The masks of scalar folds cancel in the same way, and we have just seen the grid's leak. So even a wallet that is cloned, or rolled back to an earlier state, must never answer twice.

**The randomness rule.** In all three schemes, the prover derives all the randomness of an attempt, salt included, with a pseudorandom function. The key comes from the wallet's seed, or from the witness if proving is delegated. The input is 64 fresh bytes and everything else that shapes the proof: ctx, st, the statement fields moved into $m$, the witness, the software's build and the attempt number.

The rest must be deterministic, samplers and tests included. The nonce is the least one that meets the format and gives an answerable challenge, even if the search runs in parallel. An abort starts a new attempt, and no first message is cached. Integer arithmetic gives the same result on every machine. Floating point does so only for one binary, with the same libraries, processor features and rounding modes, so a prover that uses it must count all of these as its build. Validators have no such remedy. The expansion of an answer of $G$ into a challenge, and every test in Check, must give one result on all machines, or an attacker could grind for an answer on which two validators disagree. So consensus has to fix that arithmetic exactly, with any tables as integer constants. Our lane wallet and verifier compute the tables of the challenge sampler in floating point when they start, and round commitments in floating point in Check.

The grid's wallet computes in integers only, and takes a fixed string for the build. That string must change with every change to what the program computes. The two lattice wallets use floating point to build their sampling tables, to settle the Gaussian coins that are not close, and to test whether a challenge is answerable, and the lane wallet also uses it to reduce and round commitments. The integer steps named in Sections D and G are the close coins and the test of $\tau_0$, and the margins of the other coins and tests absorb rounding errors. But when the input repeats, two machines that round differently could reuse masks in two different first messages, or disagree on the least nonce and answer one first message twice. So [their build](../../code/short-proofs/single-challenge-proofs/common/format.h) includes a digest of the program's file, the files of the libraries it has loaded, the processor's model and features, which of these the system has enabled, the rounding modes, and the setting that overrides the C library's choice of routines. Clones that differ in any of these draw unrelated randomness. For the others, we assume that these data determine every floating-point result.

**Lemma F1 (clones and rollbacks).** Replace the pseudorandom function by a random one. Then any two attempts, including those by clones or after a rollback, either give the same output or use independent randomness.

*Proof.* The output of an attempt is determined by the function's input, its value there and the oracles. So equal inputs give equal outputs, and distinct inputs have independent values. ∎

Pseudorandomness justifies that replacement only for a key that is independent of the input, which excludes delegated provers. The lemma also takes the prover to compute correctly. If the fresh bytes repeated and a fault changed the challenge, our prover would answer twice, as in the attack of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) on deterministic lattice signatures. Separately, the responses of the two lattice schemes are malleable, so one digest has many accepted bodies, and bodies must stay out of transaction identifiers.

Deriving the randomness also adds to the error of zero knowledge. Theorems B8 and D7 and Lemma E4 take the randomness as uniform, while our wallets expand it from a 32-byte key for each attempt. With a random oracle for the expansion, and $q_H$ quantum queries to it, the argument for [seeded randomness](../quantum-proofs/quantum-query-pcd.md#seeded-randomness) adds about $2q_H\sqrt{N'2^{-256}}$ for $N'$ attempts. At $q_H=2^{64}$ that is $2^{-63}$ for one attempt, far above the statistical terms, and about $2^{-42}$ for a year of $2^{40.5}$ proofs.

### What is open

We have proved zero knowledge for a challenge that is fixed in advance. For the non-interactive proof, a simulator must program $G$ to return that challenge at the point $(\mathrm{ctx},\mathrm{st},\mathsf{d})$. [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) show that a quantum attacker does not notice, provided that the point is hard to predict. For $R$ proofs and $q_G$ queries their bound is about $R\sqrt{q_Gp}$, where $p$ is the probability of the likeliest point.

The attacker may know the statement in advance, so that unpredictability has to come from the digest. The block proof evaluates $h$, so we cannot treat it as an oracle, and would need a further assumption about it. Suppose that two digests for one statement collide with probability $2^{-232}$, as 29 uniform bytes do. Then the points of probability above $2^{-176}$ have a total weight of at most $2^{-56}$, and we can set them aside, which costs $2^{-15.5}$ over a year of $2^{40.5}$ proofs. With $2^{64}$ queries, programming one point for each proof would cost about as much again, or at most about $2^{-14}$ in all.

That is one step of a proof. The simulator must also account for the search for a nonce, and for aborts, which in scalar folds add a bias of the kind that [Devevey et al.](https://eprint.iacr.org/2023/245) analyze. We leave open both zero knowledge and simulation soundness of the non-interactive proofs against quantum attackers.

To avoid relying on the digest, one might program $G$ on the whole prefix $(\mathrm{ctx},\mathrm{st})$. That needs 256 fresh bits in a statement that is proved only once, so the wallet would have to keep state. Either way, privacy would be computational, since the bodies of lanes and scalar folds commit to the whole witness. Theorems B8 and D7 charge one Module-LWE term for each commitment, or about $2^{47}$ terms per year.

Hiding the wires has block size 638 in the first shape of Section G, or quantum work $2^{169}$, and the attacker and a year's wallets take $2^{65}$ steps together. If that work is time over advantage, the terms of a year sum to $2^{-57}$. If it is time over advantage squared, as in the digest table, each term is about $2^{-52}$, and they sum to $2^{-46}$ for one proof and to $2^{-5}$ for a year. On that reading a year's sum of $2^{-20}$ needs a block size of about 750, and scalar folds, at 894, reach $2^{-39}$.

## G. Parameters and costs

### The length of the digest

Theorem C3 turns an attacker with success $b'$ into a collapsing gap of about $(b')^2/q_G$, and its extension into a gap of order $b'$, at the price of a much longer second stage. The digest must be long enough to rule out such a gap within the reduction's running time, and that time includes the honest parties. A year at 50,000 proofs per second is $2^{40.5}$ proofs. We allow each $2^{26}$ steps, for the wallet, the block proof's prover and its extractor. At the speed of one try in the grinding, that is 2.4 s, of which the wallet uses a fifth. The other 1.9 s, for proving a body's check and extracting it, are 26 times the 73 ms that the check takes outside a circuit. With the attacker's $2^{64}$ steps, $T=2^{66.75}$. We count every step as a query, so $q_G=T$, and $\tau$ is negligible.

For $`\mathrm{cl}_h`$ we treat $h$ as a random function with $\sigma_h$ output bits, which is heuristic for any named hash. Lemma Y(b) of [the page on segments](../quantum-proofs/quantum-ledger-reductions-segments.md) then bounds the gap by $\beta^2+6\beta u+3u^2$, where $\beta^2$ is about $\frac{4}{3}t_1^3/2^{\sigma_h}$ and $u^2$ is about $3t_2^2/2^{\sigma_h}$. Theorem M(b) of [the page on sponges](../quantum-proofs/sponge-collapsing-bound.md) has the same shape for a sponge, with a further term that sets the cube of the whole time against the capacity. A capacity of 360 bits leaves the width for $2^{-20}$ below unchanged, and the TurboSHAKE256 of our wallets has 512.

The table gives [the least width](../../code/short-proofs/single-challenge-proofs/counts/digest_table.py) that bounds $b'$, for $c=1$, 3 and 8 hash calls per step, at $\varepsilon=2^{-153.8}$. The extension takes the best length $L$. Grinding with $g=12$ and $g_h=g_s=10$ leaves 20 bits unsent. The prehash gets a twentieth of the main term, and the last column is the strength that each of its two LWE instances must then have at $c=8$, as the logarithm of time over advantage squared.

| Reduction | Bound on $b'$ | Width $\sigma_h$ | Bytes sent | Prehash strength needed |
| --- | --- | --- | --- | --- |
| Extension | $1/2$ | 205, 209, 213 | 24, 24, 25 | 120 |
| Extension | $2^{-10}$ | 221, 224, 227 | 26, 26, 26 | 146 |
| Extension | $2^{-20}$ | 240, 243, 246 | 28, 28, 29 | 180 |
| Extension | $2^{-25}$ | 250, 253, 256 | 29, 30, 30 | 198 |
| Theorem C3 | $1/2$ | 270, 275, 279 | 32, 32, 33 | 223 |
| Theorem C3 | $2^{-10}$ | 288, 293, 297 | 34, 35, 35 | 259 |
| Theorem C3 | $2^{-20}$ | 308, 313, 317 | 36, 37, 38 | 299 |

Our lane wallet takes $\sigma_h=252$, which fills 29 bytes and gives $b'\le 2^{-23.2}$ at $c=8$. A block proof with round error $2^{-160}$ and 256-bit digests has $\kappa_S\le 2^{-23.9}$ by Lemma C4, at $T'=T$. The other terms of Theorem C3 are far smaller at the lattice sizes below, so $b$ is below $2^{-22}$. Honest work dominates $T$, so the bound hardly improves for an idle attacker. At $2^{-20}$, each doubling of $T$ adds 3 bits to the extension's width. If a proof needs $2^{30}$ or $2^{34}$ steps in place of $2^{26}$, the same digests and round error bound $b$ by $2^{-15.7}$ or $2^{-8.1}$, most of it from $\kappa_S$. At $2^{38}$ steps they no longer rule out even odds.

The extension gains because the hash bound is mild in $t_2$, which reaches $2^{106}$. [Unruh](https://eprint.iacr.org/2015/361) (Lemmas 32 and 33) bounds the advantage against a random function by $1251t^3/2^{\sigma_h}$, for the total time $t$. Under that bound the extension's row for $2^{-20}$ needs between 318 and 327 bits.

No width lets Theorem C3 give better than its term $4(q_G+1)^2\,2^{-g}\varepsilon$, which is $2^{-30.3}$, or the extension better than roughly $2^{-27.9}$. Theorem C3 does not cover the other two wallets, whose errors would be too large for a bound like that of the lanes. At $\varepsilon=2^{-133.6}$ or $2^{-129.3}$ the same term is $2^{-10.1}$ or $2^{-5.8}$, and the extension gives at best about $2^{-7.7}$ or $2^{-3.4}$, at any width. An error like that of the lanes costs them little upload. We compute $2^{-153.6}$ and 2.50 MB for [scalar folds](../../code/short-proofs/single-challenge-proofs/counts/fold_shape.out) with $\ell=16$, and $2^{-153.9}$ and 0.44 MB for [the grid](../../code/short-proofs/single-challenge-proofs/counts/grid_bound.out)'s first shape with 20 rows and 32 columns opened.

### Lane shapes

A lane is one BLAKE3 call in $H=8{,}192$ wires: 512 for the message, 256 for the value that arrives from the previous lane, 256 for a second value that a spend shares between its first calls, and 7,168 for the results of the sums. The adder of Lemma E5 needs no other wires, so $D=3$. [The layout](../../code/short-proofs/single-challenge-proofs/lanes/layout.h) has 7,936 gate equations, which make 49 constraints, and two families with two glue constraints each.

[A script](../../code/short-proofs/single-challenge-proofs/counts/lane_shapes.py) computes the widths, bounds and sizes, with $d=128$. One prime $Q$ serves as every modulus, and the table shows it with the scales $\Delta$ and $\Delta'$ divided out. We built the first shape, whose body [has 2.99 MB](../../code/short-proofs/single-challenge-proofs/lanes/wallet.out), about 1% more than the script's estimate. The second is the variant of Section B.5, and the third stands for eight spends.

| Calls $k$ | Protocol | $D$ | $\log Q$ | $\log(Q/\Delta)$ | $n$ | $m_0$ | $k'$ | $V$ | $H'$ | $\log(Q/\Delta')$ | $n'$ | $-\log\varepsilon$ | Upload, computed |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 74 | B.2 | 3 | 43.8 | 28.4 | 1,920 | 1,664 | 25 | 12 | 330 | 41.8 | 17 | 153.8 | 2.95 MB |
| 74 | B.5 | 6 | 44.9 | 30.5 | 2,048 | 1,920 | 25 | 21 | 771 | 42.9 | 17 | 153.0 | 3.34 MB |
| 290 | B.2 | 3 | 44.9 | 29.0 | 1,920 | 1,920 | 58 | 20 | 550 | 42.9 | 17 | 151.8 | 9.01 MB |

Over half of the body is the rounded commitments to the lanes, at 15 bits for each wire and 24 for each of the other $n$ entries, so the upload grows almost in proportion to the statement.

For zero knowledge we take $\eta=5.39$, so that the smoothing error $`\epsilon=\rho_{1/\eta}(\mathbb{Z}\setminus 0)`$ of Theorem B8 is $2^{-130.7}$. The statistical term of Theorem B8 is then $2^{-107}$, $2^{-106}$ and $2^{-105}$ for the three shapes. The masks are sized for a challenge matrix whose operator norm is 1.04 times its typical value. Check tests $\tau_0$ in fixed point, with a margin of $2^{-10}$ that only rejects more. In the first shape $\Delta=2\Delta_1$, $\Delta'=4$ and $`\Delta'_1=1`$.

The wallet takes 0.34 s before grinding. Grinding needs $1.13\cdot 2^{22}$ tries on average, or 0.17 s, and 4.6 times that at the 99th percentile. An abort or an unanswerable challenge costs another grind, and neither occurred in 101 proofs.

### Lattice sizes

We chose the ranks to reach the BKZ block size of ML-DSA-65, which [the core-SVP estimate](../../conventions.md#lattices) puts at 624 for LWE and 638 for SIS. [The same estimate](../../code/short-proofs/single-challenge-proofs/counts/lattice_sizes.py) gives the following for our instances. The one that hides the ring commitments is omitted, since its rank $H'$ is far larger than $n'$.

| Instance | Block size |
| --- | --- |
| Lanes: the two planted keys, and hiding of the wires | 638 to 714 |
| Lanes: the two levels of the prehash | 2,005; 1,661 |
| Scalar folds: encryption row; hiding; Module-SIS | 633; 894; 1,023 |

The prehash has $n_1=4{,}096$ and $n_2=512$. In both lattice wallets the first key has rank 1 in degree 4,096, so its instance is Ring-LWE, and the second has rank 2 in degree 256. For lanes, the first input has 2.6 million entries and norm $2^{30.8}$, and the second has 61,440 digits of three bits. Lemma C2 then gives noise $\varsigma_1=2^{10.1}$ and $\varsigma_2=2^{31.7}$, so the terms $4M_i\exp(-\pi^2\varsigma_i^2)$ are negligible. Reading block size $\mathsf{b}$ as quantum work $2^{0.265\mathsf{b}}$, both levels exceed 400 bits, more than any row of the digest table needs. Larger ranks here cost the upload nothing, since the verifier recomputes $x_2$. The hash $h$ reads 3 kB.

## H. Lean, code and related work

[Lean](../../lean/short-proofs/single-challenge-proofs) proves the soundness of the grid's test, and the main lemmas behind the soundness of the other two schemes. It does not model running time, oracles, hardness assumptions or zero knowledge, so Theorems B8, C3 and D7 and Lemmas C2, C4 and E4 are on paper only.

- For the grid, Lean defines the relation, the table, the test and the extractor as in Section E. It proves Theorem E for every solution of the recursion (`GridTest.Grid.soundness`), along with the Fact and Lemmas E1, E2, E3 and E5. The values of $\mathcal{V}$ in the table of shapes are computed by the program.
- For lanes, it proves Lemma B3, with $e\le 227$ in its second range, and its counterpart in Lemma B9. It proves Lemma B5 at $\ell=163$, for challenges at which both ring responses are small, and assumes no bound on Gaussian sums. Of Lemma B1 it has the readings and the quotients. Of Theorem B6 it has the count of roots in (a), and the bound $2^{-e}$ for weights under a uniform key in (b). Lemma B2 and the assembly of Theorem B6 are on paper. The gap between the two bounds of Lemma C1 is proved for projectors and isometries of a real inner-product space.
- For scalar folds, it proves the two bounds of Theorem D5 for a scheme with any quadratic forms whose rows are checked on the joined fold, and instantiates this as the two-field variant at our parameters. There the extractor returns a solution, or openings that meet (R2) and on whose combinations all the forms vanish, given the bound of Lemma D8. Lemma D3, which leads from there to (R1), (R3) and (R4), is a separate theorem. Lean also has Lemma D2, the identities of Lemma D4, the cross terms of $M_0$ and the last step in Lemma D1, and the rounding in Lemma D6.

The [code](../../code/short-proofs/single-challenge-proofs) has the three wallets and verifiers, with tests that plant false witnesses and read the witness through planted keys. It also runs the lane scheme as a toy with $\ell=13$. Two experiments show why small rules of that scheme matter. If one family has two selectors, an unbounded prover can pass a false constraint at every point that we tried. And if we lift to power-basis classes in place of even ones, the response reveals which of two witnesses was used.

The planted key is a relative of the lossy keys with which [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) prove Fiat–Shamir signatures secure against quantum attackers. It is closer still to [Katsumata's](https://eprint.iacr.org/2021/927) extractable commitments, which give lattice proofs a straight-line quantum extractor. Hiding a test's randomness in the reference string is known from pairing-based proofs, in the work of [Jutla and Roy](https://eprint.iacr.org/2013/670) and of [Fauzi, Lipmaa, Pindado and Siim](https://eprint.iacr.org/2020/652). [Osadnik and Seiler](https://eprint.iacr.org/2026/2103) also reach a binary field through a ring in which 2 stays prime, and also do without differences of challenges that are invertible modulo the commitment's modulus, needing them invertible only modulo 2. [Hwang, Seo and Song](https://eprint.iacr.org/2024/306) mask a polynomial commitment without rejection sampling, as we do in Section B.4. Collapsing of lattice hashes is studied by [Liu, Montgomery and Zhandry](https://eprint.iacr.org/2022/1620) and by [Jackson, Miller and Wang](https://eprint.iacr.org/2023/1968).

Scalar folds belong to a long search for good challenge sets, by [Lyubashevsky and Seiler](https://eprint.iacr.org/2017/523), [Baum and Lyubashevsky](https://eprint.iacr.org/2017/759), [Attema, Cramer and Xing](https://eprint.iacr.org/2019/1200), [Albrecht and Lai](https://eprint.iacr.org/2021/202), and [Klooß, Lai, Nguyen and Osadnik](https://eprint.iacr.org/2024/1972). The first phase of Theorem D5 is the coordinate-wise extraction of [Fenzi, Moghaddas and Nguyen](https://eprint.iacr.org/2023/846), who trace it to [Baum et al.](https://eprint.iacr.org/2018/560) and also treat its Fiat–Shamir form for classical provers. Their theorems take lines through one accepted challenge, and our second phase starts from a new one. [Wei et al.](https://eprint.iacr.org/2026/494) check consistency across two moduli, and [Cini, Malavolta, Nguyen and Wee](https://eprint.iacr.org/2024/281) extract from an interactive lattice proof against quantum provers. On the side of the grid, [Arnon, Chiesa and Yogev](https://eprint.iacr.org/2023/1062) give another test of bivariate polynomials with high soundness.

Elsewhere in these notes, [unreduced lattice folds](../recursion/unreduced-lattice-folds.md) give another lattice proof with one challenge, against classical provers. We also try wallet proofs with [two challenges](../recursion/registered-escrow-leaves.md) and with [three](three-coin-bit-iop.md).
