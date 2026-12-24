# The product lane: checking a hidden ML-DSA signature in a binary-field proof

[Tachyon](../../01-tachyon.md) authorizes a spend with a curve signature under a rerandomized key, so that two spends by one owner cannot be linked. One [route to the same privacy without curves](../../04-signing.md) is to sign with an ordinary scheme, such as ML-DSA (FIPS 204), and check the signature *inline*, inside the proof that the wallet makes anyway. Neither the key nor the signature is ever shown.

The obstacle is arithmetic. Our hash-based proofs work over [binary fields](../../06-short-proofs.md), where hashing is cheap but $1+1=0$. ML-DSA works modulo the prime $q=8380417$. The direct way to bridge the two is to build adders out of bits, and commit to all their carries. The *product lane* is a way around the carries, which adds integers in the exponent of a binary field. It makes the circuit that checks a signature about three times smaller, not counting the hash of the key, and we argue that the wallet's proof stays sound and hiding with it in place. The proof's size hardly moves, because it grows slowly with the circuit. The second half of the page applies the same idea to a proof that checks a signature and nothing else.

## Adding in the exponent

A binary field does add integers, whenever it multiplies two powers. Let $g$ generate the multiplicative group of the field with $2^{64}$ elements, and suppose that three hidden bits should satisfy $3b_1+4b_2+5b_3\equiv 0\pmod 7$. The prover supplies the quotient, one more bit $k$, and shows that

```math
g^{3b_1}\,g^{4b_2}\,g^{5b_3}=g^{7k}.
```

The exponents are far below the order of $g$, so the powers are equal only if the integers are. And each factor is an affine function of its bit: for example, $g^{3b_1}=1+b_1(g^3+1)$. The congruence has become an equality between two products of affine forms. Sumcheck can verify that without a commitment to any partial product, and there are no carries.

[Binius64](https://www.binius.xyz/blueprint/) checks integer multiplication in the exponent, and [Bloemen et al.](https://eprint.iacr.org/2026/2141) use the idea in BitZ to reach arbitrary rings from a binary field. They also describe Soukhanov's Fields-Witch, which commits over $\mathrm{GF}(2^{127})$ and opens in the exponent, modulo the prime $2^{127}-1$. Our question is how to add in the exponent when the proof must be short and the witness must stay hidden.

## Inside the wallet proof: the product lane

We start from [our proof system for BLAKE3 circuits](../short-proofs/blake3-leaf-proof.md), the *base proof*. A *lane* is a further family of constraints that it checks on the same committed witness. Each constraint of the product lane equates two products of up to 40 factors, which is enough to apply a $4\times 4$ matrix modulo $q$. Each factor is a linear form in the witness bits, and the tables of coefficients are fixed with the circuit. Two layers of sumcheck verify all the constraints, with no second commitment.

A sumcheck ends by revealing evaluations that depend on the witness. To mask them we add two dummy constraints, each with a zero factor on both sides. They say $0=0$ whatever else is in them, so we can fill them with random values.

At our sizes the lane leaves the base proof's bound on knowledge soundness unchanged, against classical and quantum attackers in the random-oracle model (Theorem 1 and Corollary 1). With true randomness, the proof also stays statistically witness indistinguishable (Theorem 2 and Corollary 1). Product constraints express linear and bilinear congruences with no range checks on intermediate values (Corollary 2), and they express ML-DSA's ring equation $Az+ct=w$ exactly (Lemma 9).

The cost depends on the matrix $A$. A *standard key* has its own, which identifies the signer and must be hidden. With a *shared matrix*, everyone uses the same public $A$. That is cheaper, but departs from the standard's key generation. Here are wallet proofs for two inputs and two outputs, with one ML-DSA-87 check:

| Signature check | Its circuit, in blocks | Proof (kB) | Prove (ms) | Verifier's hash calls |
|---|--:|--:|--:|--:|
| None | | 66 | 118 | 1,131 |
| Shared matrix, adders | 535 | 78 | 220 | 1,344 |
| Shared matrix, product lane | 166 | 77 | 185 | 1,301 |
| Standard key, adders (untuned) | 1,020 | 90 | 345 | 1,552 |
| Standard key, product lane | 224 | 88 | 284 | 1,504 |

A *block* is the room that one hash call takes in the circuit. That column alone leaves out the hash of the key, which is the main reason that a standard key costs more: with the lane it takes 738 further blocks, against 94 with a shared matrix. Times are for [the code](../../code/shared/signature-rows) on one core. With ML-DSA-65 the lane's proofs take 76 and 82 kB.

So the circuit shrinks a great deal and the proof very little. Proof size grows slowly with the circuit, and the lane's own messages take about 5 kB. The gain in time is modest: across the proofs in Section H's table, the lane takes 0.75 to 0.99 times as long as adders. The last column matters to a *merge proof*, which verifies wallet proofs inside its own circuit. There the gain is smaller still, from nothing to 9% of the time to merge. Section H has the measurements.

## Beside the wallet proof: a stand-alone proof

How small can a proof be if it has only this one job? ML-DSA signs a digest $\mu$ of the public key and the message. The *stand-alone proof* of Sections E and F reveals $\mu$, and shows that its prover knows a key, a message and a valid signature behind it. It first compresses the ring equation to one random equation, and only then goes into the exponent. So the arithmetic needs almost no committed intermediate values, but the tables depend on the challenges and the verifier must compute them. It masks its products with multiplication triples, which are scaled by a challenge, as in the sacrificing of [Baum and Nof](https://eprint.iacr.org/2019/532), and never verified on their own.

This proof needs a shared matrix, and it cannot be merged, because those tables are too costly for a circuit. It [takes](../../code/signing/product-lane-signature-proof/parameters.out) 27.9 kB for ML-DSA-65 and 29.2 kB for ML-DSA-87, $\mu$ included, and [our prover](../../code/signing/product-lane-signature-proof/standalone) makes it in 35 and 43 ms, and checks it in 4 and 5 ms more. It comes on top of a wallet proof, so with the 66 kB one above the total is 94 to 95 kB, before the checks that tie the two, against 76 to 77 kB for an inline check. And it stays on chain, where it is about 70 times the 0.4 kB that [we estimate](../../conventions.md#costs) for Tachyon's keys and signatures in the same payment.

In the random-oracle model the bound on knowledge soundness reaches 1 at $2^{128.4}$ classical queries, or $2^{64.3}$ quantum ones (Theorems 3, 5 and 6). Against classical queries, a simulator that programs the oracle can make the proof from $\mu$ alone (Theorem 5). The message is hashed with a secret salt, and we assume that $\mu$ then hides the key (Corollary 3). To authorize a spend, the wallet proof must publish the same $\mu$ and tie it to the account's key and to this transaction, as Sections F and G specify.

## Where they stop

Both constructions prove after signing, so on their own they give up [signing and proving in either order](../../goals.md#r6). One signature check rules out two-key policies, and delegation by a signed certificate. Hiding who uses those makes everyone pay for two checks, or 82 kB inline with ML-DSA-87 and a shared matrix. Two stand-alone proofs can serve two keys, but not a certificate, whose $\mu$ would link the delegate's spends. And a signature designed for the proof costs less than a standard one: with two [line signatures](aes-line-signatures.md), which have 128-bit keys, the proof takes 75 kB.

The soundness theorems are for proofs that are verified directly. Once a merge proof verifies them, extraction is [an assumption](../../07-recursion.md), as usual. [The page on hidden standard signatures](hidden-stock-signatures.md) reduces theft to forgery, and unforgeability under a shared matrix is an assumption of its own (Section F). A prover that expands its randomness from a seed has only computational privacy, and must follow the rules of Section G.

## A. Definitions and tools

Both constructions are interactive oracle proofs, compiled with Merkle trees and Fiat–Shamir, and this section holds what they share. The arithmetic of Sections C and D needs almost none of it. Letters are reused: where they clash, they are local to Section B, to Sections C–D or to Sections E–F.

### Fields and code

Let $`K=\mathbb{F}_2[X]/(X^{64}+X^4+X^3+X+1)`$. A *word* is an element $\omega\in K$, so it has 64 bits, and its bit $`\omega_{(i)}`$ is the coefficient of $X^i$. Challenges come from an extension $F=K[y]$, which is $\mathrm{GF}(2^{192})$ in Sections B–D and $\mathrm{GF}(2^{128})$ in Sections E–F.

Put $\mathrm{eq}(r,z)=\prod_b(r_bz_b+(1-r_b)(1-z_b))$, where an integer stands for its bits, lowest first. A tilde marks the multilinear extension of a table, $\tilde{f}(r)=\sum_z\mathrm{eq}(r,z)f[z]$.

For Reed–Solomon encoding, a vector $f$ is read as the polynomial $\hat{f}=\sum_pf[p]\chi_p$ in the following basis. Let $s_0(Y)=Y$ and $`s_{i+1}=s_i^2+s_i`$, and put $\chi_p=\prod_bs_b^{p_b}$, which is monic of degree $p$. The point $\omega_x\in K$ is the sum of the basis elements that the bits of $x$ select, for a basis of $K$ chosen so that $`s_i(\omega_x)=\omega_{\lfloor x/2^i\rfloor}`$. In particular, $`\mathcal{D}=\{\omega_0,\ldots,\omega_{63}\}`$ is the set of roots of $s_6$.

### Knowledge and privacy

A protocol has round-by-round knowledge if a prover without a witness needs luck at some single challenge. Precisely, a public-coin oracle proof has *round-by-round knowledge errors* $(\varepsilon_i)$ if two things hold. Each prefix that ends with the $i$-th prover message defines a set $`\mathrm{Bad}_i`$ of challenges, of probability at most $\varepsilon_i$. And a deterministic extractor maps every accepted transcript without a bad challenge to a witness.

*Grinding* by $\mathsf{g}$ bits makes luck more expensive. The message ends with a nonce, the challenge contains $\mathsf{g}$ independent check bits, and the verifier rejects unless they are zero. This multiplies $\varepsilon_i$ by $2^{-\mathsf{g}}$. An honest prover tries nonces up to a fixed cap.

A *view* lists the challenges, the clear messages and the opened oracle symbols. For a witness $w$, let $p_w(v)$ be the probability, over true randomness, that the prover sends the messages of $v$ when it is fed the challenges of $v$. A few challenges would defeat the masking, for instance by multiplying a mask by zero, so each protocol says which challenges are *good*. It has perfect witness indistinguishability (PWI) if $p_w(v)$ is the same for all witnesses of the statement whenever the challenges are good. The prover outputs nothing on other challenges, refuses invalid witnesses, and verifies its proof before releasing it.

A *pad* is a committed random value that is used once. A *padded* value is sent as value plus pad, and the verifier treats the sent value minus the pad as the message. It does not know the pad, so its claims become formal affine expressions in committed data, which the final opening settles all at once.

### Sumcheck rounds

In each sumcheck round the prover leaves out one coefficient, and the claim defines it. So a round needs no test, which suits a verifier that sees only padded messages. Let $`g=\sum_{k\le a}g_kY^k`$ be the round's polynomial. An arrow marks a challenge, uniform in $F$ unless stated otherwise.

- An *eq round* of degree $a$ at $r$, in characteristic 2, treats the claim $\Gamma=(1+r)g(0)+rg(1)$. Send $g_1,\ldots,g_a$; $\to x$; add $`\sum_{k\ge 1}(r+x^k)g_k`$ to $\Gamma$.
- A *plain round* of degree $a$, in any field, treats the claim $\Gamma=g(0)+g(1)$. Send $g_0,g_2,\ldots,g_a$; $\to x$; set $`\Gamma:=x\Gamma+(1-2x)g_0+\sum_{k\ge 2}(x^k-x)g_k`$.

*Eq rounds on $\Psi$ at the point $r$* treat $\Gamma=\sum_y\mathrm{eq}(r,y)\Psi(y)$ one variable at a time, with $`g(Y)=\sum_{y''}\mathrm{eq}(r_{>i},y'')\Psi(x_{<i},Y,y'')`$ in round $i$. Plain rounds treat $\sum_y\Psi(y)$ likewise. The *remaining sum* after round $i$ is $g(x_i)$.

**Lemma 1 (rounds).** For any message, the new claim is $\bar{g}(x)$ for a polynomial $\bar{g}$ of degree at most $a$ that satisfies the old claim in place of $g$. So $\bar{g}\ne g$ if the old claim was false, and $\bar{g}=g$ if the claim and the message were both true.

*Proof.* The two kinds of claim read $`\Gamma=g_0+r\sum_{k\ge 1}g_k`$ and $`\Gamma=2g_0+\sum_{k\ge 1}g_k`$. Solve for the unsent coefficient, and expand $\bar{g}(x)$. $\square$

A whole random point can be made from the powers of one challenge, by part (b) of the next lemma.

**Lemma 2 (roots).** (a) (Schwartz–Zippel.) A nonzero polynomial of total degree $D$ vanishes with probability at most $D\pi$ at independent variables that take each value with probability at most $\pi$. (b) Let $f_0,\ldots,f_n$ be tables on $`\{0,1\}^m`$, and $d$ a polynomial. Then

```math
\sum_lY^{l2^m}\tilde{f}_l(Y,Y^2,\ldots,Y^{2^{m-1}})+Y^{(n+1)2^m}d(Y)
```

is zero only if all the $f_l$ and $d$ are zero.

*Proof.* Part (a) is the usual induction on the number of variables. For (b), a nonzero table has a nonzero extension, distinct monomials go to distinct powers below $2^m$, and the summands have disjoint ranges of degrees. $\square$

Constraints speak of bits, but the commitment holds words. The bridge is a form of the *ring switching* of [Diamond and Posen](https://eprint.iacr.org/2024/504). The prover sends one weighted sum $S_i$ for each of the 64 bit positions, and a random $`\mathbb{F}_2`$-linear map folds them into one linear claim on whole words.

**Lemma 3 (ring switch).** Let $`S_i=\sum_x\mathrm{wt}(x)W(x)_{(i)}`$, for words $W(x)$ and weights in $F$. Let $\mathsf{b}$ divide 64, and put $`\mathsf{P}(Z)=\sum_{j<64}(\sigma_{\lfloor j/\mathsf{b}\rfloor}Z)^{2^j}`$. (a) $\sum_iX^i\mathsf{P}(S_i)=\sum_x\mathsf{P}(\mathrm{wt}(x))W(x)$. (b) For $0\ne\delta\in F^{64}$, any $\delta'$ and uniform $\sigma$, the equation $\sum_iX^i\mathsf{P}(\delta_i)=\delta'$ has probability at most $2^{\mathsf{b}-1}/|F|$.

*Proof.* (a) $\mathsf{P}$ is $`\mathbb{F}_2`$-linear, and $`\sum_iX^iW_{(i)}=W`$.

(b) The sum is $`\sum_j\sigma_{\lfloor j/\mathsf{b}\rfloor}^{2^j}\Delta_j`$, with $\Delta_j=\sum_iX^i\delta_i^{2^j}$. Suppose that all $\Delta_j=0$. Taking $2^j$-th roots, which on $K$ are the powers $2^{64-j}$, puts $\delta$ in the kernel of the matrix $`((X^i)^{2^j})_{j,i<64}`$. That matrix is invertible, since a left kernel vector would be a nonzero additive polynomial of degree at most $2^{63}$ that vanishes on $K$. As $\delta\ne 0$, there is therefore a nonzero $\Delta_j$. Put $j'=\lfloor j/\mathsf{b}\rfloor$. With the other variables fixed, the sum is non-constant and of degree at most $2^{\mathsf{b}-1}$ in $`\sigma_{j'}^{2^{\mathsf{b}j'}}`$, which is uniform. $\square$

### Three lemmas for masking

Our privacy proofs order the prover's random values so that each batch of outputs has a fresh mask of its own.

**Lemma 4 (blocks).** Cut uniform random values, and the outputs computed from them, into ordered blocks. Suppose that output block $i$ depends only on the random blocks up to $i$, and is uniform for each fixing of the earlier ones. Then the outputs are jointly uniform.

*Proof.* Given the earlier random blocks, and hence the earlier outputs, output block $i$ is uniform. Induct. $\square$

Such an argument fixes the challenges first. The next lemma carries it over to challenges that are hashed from the messages.

**Lemma 5 (adaptive challenges).** Let the challenges be computed from earlier messages and from randomness $\varrho$ that is independent of the prover's. Output the view if it is good, and $\bot$ otherwise. Two provers with the same $p(v)$ on good views give the same joint distribution of $\varrho$ and this output.

*Proof.* Fix $\varrho$. By induction on rounds, the prover's randomness produces $v$ exactly when each challenge of $v$ is the computed one, and the prover, fed these challenges, sends the messages of $v$. So $v$ has probability $p(v)$ or 0, and $\bot$ has the rest. $\square$

The last lemma lets a claim about a secret vector $f$ and a random vector $G$ be checked on the masked combination $f+\lambda G$. The claim gives the middle coefficient below, and the prover sends the other two.

**Lemma 6 (masked inner product).** $\langle f+\lambda G,\lambda\Omega+\Xi\rangle=\langle f,\Xi\rangle+\lambda(\langle f,\Omega\rangle+\langle G,\Xi\rangle)+\lambda^2\langle G,\Omega\rangle$.

*Proof.* Expand. $\square$

### Compilation

A *hash call* $`h_{\mathsf{t}}(k,m)`$ is one BLAKE3 compression, with a 32-byte key $k$, a 64-byte message $m$, a tweak $\mathsf{t}$ and 32 bytes of output. A tweak consists of a *family*, a nonce, and a counter for squeezing out more output. The family names the call's place in the proof, and has a field for the proof's *shape*, its public size parameters. The function $H$ maps an input $I=(\text{family},\text{nonce},k,m)$ to the list of its outputs by counter, and output 0 is the *digest*. A query for one output counts as a query to $H$; for a quantum query, put the other output registers in uniform superposition.

We assume that $H$ is a random oracle, and that the relation being proved does not call it: $H$ covers only the proof system's own families, and a circuit's hash calls use other tweaks. Our trees put data in the key, so this is an assumption about the compression function under keys that the attacker chooses; [the page on hash modes](../systems/hash-modes.md) discusses it. [Trees with fixed keys](../zero-knowledge/hiding-binary-iop.md) cost the base proof's verifier about 24% more calls.

Merkle leaves are chains of calls, trees and chains of roots hash digests, and the transcript is a chain whose first key names the circuit. A round's challenge and check bits are cut from disjoint bits of $H(I)$, for the round's last call $I$. The layout is *readable* if an extractor can follow digests back without ambiguity: a family determines the shape and the call's place in it; each 32-byte slot that holds a digest has one child family, fixed by the parent's family; different slots of a call have different child families; and the child relation is acyclic.

In the *knowledge game*, a finite list of circuits with distinct keys is fixed first, and $H$ is drawn after it. The adversary makes $q_A$ queries, and outputs any number of proofs, for listed circuits and statements of its choice. It wins if the verifier, with $k_V$ queries on all of them, accepts a proof from which the extractor gets no witness. The game has no honest proofs, though an adversary that holds witnesses can make them itself. The extractor reads the database of all queries once the verifier has run, and applies the oracle proof's extractor to the transcript that it finds there.

**Lemma 7 (compilation).** With a readable layout and round errors at most $\varepsilon$, a classical adversary wins with probability at most $Q\varepsilon+Q^2/2^{257}$, where $Q=q_A+k_V$. With quantum queries it wins with probability at most $10Q^2(\varepsilon+Q/2^{256})+2k_V/2^{256}$, where $Q=q_A+2k_V$.

*Proof.* A database $\Delta$ of queries and answers *collides* if two entries have equal family and digest. Otherwise, the *reading* of an input follows each slot to the entry of the child family with that digest, recursively. For the last call of a round, the reading gives a prefix of a transcript, with zero symbols for incomplete leaves. No output is bad if the call ends no round, or if its chain of transcript calls does not lead back to the key of a listed circuit. Let $\mathsf{P}$ hold the colliding databases, and those with an entry whose output is bad for its reading.

Add a new input $I$, with a uniform output, to a collision-free $\Delta$. Each old entry forbids at most one digest: its own if it has the family of $I$, or else the content of its one slot with that child family. By acyclicity it cannot have both. Away from these values there is no collision, and no old reading changes. The reading of $I$ does not depend on its output. So the database enters $\mathsf{P}$ with probability at most $\varepsilon+|\Delta|/2^{256}$, and leaves it with probability at most $|\Delta|/2^{256}$. Summing over the queries gives the classical bound on $\Pr[\Delta\in\mathsf{P}]$, and Fact 1 below turns the same two probabilities into the quantum bound.

If the final $\Delta\notin\mathsf{P}$ holds the verifier's queries, every digest along them leads back to the verifier's own query. So the readings form one accepted transcript without a bad challenge, which gives a witness. $\square$

Our parameters have $\varepsilon\le 2^{-132}$. The four bits beyond 128 absorb the constant of the quantum bound, which then reaches 1 at $Q=2^{64.3}$ rather than $2^{62.3}$.

The lemma puts no limit on the adversary's time, but the extractor has a cost. Against quantum queries it simulates $H$. With plain gates this takes time of order $Q^2$, by Theorem 4.2 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270). Quantum RAM makes it far cheaper, at a small error (Lemma 6 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md)). A reduction that goes on to use the witness, as in Section F, takes its assumptions at the extractor's size. With plain gates and $Q=2^{64}$ this is about $2^{128}$, which is below [the quantum estimates](../../conventions.md#block-sizes) for the lattice problems of ML-DSA-65 and ML-DSA-87. But it is enough to find a collision of 256-bit digests, or by Grover's search a 256-bit preimage or seed. At such $Q$, those terms therefore have meaning only when they are counted in calls of the hashes concerned. The simulation makes no such calls.

### Four facts from other pages

For a quantum adversary the database is that of [Zhandry's compressed oracle](https://eprint.iacr.org/2018/276), which records queries in superposition and is measured at the end. The first fact is Lemma 8 and Theorem 2 of [the base proof](../short-proofs/blake3-leaf-proof.md), which apply the bounds of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270).

**Fact 1 (quantum database bound).** With the probabilities of entering and leaving $\mathsf{P}$ bounded as in the proof of Lemma 7, the measured database is in $\mathsf{P}$ with probability at most $10Q^2(\varepsilon+Q/2^{256})$. If the verifier's queries are repeated once, the database holds them except with probability $2k_V/2^{256}$.

The second lets us use the base proof's opening, steps 8 to 11 of Section B, as a black box. It comes from Theorem 1 of the same page, and its proof.

**Fact 2 (opening).** The oracle of step 0 fixes at most $L_0$ *candidates* $(W,G)$ of the right format, where $L_0$ is the base proof's list size. Let $(\theta,\Omega,\Xi)$ be any functions of the transcript before step 8. Then steps 8 to 11 have round errors that depend only on the proof's size parameters, wherever the pads of step 8 sit. From an accepted transcript without a bad challenge in those steps, the extractor computes a candidate with $\langle W,\Omega\rangle=\theta+\langle G,\Xi\rangle$.

The third says that the Merkle digests leak almost nothing. It is Theorem C.1 of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md), whose *coset leaves* hash a symbol $u$ as $(u+Ts,s)$, for a salt $s$ and a random Hankel matrix $T$.

**Fact 3 (hiding leaves).** Let an oracle proof have (PWI), and let each of its $n_0$ oracle symbols be uniform given the earlier rounds, which is condition (U) there. Compile it with the prover of that page's Appendix A, a Hankel key, coset leaves with $n_s$ words of salt, and true randomness. Then $N$ attempts are witness indistinguishable with advantage at most $\sqrt{2Nn_02^{256-64n_s}}$, for every hash function.

The fourth serves only the stand-alone proof, and is Theorem 1 of [the seeded pin](../short-proofs/seeded-polynomial-pin.md). A *pin* is an early answer that singles out one candidate from a list. Here the prover sends a random combination $g$ of its committed rows, with polynomials as the coefficients. If $g$ is right at enough points, then on those points the rows are fractions of low degree with a common denominator.

**Fact 4 (seeded pin).** Let $U_0,\ldots,U_w$ be $K$-valued functions on $n$ points of $K$. Let $\rho\ge 2$ and $`A^{*}=\kappa+3(\rho-1)`$. A seed $`(y_j,a_j)_{j<\rho}\in K^{2\rho}`$ gives the multipliers $z_i=\sum_jy_ja_j^{i-1}Y^j$. Let $\mathcal{S}(g)$ be the set of points where $g=U_0+\sum_iz_iU_i$. Except with probability

```math
\varepsilon_1=(w/2^{64})^{\rho}\binom{n}{\kappa+2\rho-1}\Big/\binom{A^{*}-\rho}{\kappa+\rho-1}
```

over the seed, the following holds for every $g$ of degree below $\kappa+\rho-1$ with $`|\mathcal{S}(g)|\ge A^{*}`$. There are polynomials over $K$, $D\ne 0$ of degree below $\rho$ and $P_i$ of degree below $\kappa+\rho-1$, with $DU_i=P_i$ on $\mathcal{S}(g)$ for $1\le i\le w$. The fractions $P_i/D$ depend only on the $U_i$ and $\mathcal{S}(g)$.

## B. The product lane

The lane shares rounds with the base proof, so we restate the base proof's relation and protocol with the lane in place.

### The relation

The witness has $2^{\nu}$ blocks of 256 words, arranged as a table $W[\eta,p]$. A word's index within its block splits into a row $\eta$, of six bits, and two low bits. Its position, or column, is $p=4\cdot\text{block}+\text{low}$, and has $\nu'=\nu+2$ bits. The table is zero beyond a fixed position, and in the rows $\eta\ge n_r$, where $48\le n_r\le 64$. The columns $`p<256`$ form the *zone*, which holds the prover's random values. Let $`z\in\mathbb{F}_2^{2^{\nu+14}}`$ be the bits of $W$, set to zero on the zone.

Put $r_b=X^{2^b}/(1+X^{2^b})$ for $`b<6`$, and write $\circ$ for the entrywise product. The table $W$ is *valid* for the statement $`\mathsf{x}=(1,\mathsf{x}_1,\ldots,\mathsf{x}_7)\in K^8`$ if five clauses hold. The first four are the base proof's, except that the matrices of (bits) need no longer repeat from block to block. Other pages call that extension the *bit lane*.

- (bits) $\mathsf{A}z\circ\mathsf{B}z=\mathsf{C}z$, for fixed matrices over $`\mathbb{F}_2`$ that are not all zero. Their rows are indexed by $`(\iota,\xi)\in\mathcal{D}\times\{0,1\}^{\nu+8}`$.
- (lanes) $`\mathrm{err}_l=0`$ in $F^{2^{\nu'}}$ for $1\le l\le n_a$. These lanes multiply field elements: $`\mathrm{err}_l=a_l\circ b_l+c_l`$, or $`\mathrm{err}_l(\xi')=\sum_{i<8}\mathrm{eq}(r_{3..5},i)(a_lb_l+c_l)(i,\xi')`$ for a *dot* lane.
- (linear) $`\mathsf{L}_j=0`$ in $F^{2^{\nu'}}$ for $1\le j\le n_b$. The tables $`a_l,b_l,c_l,\mathsf{L}_j`$ are $F$-linear in the words off the zone.
- (public) Eight fixed words $W_j^{\mathrm{pub}}$ off the zone equal the $`\mathsf{x}_j`$.
- (products) All $2^e$ product constraints hold.

A *product constraint* has five *gates* on each side. A gate has nine *slots* $u_0,v_0,\ldots,u_3,v_3,s$. Number the constraints by $`y<2^e`$, and their gates by $i=\mathrm{side}+2j$, with $`\mathrm{side}<2`$ and $`j<5`$. The value of a gate, and the constraint itself, are

```math
m_i(y)=\prod_{k<4}(u_kv_k+s),\qquad\prod_{j<5}m_{2j}(y)=\prod_{j<5}m_{2j+1}(y).
```

With $s=0$ a gate simply multiplies eight factors, which makes 40 to a side. Section C uses $s=1$ to raise a hidden element to a hidden power.

For $y\ge 2$, each slot holds a fixed $F$-linear form in $z$. A *constant* is a multiple of one fixed bit that the other clauses force to 1. For privacy, **every form in slot $s$ must be a constant.**

Constraints 0 and 1 are the dummies, and hold 18 pads $`D_0,\ldots,D_{17}\in F`$. The lane will reveal one evaluation for each of the ten gates, and one for each of the eight slots other than $s$, so each of those gets a pad. A *mask gate* for $D_i$ has $u_0=D_i$ and $v_0=s=1$, which gives it the value $D_i+1$. Here and in the table, slots that are not named are 0.

| | Gate 0 | Gate 1 | Gate $i=2,\ldots,9$ |
|---|---|---|---|
| Constraint 0 | $`D_{11},\ldots,D_{17}`$ in $v_0,u_1,\ldots,v_3$ | $`D_{10}`$ in $u_0$ | Mask gate for $D_i$ |
| Constraint 1 | Mask gate for $D_0$ | Mask gate for $D_1$ | Empty |

Every gate there has value 0 unless it is a mask gate. So each side of both constraints has a zero factor, and they hold for all pads.

### The pads

The prover's random values are the zone of $W$, and a vector $G$ over $F$. Like a row of $W$, it is zero beyond the fixed position, and its other entries are uniform. Let $t_0$ be the number of symbols that the verifier opens in the first oracle. Fix $`t^{*}`$ with $`t_0\le t^{*}\le 64`$, and a row $`\eta^{*}<n_r`$. The zone's columns have four jobs:

| Columns | What they mask |
|---|---|
| $`I_q=[0,t^{*})`$ | The opened symbols |
| $I_m=[64,96)$ | The ring switch |
| $`p^{*}=96`$ | The last inner product |
| $`I_p=[t^{*},64)\cup[97,256)`$ | The padded messages |

A *G-pad* is an entry $G[p]$ with $p\in I_p$. The base proof's own steps need nearly all of these, so the lane takes its pads from $W$, three words at a time. *W-pad* number $i$ is $W[\eta,p]+yW[\eta+1,p]+y^2W[\eta+2,p]$, where $y$ is the generator of $F$ over $K$, $\eta=42+3(i\bmod 2)$ and $p=97+\lfloor i/2\rfloor$. The first 18 are the $D_i$. Let $I_w$ be the set of columns that hold W-pads.

We say that *the pads fit* if $I_w$ lies below 256, the G-pads of steps 6 and 8 lie outside $I_w$, and no pad is used twice. Steps 1, 2, 3, 5, 6 and 8 below use

```math
63+2(\nu+8)+(2n_a+4)+2(\nu+14)+1+12=124+4\nu+2n_a
```

G-pads, and $`|I_p|=223-t^{*}`$. So we need $`t_0\le t^{*}\le 99-4\nu-2n_a`$, at most 318 W-pads, and 13 columns of $I_p$ outside $I_w$. The shapes of Section H meet the upper bound on $`t^{*}`$ with equality. This bound limits the size of the circuit: at $\nu=10$ and $n_a=2$ it allows 55 opened symbols, but at $\nu=15$ and $n_a=8$ only 23.

### The protocol

The lane comes first. One sumcheck reduces all the product constraints to ten gate values at a random point (steps L1 and L2). A second reduces those to nine slot values, but we run only its beginning separately (step L3). Its last rounds ride along with the base proof's own sumcheck, which saves rounds and hash calls. For that the two must run at the same point, so the base proof takes its point $r$ from the lane's challenges.

From there on, the protocol follows the base proof. Steps 1 to 4 reduce all five clauses to one linear equation in bits and words. Steps 5 to 7 turn that into an equation in words alone, and steps 8 to 11 open it. Throughout, a claim has the form $\Gamma=\theta+\langle G,\Xi\rangle+\langle W,\Omega\rangle$, with $\theta,\Xi,\Omega$ known to the verifier.

Of the $e$ variables that number a constraint, $e''=\min(e,\nu')$ are shared with the base proof, and $e'=\max(0,e-\nu')$ are not. Put $n'=\nu'-e''$. To fit ten gates on a cube, extend a gate's index to four bits $(\mathrm{side},j_0,j_1,\mathrm{top})$. With $\mathrm{top}=0$ they name the gates with $`j<4`$, and with $\mathrm{top}=1$ they name $j=4$, whatever $j_0$ and $j_1$ are. Let $w_i(\gamma)$ be the sum of $\mathrm{eq}(\gamma,\cdot)$ over the indices that name gate $i$. Each slot is now a table on $4+e$ variables, and we put $`\Phi=\prod_{k<4}(\tilde{u}_k\tilde{v}_k+\tilde{s})`$.

- **0. Commit.** Send the oracle of Reed–Solomon encodings of the rows of $W$ and of $G$, with symbols in $K^{n_r+3}$. $\to\varrho$.
- **L1. Sum over constraints.** With $\Gamma_1=0$, run $e$ W-padded eq rounds of degree 5 on $`\Psi_1=\prod_j\tilde{m}_{2j}+\prod_j\tilde{m}_{2j+1}`$ at $`(\varrho^{2^b})_b`$, with challenges $x'$.
- **L2. Gate values.** Send the ten values $`m_i^{+}=\tilde{m}_i(x')`$. $\to\gamma$. With $\bar{\gamma}=(\gamma,\gamma^2,\gamma^4,\gamma^8)$, put $`\Gamma_2=\sum_iw_i(\bar{\gamma})m_i^{+}+\gamma^{16}(\Gamma_1+\prod_jm_{2j}^{+}+\prod_jm_{2j+1}^{+})`$. The last term carries the final check of L1, which involves pads.
- **L3. Sum over gates.** On the claim $\Gamma_2$, run the first $4+e'$ W-padded eq rounds of degree 8 on $\Phi$ at $(\bar{\gamma},x')$. Call the challenges $x^{\circ}$, and the last of them $\pi$. Set $`r_{6+b}=x'_{e'+b}`$ for $`b<e''`$, and $`r_{6+e''+i}=\pi^{2^i}`$ for $`i<n'`$. Set $\mu=\pi^{2^{n'}}$ and $`\mu_{*}=\mu^{n_a+1}`$.
- **1. Bit constraints, 64 at a time.** Let $a(Y,\xi)$ interpolate $\mathsf{A}z$ over $\mathcal{D}$, and likewise $b$ and $c$. Then $`\Pi(Y)=\sum_{\xi}\mathrm{eq}(r,\xi)(ab+c)(Y,\xi)`$ should vanish on $\mathcal{D}$. Send the 63 coefficients of $R=\Pi/s_6$, G-padded. $\to\zeta$. Set $`\Gamma=s_6(\zeta)R(\zeta)+\mu_{*}\Gamma_2`$.
- **2. The shared sumcheck.** Let $a_0=a(\zeta,\cdot)$, and likewise $b_0$ and $c_0$. Run $\nu+8$ eq rounds at $r$ on $`\Psi=\sum_{l=0}^{n_a}\mu^l(\tilde{a}_l\tilde{b}_l+\tilde{c}_l)+\mu_{*}\Phi(x^{\circ},\xi_6,\ldots,\xi_{5+e''})`$, with challenges $\xi$. The tables of (lanes) read the variables from 6 on, or from 3 on for a dot lane. Rounds $6,\ldots,5+e''$ have degree 8, and the others degree 2. The coefficients $g_1,g_2$ are G-padded, and $g_3,\ldots,g_8$ are W-padded. Put $`x^{*}=(x^{\circ},\xi_6,\ldots,\xi_{5+e''})`$. From here on, $a_l,b_l,c_l$ are the values at $\xi$.
- **3. Masks for the products.** With G-pads $`\dot{a}_l,\dot{b}_l`$, send $`\phi_1=\sum_l\mu^l(a_l\dot{b}_l+b_l\dot{a}_l)`$ and $`\phi_2=\sum_l\mu^l\dot{a}_l\dot{b}_l`$, both G-padded. $\to\lambda_1$.
- **4. One linear equation.** Send $`a_l^{+}=a_l+\lambda_1\dot{a}_l`$, $`b_l^{+}=b_l+\lambda_1\dot{b}_l`$ and the nine slot values at $`x^{*}`$. Let $\Phi^{+}$ be $\Phi$ computed from the sent values. $\to\alpha$. Add the equations below, with the distinct powers $1,\alpha,\ldots,\alpha^{2n_a+n_b+12}$ in this order. Collect the terms of $a_0,b_0,c_0$ and of the slots' forms as $\langle\mathsf{M},z\rangle$, and call the rest $\Gamma$. The terms in the $D_i$ belong to $\Omega$.
  - $`\Gamma+\sum_l\mu^lc_l+\lambda_1\phi_1+\lambda_1^2\phi_2=\sum_l\mu^la_l^{+}b_l^{+}+\mu_{*}\Phi^{+}`$.
  - The definitions of $a_0^{+}$ and $b_0^{+}$, and then of the other $a_l^{+},b_l^{+}$.
  - $`\tilde{\mathsf{L}}_j(\xi_{\ge 6})=0`$ for each $j$, and $`\sum_j\mathrm{eq}(\xi_{<3},j)(W_j^{\mathrm{pub}}+\mathsf{x}_j)=0`$.
  - The definitions of the nine slot values.
- **5. Sum over bits.** Run $\nu+14$ G-padded plain rounds of degree 2 on $\tilde{\mathsf{M}}\tilde{z}$, with challenges $r'=(u^{\mathrm{pos}},u^{\mathrm{row}},u^{\mathrm{bit}})$. Put $v=\tilde{\mathsf{M}}(r')$, $\epsilon_i=\mathrm{eq}(u^{\mathrm{bit}},i)$ and $`S_i=\sum\mathrm{eq}(u^{\mathrm{row}},\eta)\,\mathrm{eq}(u^{\mathrm{pos}},p)W[\eta,p]_{(i)}`$, summed over the words off the zone. The claim is now $v\langle\epsilon,S\rangle=\Gamma$.
- **6. A mask for the ring switch.** Let $`\varpi(\eta,p)=\mathrm{eq}(u^{\mathrm{row}},\eta)\,\mathrm{eq}(u_{<5}^{\mathrm{pos}},p-64)`$ on $I_m$, and $`O_i=\sum\varpi W_{(i)}`$. Send $`\phi_3=\langle\epsilon,O\rangle+W[\eta^{*},p^{*}]`$, G-padded. $\to\lambda_2$.
- **7. The ring switch.** Send $S'=S+\lambda_2O$. $\to(\sigma_0,\sigma_1)$. Let $\mathrm{wt}$ be the weight of step 5 off the zone, $\lambda_2\varpi$ on $I_m$, and 0 elsewhere. Add the equations $`v(\langle\epsilon,S'\rangle+\lambda_2(\phi_3+W[\eta^{*},p^{*}]))=\Gamma`$ and $`\sum_iX^i\mathsf{P}(S'_i)=\langle W,\mathsf{P}(\mathrm{wt})\rangle`$, with the $\mathsf{P}$ of Lemma 3 at $\mathsf{b}=32$. Collect terms as $\langle W,\Omega\rangle=\theta+\langle G,\Xi\rangle$.
- **8. Fold the rows.** Run six G-padded plain rounds on $\sum_p\tilde{W}[\cdot,p]\tilde{\Omega}[\cdot,p]$, with challenges $r''$. They fold $W$ to $`f_W=\sum_{\eta}\mathrm{eq}(r'',\eta)W[\eta,\cdot]`$, fold $\Omega$ likewise to $\Omega'$, and update $\theta$ and $\Xi$.
- **9. Mask the folded row.** Send $e_0=\langle f_W,\Xi\rangle$ and $e_2=\langle G,\Omega'\rangle$. $\to\lambda_3$. Put $f_1=f_W+\lambda_3G$.
- **10, 11. Open.** As in the base proof, prove $\langle f_1,\lambda_3\Omega'+\Xi\rangle=e_0+\lambda_3\theta+\lambda_3^2e_2$ and open $t_0$ distinct symbols. All these messages are functions of $f_1$, the opened symbols and the transcript. So for privacy we may suppose that $f_1$ is sent in the clear.

The challenges are **good** if three conditions hold.

- $\lambda_1$, $\lambda_2$, $\lambda_3$, $v$, $`\mathrm{eq}(r'',\eta^{*})`$, $\mathrm{eq}(x',0)$, $\mathrm{eq}(x',1)$ and the weights of $`D_{10},\ldots,D_{17}`$ at $`x^{*}`$ are all nonzero.
- The $\varpi(\eta,p)$ with $`\eta<n_r`$ span $F$ over $`\mathbb{F}_2`$, and the $\mathrm{eq}(r'',\eta)$ with $`\eta<16`$ span $F$ over $K$.
- The verifier's own tests on challenges pass: $\zeta\notin\mathcal{D}$, $\alpha\ne 1$ (see the deferred claim below), the round challenges of steps 10 and 11 are nonzero, and the check bits are zero. The last fails only if no nonce below the cap zeroes them.

### Soundness

The delicate point is the reuse of $x'$. Each shared challenge ends a round of the lane, and is also a coordinate of the point at which (bits) and (lanes) are tested. This is safe because their error tables are fixed by the commitment, before $x'$ is drawn.

**Theorem 1 (soundness of the lane).** If the pads fit, the protocol has round-by-round knowledge errors $L_0/2^{192}$ times the numerators below, and those of Fact 2 from step 8 on.

| Challenge | $\varrho$ | $`x'_b`$ | $\gamma$ | $x_b^{\circ}$ | $\pi$ | $\zeta$ | $\xi_i$ | $`\lambda_1,r'_i`$ | $\alpha$ | $\lambda_2$ | $\sigma$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Numerator | $2^e$ | 5 | 16 | 8 | $(n_a+1)2^{n'}+8$ | 126 | 8 or 2 | 2 | $2n_a+n_b+12$ | 1 | $2^{31}$ |

For $e\le 20$, $\nu\le 20$ and $n_a,n_b\le 8$, every numerator is at most $2^{31}$, which the base proof already pays for its ring switch.

*Proof.* Fix a candidate $(W,G)$. It fixes all the pads, and hence the value of every message and claim. Call a value *true* if it is what an honest prover would compute from this candidate.

After each challenge we define a condition under which the candidate is *live*. The first condition is that $W$ is valid, and the last is the equation of step 7. We bound the number of challenges that make a non-live candidate live. $\mathrm{Bad}$ is their union over the candidates, and Fact 2 then finishes the proof. Each condition is a conjunction, so it is enough to follow one clause that fails, and a failed clause that a challenge does not touch stays failed.

The constants $r_b$ pack 64 bit constraints into a word, as in the constraint packing of [Dao and Thaler](https://eprint.iacr.org/2024/1038). Since $r_b/(1+r_b)=X^{2^b}$, we have $`\mathrm{eq}(r_{<6},w)=\varkappa X^w`$ with $\varkappa\ne 0$. Put $`\mathrm{err}_{0,\iota}(\xi')=\varkappa\sum_{w<64}X^w(ab+c)(\iota,w,\xi')`$. These tables vanish exactly when (bits) holds, and $`\Pi(\iota)=\widetilde{\mathrm{err}}_{0,\iota}(r_{\ge 6})`$.

Two clauses recur. (T) says that all the $`\mathrm{err}_{0,\iota}`$ and $`\mathrm{err}_l`$ are zero tables, once their first variables are set to those of $`x'_{e'},x'_{e'+1},\ldots`$ that have been drawn. (LP) is (linear) and (public), partially evaluated at the $\xi_i$ that have been drawn. A nonzero partial table becomes zero for at most one value of its next variable. Each item below gives the condition, and then the count.

- *After $\varrho$:* (T), (LP), and $`\sum_y\mathrm{eq}((\varrho^{2^b})_b,y)\Psi_1(y)=0`$. If (products) fails, $\Psi_1$ is a nonzero table, and Lemma 2(b) gives a nonzero polynomial of degree below $2^e$.
- *After $`x'_b`$:* (T), (LP), and $\Gamma_1$ is the remaining sum. A false claim becomes true for at most 5 values (Lemma 1), and a failed (T) for at most one.
- *After $\gamma$:* (T), (LP), and $`\Gamma_2=\sum_iw_i(\bar{\gamma})\tilde{m}_i(x')`$. The right side equals $\sum\mathrm{eq}((\bar{\gamma},x'),\cdot)\Phi$, summed over the cube, where $\Phi$ is the gate value. The error is $\tilde{d}(\bar{\gamma})+\gamma^{16}d'$, where $d$ is the table of the errors of the $m_i^{+}$ on the 16 indices. If $\Gamma_1$ was false and $d=0$, then $d'=\Gamma_1+\Psi_1(x')\ne 0$. Apply Lemma 2(b).
- *After $x_b^{\circ}$, other than the last:* as for $`x'_b`$, with $\Gamma_2$ and 8 values.
- *After $\pi$:* (LP), and $`\Pi(\iota)+\Theta+\mu_{*}d_2(\pi)=0`$ for all $\iota$. Here $`\Theta=\sum_{l\ge 1}\mu^l\widetilde{\mathrm{err}}_l(r_{\ge 6})`$, and $d_2=\bar{g}+g$ is this round's error. The partial tables on $n'$ variables, and $d_2$, are fixed before $\pi$. If (T) or the claim failed, one of them is nonzero. By Lemma 2(b), some $\iota$ then gives a nonzero polynomial in $\pi$ of at most the stated degree.
- *After $\zeta$:* (LP), and $`\Gamma=\sum_{\xi}\mathrm{eq}(r,\xi)\Psi(\xi)`$. The right side is $`\Pi(\zeta)+\Theta+\mu_{*}g(\pi)`$, because $`r_{6+b}=x'_{e'+b}`$, and because eq weights sum to 1 over the variables that a term ignores. The error $`s_6R+\Pi+\Theta+\mu_{*}d_2(\pi)`$ has degree at most 126, and is nonzero somewhere on $\mathcal{D}$.
- *After $\xi_i$:* (LP), and $\Gamma$ is the remaining sum. Apply Lemma 1.
- *After $\lambda_1$:* (LP), and $\delta_0+\lambda_1\delta_1+\lambda_1^2\delta_2=0$. Here $\delta_0=\Gamma+\Psi(\xi)$ is the previous error, and $\delta_1,\delta_2$ are the errors of $\phi_1,\phi_2$.
- *After $\alpha$:* $\langle\mathsf{M},z\rangle=\Gamma$. The error is a polynomial in $\alpha$, whose coefficients are the errors of the single equations. If all the values sent in step 4 are true, then $`\Phi^{+}=\Phi(x^{*})`$, and expanding $a_l^{+}b_l^{+}$ shows that the first coefficient is $\delta_0+\lambda_1\delta_1+\lambda_1^2\delta_2$. So in every case some coefficient is nonzero.
- *After $`r'_i`$:* $\Gamma$ is the remaining sum, which ends as $v\langle\epsilon,S\rangle$. Apply Lemma 1.
- *After $\lambda_2$:* the first equation of step 7 holds with the true $S'$. Its error is $\delta+\lambda_2v\delta'$, where $\delta\ne 0$ is the previous error and $\delta'$ is that of $\phi_3$.
- *After $\sigma$:* the sum of the two equations holds. If $S'$ is true, its error is the previous one, by Lemma 3(a). Otherwise apply Lemma 3(b). $\square$

### Privacy

**Theorem 2 (privacy of the lane).** Let the pads fit. For a valid $W$, the honest prover's claims hold for all random values and all challenges. The protocol has (PWI), and each oracle symbol is uniform. For $e,\nu\le 20$ and $n_a,n_b\le 8$, an attempt with uniform hash outputs meets challenges that are not good with probability below $2^{-183}$.

The new risk is that W-pads sit in $W$, whose folded rows are revealed in $f_1$. The vector $G$ cannot cover them, since its entries in those columns serve as pads themselves. So other rows of $W$ do, in block 5 below.

*Proof.* $\Pi$ vanishes on $\mathcal{D}$, so $R$ is defined, and with true messages every error in the proof of Theorem 1 is zero. Since $\chi_0=1$, a symbol is the uniform vector $(W[\cdot,0],G[0])$ plus terms independent of it.

Only sent values are ever multiplied together, so $\mathsf{M}$, $\Omega$ and $\Xi$ depend on the challenges alone. The vector $\Xi$ is supported on $I_p$. Within the zone, $\Omega$ is supported on $I_m$, $I_w$ and $`(\eta^{*},p^{*})`$, and $`\Omega'[p^{*}]=v\lambda_2\mathrm{eq}(r'',\eta^{*})`$. Fix good challenges, and apply Lemma 4 to the following blocks. In each, the output is an onto additive function of the block's own random values, plus terms in the witness and in earlier blocks.

0. Some values mask nothing, and are fixed first. They are the entries of $W$ on $I_w$, from row 16 on, that are in no pad, and the entries of $G$ on $I_p$ that are not pads.
1. $D_0,\ldots,D_9$ mask the $m_i^{+}$. Each of these is $\mathrm{eq}(x',y)D_i$, with $`y\in\{0,1\}`$, plus terms free of pads, because the gates that hold $`D_{10},\ldots,D_{17}`$ have value 0.
2. $`D_{10},\ldots,D_{17}`$ mask the eight slot values other than $\tilde{s}$, one each.
3. The $`\dot{a}_l,\dot{b}_l`$ mask the $a_l^{+},b_l^{+}$. Then the pads of steps L1, L3, 1, 2, 3 and 5 mask their messages, whose true values read the witness, the $D_i$ and the $`\dot{a}_l,\dot{b}_l`$.
4. $W$ on $I_m$ masks $S'$, whose entry $i$ reads bit $i$ of those words with the weights $\lambda_2\varpi$.
5. The rows of $W$ below 16 mask $f_1$ on $I_w$. All of $G$ on $I_w$ is in blocks 0 and 3.
6. Column $`p^{*}`$ of $W$ masks $\phi=\langle f_W,\Omega'\rangle$, which otherwise reads the witness, $I_m$ and $I_w$.
7. The pads of steps 6 and 8 mask their messages, whose true values read only columns where $\Omega$ may be nonzero.
8. $W$ on $I_p\setminus I_w$ masks $f_1$ there.
9. $W$ on $I_q$ masks the $W$-entries of the opened symbols, since combinations of $`\chi_0,\ldots,\chi_{t^{*}-1}`$ take any values at $t_0$ points.
10. $G$ off $I_p$ masks $f_1$ there.

The rest of the view is determined. The challenges determine $`\tilde{s}(x^{*})`$, because its forms are constants. Next, $e_2=(\langle f_1,\Omega'\rangle+\phi)/\lambda_3$, and $e_0$ follows from Lemma 6 and the claim of step 8. The $G$-entry of an opened symbol follows from $`\hat{f}_1`$ and the $W$-entries. Nonces read no random value of the prover, and count with the challenges.

It remains to count the challenges that are not good. The base proof's conditions other than $v\ne 0$ fail with probability at most $(100+\nu')/2^{192}$, by the proof of Lemma 6 of [that page](../short-proofs/blake3-leaf-proof.md), since the weights $\varpi$ are again an eq table in independent challenges. As a polynomial in the challenges, $v$ has a nonzero coefficient among those of $\alpha^0,\alpha^1,\alpha^2$. Its terms from (bits) have total degree at most $87+2\nu$, and those from the slots at most $54+e+\nu$, which is less. The new conditions, $\alpha\ne 1$ among them, have at most $3e+15$ roots, even with the code's extra tests of $r_b\ne 0$ and of all 18 weights. The three numerators add to at most $122+127+75<2^9$. $\square$

**Corollary 1 (the compiled proof).** Let the pads fit, with $e,\nu\le 20$ and $n_a,n_b\le 8$. Compile the protocol as the base proof is compiled. Let the circuit's key also hash the slots' forms, and let the shape field of each tweak also name $n_a$, the presence of the lane and the value $e$. Then the proof obeys Lemma 7 with the $\varepsilon$ of the base proof of the same shape, and it obeys Fact 3.

*Proof.* The key still determines the circuit. For a fixed shape field the sequence of calls is fixed, so the layout stays readable. Apply Theorems 1 and 2. $\square$

Witness indistinguishability says nothing when a statement determines its witness. Zero knowledge then comes from the base proof's [simulation trapdoor](../../08-zero-knowledge.md), which the lane leaves unchanged (Section G of [that page](../short-proofs/blake3-leaf-proof.md)). This is the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): the circuit also accepts a hash preimage, which the simulator is given. The target is a public constant, so nobody generates a secret, but whoever found a preimage could forge proofs.

### Why slot $s$ is constant

The value $`\tilde{s}(x^{*})`$ is the one slot value sent without a mask. If $s$ read hidden bits, it would reveal a known linear combination of them, with coefficients in $F$, and one such combination can hold many bits. Suppose that 64 constraints, whose numbers differ only in the six lowest bits, have the 64 bits of a hidden word as $s$ in one gate. The coefficients are then an eq table in six challenges, times a common factor. The $`\mathbb{F}_2`$-span of such a table doubles with each variable unless the challenge is zero or a ratio of two members, so the 64 coefficients are independent over $`\mathbb{F}_2`$ except with probability about $2^{-128}$. An observer then solves for the whole word from one proof. One more pad removes the restriction.

**Proposition 1 (arbitrary forms in $s$).** Add a pad $`D_{18}`$, as W-pad number 18, and let the pads fit with the later W-pads moved up by one. Give gate 2 of constraint 1 the slots $`u_0=s=D_{18}`$ and $v_0=1$, with the others 0. Let good challenges also require the weight of $`D_{18}`$ at $`x^{*}`$ to be nonzero. Then Theorems 1 and 2 hold for arbitrary forms in $s$.

*Proof.* The gate's first factor is $`D_{18}+D_{18}=0`$, so constraint 1 holds and block 1 is unchanged. In block 2, put $\tilde{s}$ first, masked by $`D_{18}`$. The new condition on the challenges adds at most $e+4$ roots, which keeps the sum of the numerators below $2^9$. Theorem 1 never used the restriction. $\square$

### Cost

The lane sends $5e+10+8(4+e')+6e''+9$ more field elements, of 24 bytes each, and uses $18+5e+8(4+e')+6e''$ W-pads. At eight words per hash call and $n_a=2$, it adds $2e+4+3(4+e')+2e''+3$ calls. One signature check with a shared matrix has $e=13$ and $\nu=10$, for which [we compute](../../code/signing/product-lane-signature-proof/parameters.py) 4,704 bytes and 72 calls. Allowing general matrices in (bits) adds another $\nu$ rounds to the base proof, of one call each.

### The deferred claim

Computing $v$ means reading all the lane's tables, which is too much for a merge proof's circuit. But the tables are fixed, so the work can be put off. Let $\mathsf{N}$ be the table of the slots' forms, on the variables (slot, gate, constraint, bit address), with four bits for the slot. Let $\alpha^{k_0}$ be the power that step 4 gives the first slot. For $\alpha\ne 1$, the lane's share of $v$ is

```math
\alpha^{k_0}\prod_{b<4}(1+\alpha^{2^b})\cdot\tilde{\mathsf{N}}(\bar{\alpha},x^{*},r'),\qquad\bar{\alpha}_b=\frac{\alpha^{2^b}}{1+\alpha^{2^b}},
```

because $`(1,a)=(1+a)\,\mathrm{eq}(a/(1+a),\cdot)`$. The verifier rejects $\alpha=1$.

This is one evaluation of a fixed table, and the base proof already accumulates such claims, to be decided once outside the circuit (Lemma 9 of [that page](../short-proofs/blake3-leaf-proof.md)). With four claims for each of 16 proofs, combining them has error $63/2^{192}$. Inside a circuit the value is only the prover's hint, so Theorem 1 says nothing until the claim has been accumulated and decided.

## C. Integers in the exponent

The lane multiplies linear forms in committed bits. To do arithmetic with it, we need forms whose values are useful powers of a generator.

Let $g$ generate $`K^{*}`$ or $`F^{*}`$, so that its order is $N_g=2^{64}-1$ or $2^{192}-1$. The order is checked at setup, from the full factorization of $N_g$. The group serves only to add exponents, and its order is all that the proofs use.

### Three kinds of factor

The opening example spent one factor on each bit. We can cover three bits with one factor, because any function of three bits is an affine function of their seven nonempty products. A *digit* is $n\le 3$ bits, with all their $2^n-1$ nonempty monomials committed, and forced to be right by constraints of (bits). The factors are these.

- A *lookup* applies a table $T$ of non-negative integers to a digit $d$, and has the value $g^{T(d)}$. It is the multilinear polynomial of the map $d\mapsto g^{T(d)}$, and so is a linear form in the monomials and the constant bit.
- An *element* $P$ is a committed member of $K$ (one word) or of $F$ (three words). It is a linear form in its own bits.
- A *power leaf* raises an element to a hidden power. It is a pair of slots $u=a$ and $v=P^{2^b}+1$, where $a$ is a bit, in a gate with $s=1$. Then $uv+s$ is 1 if $a=0$, and $P^{2^b}$ if $a=1$, so it equals $P^{a2^b}$ for $P\ne 0$. The slot $v$ is linear in the bits of $P$ and the constant, because squaring is additive.

Power leaves multiply two hidden integers. If $P=g^{\varepsilon}$, the leaves for the bits of an integer $a$ multiply to $P^a=g^{a\varepsilon}$.

A gate with $s=0$ multiplies eight lookups or elements, with 1 in any spare slots. A gate with $s=1$ multiplies four power leaves, with 0 in any spare slots. So each side of a constraint holds 40 lookups or 20 power leaves.

### Programs

Nothing so far stops a prover from committing to any element it likes, even zero. So each element is introduced by a constraint that determines it.

A *program* is an ordered list of product constraints over one $g$. A *defining* constraint has one new element $P$ on side 1, and a *closing* constraint has none. All other factors are lookups, or elements defined earlier, or power leaves of those.

Give a lookup the *exponent* $T(d)$, an element the exponent $\varepsilon_P$, and a power leaf $a2^b\varepsilon_P$. For each constraint, let $\Delta$ be the sum of the exponents on side 0 minus the sum on side 1, leaving out the new element. In the constraint that defines $P$, put $\varepsilon_P=\Delta$. These exponents are integers, and depend only on the digits and bits.

**Lemma 8 (exponents).** Fix all digits and bits, with true monomials. (a) The defining constraints hold if and only if $P=g^{\varepsilon_P}$ for all $P$. A closing constraint then holds if and only if $\Delta\equiv 0\pmod{N_g}$. (b) If $`|\Delta|<N_g`$, it holds if and only if $\Delta=0$. (c) If $`\Delta=\sum_{i<n}2^{\lambda i}\Delta_i`$ for integers with $`|\Delta_i|<2^{\lambda}`$, and $2^{\lambda n}\le N_g$, it holds if and only if all $\Delta_i=0$.

*Proof.* (a) By induction along the list, every old factor is $g$ raised to its exponent, and hence is nonzero. So the constraint reads $g^{\Delta}=P$ or $g^{\Delta}=1$. Part (b) follows at once. In (c), $|\Delta|\le 2^{\lambda n}-1$, so the constraint says that $\Delta=0$. Then $2^{\lambda}$ divides $\Delta_0$, so $\Delta_0=0$. Divide by $2^{\lambda}$ and repeat. $\square$

Part (c) is where a large field pays off. An exponent in $F$ has room for several integers side by side, so one constraint checks several equations in the same digits. We call the $\Delta_i$ its *limbs*.

A constraint with too many factors can be split. Move some of them into a new defining constraint, and put its element, a *link*, in their place. This leaves $\Delta$ unchanged.

### Congruences

The *reading* of an integer held in digits is the set of lookups that put it in the exponent: each table is the digit's value times its weight.

To multiply by a public constant modulo $q$, we reduce inside the tables. For example, to compute $cx$ from the ten digits of $x$, give each digit the table of its own contribution, already reduced modulo $q$. The ten entries add to less than $10q$, and their sum is congruent to $cx$. There is no need to reduce it further, because the next set of tables will do that anyway. This is part (a) below. Part (b) puts a reduced sum into the exponent of an element, a *base*, and part (c) multiplies bases by hidden integers.

**Corollary 2 (congruences).** Let $2\le q\le 2^{\beta}$, and let $f_j$ and $`f_{i,j}`$ be tables with values in $[0,q)$. A closing constraint that does not fit its gates is understood to be split by links.

- (a) *Linear.* Let $mq\le 2^{\lambda}$ and $\lambda n\le 191$. One closing constraint over $F$, with $m$ lookups on its inputs, forces $n$ outputs of at most $\lambda$ bits to equal $`y_i=\sum_{j=1}^mf_{i,j}(d_j)`$. For $n=1$, replace the output by the reading of $qk$, where $k$ has $\lceil\log_2m\rceil$ bits. The constraint then expresses $\sum_jf_j(d_j)\equiv 0\pmod q$.
- (b) *Base.* For $m\le 40$ lookups and a six-bit $k$, a defining constraint gives $\varepsilon_P=\sum_jf_j(d_j)-qk$. Always $`|\varepsilon_P|<64q`$, and for one $k$ the base is *reduced*: $`0\le\varepsilon_P<q`$.
- (c) *Bilinear.* Let $\beta\le 27$ over $K$, or $\beta\le 91$ over $F$. Take $n\le 8$ bases $P_j$, integers $a_j$ of $\beta$ bits, $m\le 2^{\beta}$ lookups, and $k'$ of $\beta+4$ bits. The closing constraint with $`\Delta=\sum_ja_j\varepsilon_{P_j}+\sum_jf_j(d_j)-qk'`$ implies that the two sums add to 0 modulo $q$. Conversely, if they do, the bases are reduced and the $a_j$ are non-negative, some $k'$ satisfies it.

All this holds for arbitrary committed bits, so intermediate values need no range check.

*Proof.* (a) Put the tables $`\sum_i2^{\lambda i}f_{i,j}`$ on side 0, and the readings of the $2^{\lambda i}y_i$ on side 1. In each limb both sides lie in $[0,2^{\lambda})$, so Lemma 8(c) applies. In the second form, the true quotient is below $m$, and $|\Delta|\le(2m-1)q\le 2^{192}-q$, so Lemma 8(b) applies. By Lemma 8(a), links change nothing.

(b) The sum lies in $[0,40q)$, and $qk$ lies in $[0,63q]$.

(c) We have $`|\Delta|<2^{2\beta}(512+1+16)<2^{2\beta+10}-1\le N_g`$, so Lemma 8(b) applies. With reduced bases, the quotient lies in $[0,9\cdot 2^{\beta})$. $\square$

So the lane reaches linear congruences in $m$ digits for $mq\le 2^{191}$, and bilinear ones with eight terms for $q\le 2^{91}$. [The code](../../code/shared/blake3-proof/prover/src/product_rows.rs) fixes ML-DSA's $q$. It uses $\lambda=32$, at most four limbs and bases in $K$, and its assertions need $`q<2^{24}`$.

## D. The ring check

ML-DSA's verifier computes $w=Az+ct$, where $z$ and $c$ come from the signature, and $A$ and $t$ from the public key. (Our $t$ is the standard's $-2^{13}t_1$.) The entries are polynomials in $`R_q=\mathbb{Z}_q[Y]/(Y^{256}+1)`$, with $q=8380417$. The matrix $A$ is $k\times l$, with $(k,l)=(6,5)$ in ML-DSA-65 and $(8,7)$ in ML-DSA-87. Pairs of figures follow this order.

We check the equation as an implementation would compute it, through the number-theoretic transform. A hat denotes the values of a polynomial at the 256 odd powers of 1753, whose 256th power is $-1$. At each of these coordinates, and for each $`i<k`$, we need

```math
\sum_{j<l}\hat{A}_{ij}\hat{z}_j+\hat{c}\,\hat{t}_i\equiv\hat{w}_i\pmod q.
```

The transform is linear with public coefficients, so lookups do it. So is multiplication by a public $A$, which is the case of a shared matrix. Only products of two hidden values need power leaves: $`\hat{c}\,\hat{t}_i`$ always, and $`\hat{A}_{ij}\hat{z}_j`$ for the hidden $A$ of a standard key. The key is held already transformed.

### The constraints

The inputs are $`z_0,\ldots,z_{l-1},c,w_0,\ldots,w_{k-1}\in R_q`$. Each of their coefficients is held in at most ten digits, and is a fixed sum with one function of each digit. The code holds $z+2^{19}$ in 20 bits and $c+1$ in 2 bits. With $\gamma=(q-1)/32$, it holds $w$ as $2\gamma v$, with $v+2^{23}$ in 24 bits; since $32\gamma\equiv-1$, this means that $v\equiv-16w$.

**The transform.** A butterfly maps $(a,b)$ to $(a+\zeta b,a-\zeta b)$, and the transform has eight levels of them. Two levels act on four values as a $4\times 4$ matrix modulo $q$, and one constraint applies that matrix by Corollary 2(a). Side 0 has the digits of the four inputs, up to 40, each with a reduced table of four limbs. Side 1 reads the four outputs, which are not reduced.

An output is given the width of the largest possible sum. That is below $`40q<2^{29}`$, so it fits in ten digits again, and the next stage can take it as it is. A whole transform is thus four stages of 64 constraints, with no quotient anywhere. The exception is a polynomial whose transform must serve as bases: $c$, and also $z$ if $A$ is hidden. Its last stage is 256 defining constraints over $K$, by Corollary 2(b). Constraints with several limbs are over $F$. They form a program of their own, which shares only digits with the program over $K$.

**A public matrix.** For each coordinate and each half of the $k$ equations, one constraint with $k/2$ limbs computes outputs $`\upsilon_i\equiv\sum_j\hat{A}_{ij}\hat{z}_j`$. The $10l$ digits of the $`\hat{z}_j`$ do not fit on one side. So those with $`j<4`$ go on side 0, with tables reduced from $`\hat{A}_{ij}`$, and those with $j\ge 4$ go on side 1, with tables reduced from $`-\hat{A}_{ij}`$. Side 0 also has the offset $10(l-4)q$ in each limb, which keeps the difference non-negative. Like every offset here, it is added to the table of one lookup and takes no slot. Side 1 also has the readings of the $\upsilon_i$. These are below $`70q<2^{30}`$, so ten digits hold them. At $l=7$ each of these constraints is split by one link.

**The last constraints.** For each $i$ and each coordinate, one closing constraint over $K$ states the congruence. It has $n=1$ hidden coefficient of the key, $`\hat{t}_i`$, or $n=l+1$ if the $`\hat{A}_{ij}`$ are hidden too. Coefficient $j$ is a 23-bit string $x_j$, whose bits drive power leaves of the base for $\hat{c}$ or $`\hat{z}_j`$.

To use the gates of both sides, we put the leaves for the bits in a fixed bit mask $N_j$ on side 1, and the others on side 0. Bits on side 1 count negatively, so the string is *read* as the integer $a_j=(x_j\oplus N_j)-N_j$. The other factors are:

- reduced lookups on side 0 for $\upsilon_i$, if $A$ is public, and for $`-\hat{w}_i`$; digits of $`\hat{w}_i`$ that do not fit go on side 1, with the other sign;
- the offset $(10+\sum_jN_j)q$ on side 0;
- the reading of $qk'$ on side 1, with $k'$ wide enough for $2^{23}n+30$.

At most five links split such a constraint. With a public $A$ the whole check [has](../../code/signing/product-lane-signature-proof/parameters.out) 5,376 / 7,424 product constraints, and with a hidden one 11,968 / 17,984. These counts include a group of 64 that is set aside for the two dummies.

**Lemma 9 (the ring check).** Let the constant bit be 1, and count the constraints of (bits) on monomials among the constraints. For all input bits and all strings $x_j$, the constraints have a solution if and only if $`\sum_jA_{ij}z_j+ct_i=w_i`$ in $R_q$ for all $i$, where the hidden coefficients of $\hat{t}$ and $\hat{A}$ are the $a_j$ modulo $q$. Under the bit mask $N$, every residue $a$ has the encoding $((a+N)\bmod q)\oplus N$, and 8,191 residues have a second one.

*Proof.* A level of butterflies is the isomorphism from $`\mathbb{Z}_q[Y]/(Y^{2m}-\zeta^2)`$ to the product of its quotients by $Y^m-\zeta$ and $Y^m+\zeta$. So eight levels give the hat map, which is a ring isomorphism onto $`\mathbb{Z}_q^{256}`$.

*Only if.* By Corollary 2(a) and (b), the outputs of each stage and the exponents of the bases are congruent to the transform's values. In a constraint for a public $A$, both sides of each limb are below $`70q+2^{30}<2^{32}`$. So $`\upsilon_i\equiv\sum_j\hat{A}_{ij}\hat{z}_j`$ by Lemma 8(c). In a last constraint, the signed sum of the $`x_{j,b}2^b`$ is $a_j$, since $x\oplus N$ complements the bits in $N$. Whatever the prover commits to,

```math
|\Delta|\le 8\cdot 2^{23}\cdot 64q+(2^{26}+40)q+2^{27}q<2^{56}.
```

So $\Delta=0$, which modulo $q$ is the equation at this coordinate.

*If.* Set the outputs to their sums, and reduce the bases. Then $\upsilon_i$ is side 0 minus at most $10(l-4)$ values below $q$, so it is non-negative and fits. In a last constraint, a base with exponent $\varepsilon_j$ has $-N_jq\le a_j\varepsilon_j\le(2^{23}-N_j)q$. So $\Delta+qk'$ lies in $[0,(2^{23}n+30)q)$. It is a multiple of $q$, so some $k'$ makes $\Delta=0$. The elements exist by Lemma 8(a).

Finally, $a_j$ runs over $2^{23}=q+8191$ consecutive integers, which gives the count of encodings. $\square$

### What the rest of the circuit must do

Lemma 9 covers the ring equation alone. ML-DSA's ranges, hints, sampler and hashes are further constraints of (bits), as in [the page on hidden standard signatures](hidden-stock-signatures.md).

An account names its key by a *handle*, the hash of the key's words as these constraints read them. Nothing in the circuit shows that those words came from a real ML-DSA public key. The bound on theft, Theorem 1 of that page, needs no such check if the signing device computes the handle itself.

The handle must name the parameter set, the matrix seed, the bit masks and the order of the words, since another packing reads the same bits as another key. In our code this name also enters key derivation, so repacking changes addresses. With a public $A$, the number of blocks depends on the matrix, so its seed is fixed before the shape.

Neither handles nor witnesses are unique. On average, [we compute](../../code/signing/product-lane-signature-proof/parameters.out) that 1.5 / 2.0 coefficients of a key have two encodings if $A$ is public, and 9 / 16 if it is hidden. So two different handles need not be two different keys, and no identifier that must be unique may be derived from a witness word of these constraints.

Unique encodings would be cheap. For $y=x\oplus N$, the test $`y<q=2^{23}-2^{13}+1`$ fails exactly when the top ten bits are all 1 and the low thirteen are not all 0. That takes 22 ANDs of words for every 64 coefficients, or 528 / 704 in all with a public $A$, and 3,168 / 5,632 with a hidden one.

## E. The stand-alone proof

The lane shares its commitment with a general circuit, and keeps its tables fixed for the sake of merge proofs. Now we give up both, and design a proof for one kind of statement: some rounds of Keccak, some quadratic constraints, and a ring equation with a public matrix. Section F puts ML-DSA in that form. Three ideas keep the proof short.

**One tree and a pin.** The witness fits in fewer than 64 rows of 128 words. Rows so short can be encoded at a very low rate, and the first shape of Section H evaluates each at over 100,000 points. Through Fact 4, every opened point is then worth about 8.5 bits of soundness, so 14 openings of one Merkle tree are enough, with some grinding. The pin also fixes a single table before any constraint is tested. No list of candidates multiplies the later errors, and 128-bit challenges will do.

**Compress, then exponentiate.** The lane commits to every stage of the transform. Here the ring equation is instead evaluated at a random point, in an extension of $`\mathbb{F}_q`$ of degree 6, and a short sumcheck removes its one hidden product, $`c\,t`$. What remains is a single linear equation in the committed bits. Its six coordinates are congruences like the one in the opening example, only with about 100,000 terms. The prover supplies six quotients, packs three congruences into each of two exponents, and proves two long products.

**Triples that are never verified.** Most of our sumchecks end in a product of two hidden values, while the verifier can only carry claims that are affine in the pads. A *triple* bridges the gap. It is three pads $(p,p',p'')$, honestly with $p''=pp'$. To *multiply* hidden values $a,a'$ at the *scale* $\epsilon$, the prover sends $a^{+}=a+\epsilon p$ and $a^{\prime+}=a'+\epsilon p'$. The verifier then holds three affine expressions:

```math
a=a^{+}-\epsilon p,\qquad a'=a^{\prime+}-\epsilon p',\qquad[aa']=a^{+}a^{\prime+}-\epsilon(a^{+}p'+a^{\prime+}p)+\epsilon^2p''.
```

If the triple has the error $\delta=p''-pp'$, then $[aa']=aa'+\epsilon^2\delta$. At a fixed scale, a cheating prover could choose $\delta$ to cancel an error elsewhere. But the scale is a challenge, drawn once both errors are fixed, so they cancel only by luck. The triples therefore need no check of their own.

### The relation

Now $F=K[y]/(y^2+Xy+1)$, and $g\in F$ has order $2^{128}-1$, which is checked at setup. With $q$ as in Section D, let $`E=\mathbb{F}_q[x]/(x^6-10)`$. This is a field, because 10 is a primitive root and both 2 and 3 divide $q-1$. A challenge in $E$ has six coordinates, each a 64-bit or 42-bit string reduced modulo $q$. The largest probability of a value is $`\pi_{64}`$ or $`\pi_{42}`$, and both are below $2^{-137.99}$.

The prover holds words $b_w$ for $`w<n_w`$, with bits $b(w,i)$. The first $n_l\le 2^{11}$ are the *linear words*, whose bits may enter an exponent. Among them, 46 hold 19 pads in $E$, at 23 bits per coordinate, read modulo $q$. An honest prover draws each coordinate uniformly from $[0,q)$, apart from the product in their one triple. Two more, $`w_0^{*}`$ and $`w_1^{*}`$, are *late*: they will carry the quotients, which depend on challenges. All the other words are the witness. It is valid if three clauses hold, with constants that the statement fixes.

- (layers) Each *segment* $`j<n_s\le 2^8`$ is four quadratic rounds on $`\mathbb{F}_2^{1600}`$: $`\mathrm{out}_j=\mathsf{R}_{j,3}\mathsf{R}_{j,2}\mathsf{R}_{j,1}\mathsf{R}_{j,0}(\mathrm{in}_j)`$. A round has Keccak's form, $`\mathsf{R}_{j,n}(a)=\Lambda_1a\circ\Lambda_2a+\Lambda_3a+\mathrm{rc}_{j,n}`$, with fixed linear maps $\Lambda_i$. The input $`\mathrm{in}_j`$ is affine in witness bits, and each coordinate of $`\mathrm{out}_j`$ is a witness bit or a constant. The states in between are never committed.
- (rows) $A_yB_y=C_y$ in $K$ for $`y<2^{15}`$, where $A_y,B_y,C_y$ are $K$-affine forms in witness bits.
- (ring) $`c\,t_i=\ell_i`$ in $R_q$ for $`i<k`$, and $`\ell^{*}=0`$ in $`\mathbb{Z}_q`$. All the coefficients are $`\mathbb{Z}_q`$-affine in witness bits of the linear words.

### The committed table

The table $W$ has $R$ rows, with $12\le R\le 61$, and $\kappa$ columns in four groups.

- The first 128 columns hold the words, with word $w$ in row $\lfloor w/128\rfloor$ and column $w\bmod 128$. In place of the late words, they hold uniform $u_0,u_1$. The words $`n_w\le w<128R`$, at least 192 of them, are uniform *masks*.
- Next come $t+1$ uniform *tail* columns, where $`t<128`$ is the number of openings.
- Then come 12 uniform columns $I_p$.
- Last is the *pad zone*. It is filled column by column with 631 pads in $F$, of two entries each, in their order of use. Its last column $`p^{*}`$ holds at least one entry of a pad, and is completed by uniform *fillers*, which must include rows $R-2$ and $R-1$.

The prover also draws uniform vectors $G\in F^{\kappa}$ and $U_0\in K^{\kappa+\rho-1}$, to mask the folded row and the pin. All are encoded on the $n=t2^d$ points $\omega_x$ with $`2^d\le x<(t+1)2^d`$, where $d\ge 8$. These points are split into $t$ *strata* of $2^d$ each.

### The protocol

Steps 1 to 3 reduce (layers) and (rows) to one linear claim on the bits. Steps 4 and 5 take (ring) through the exponent, to a claim on the leaves of two product trees. Steps 6 and 7 turn both claims into one about words, and steps 8 and 9 open it. Step 2 follows the layer-by-layer protocol of [Goldwasser, Kalai and Rothblum](https://doi.org/10.1145/1374376.1374396), which [Thaler](https://eprint.iacr.org/2013/351) refines for regular and data-parallel circuits. The descent in step 5 is a masked form of the protocol for products that BitZ takes from Thaler's paper.

All sumcheck rounds are padded, so the verifier cannot make a sumcheck's final test when it arises. It *records* the test as a *zero claim*, an affine expression in the pads that step 7 will check. A number in square brackets gives the bits of grinding on each challenge concerned.

- **0. Commit and pin.** Let $`U_1,\ldots,U_{R+2}`$ be the rows of $W$ and the two components of $G$. Send the oracle of their values, and those of $U_0$. $\to$ the seed of Fact 4. Send $g_0=U_0+\sum_iz_iU_i$ as a polynomial. The statement is fixed by now.
- **1. Random points.** $\to(r,r^{\circ},r^{\dagger})\in F^{8+11+15}$ [9]. Put $m=\mathrm{eq}(r^{\circ},\cdot)$ on the 1,600 coordinates, and $`\Gamma=\sum_j\mathrm{eq}(r,j)\langle m,\mathrm{out}_j\rangle`$. Send, padded, the part $v_o$ of $\Gamma$ that reads witness bits.
- **2. Back through the rounds.** For $n=3,2,1,0$, turn the claim on the output of round $n$ into a claim on its input. Let $a_j$ be the input of $`\mathsf{R}_{j,n}`$, as computed from $`\mathrm{in}_j`$, and zero for $j\ge n_s$. Define the tables $\beta_i=\Lambda_ia$.
  - Add $`\sum_{j<n_s}\mathrm{eq}(r,j)\langle m,\mathrm{rc}_{j,n}\rangle`$ to $\Gamma$.
  - On $`\tilde{m}(\tilde{\beta}_1\tilde{\beta}_2+\tilde{\beta}_3)`$, run 8 eq rounds of degree 2 at $r$ over the segments [5], and 11 plain rounds of degree 3 over the coordinates [6]. The last challenge also contains a scale $\epsilon$ [8].
  - At the end point $(x,x^{\circ})$, multiply $`\tilde{\beta}_1`$ and $`\tilde{\beta}_2`$, and send $`\tilde{\beta}_3`$ padded. Record $\Gamma+\tilde{m}(x^{\circ})([\beta_1\beta_2]+\beta_3)$. $\to\gamma$ [5].
  - Set $\Gamma=\beta_1+\gamma\beta_2+\gamma^2\beta_3$, $r=x$ and $m=(\Lambda_1+\gamma\Lambda_2+\gamma^2\Lambda_3)^{\top}\mathrm{eq}(x^{\circ},\cdot)$.
- **3. The quadratic constraints.** With $\Gamma'=0$, run 15 eq rounds of degree 2 at $r^{\dagger}$ on $\tilde{A}\tilde{B}+\tilde{C}$ [5], the last with a scale $\epsilon$ [6]. Multiply $\tilde{A}$ and $\tilde{B}$. $\to\gamma'$ [6]. Add five equations, with the powers $1,\ldots,\gamma^{\prime 4}$: $`\Gamma=\sum_j\mathrm{eq}(r,j)\langle m,\mathrm{in}_j\rangle`$, the definitions of $v_o$, $A$ and $B$, and $\Gamma'+[AB]=\tilde{C}$. The sum has the form $\Gamma_B=\sum\mathrm{wt}(w,i)b(w,i)$, with $\mathrm{wt}=0$ off the witness.
- **4. Compress the ring equation.** $\to(r_E,s_E)\in E^2$ [3]. These are drawn from 64-bit strings, and the later challenges in $E$ from 42-bit strings.
  - With all polynomials reduced in $R_q$, put $`\tau_u=\sum_is_E^i\,(Y^ut_i)(r_E)`$ for $`u<256`$, and $\Gamma_E=\sum_is_E^i\ell_i(r_E)$. The claim is that $\Gamma_E=\sum_uc_u\tau_u$.
  - Run 8 plain rounds of degree 2 over $E$ on $\tilde{c}\tilde{\tau}$, the last with a scale $\epsilon_E$. Multiply $\tilde{c}$ and $\tilde{\tau}$. $\to\beta\in E$.
  - Add four equations, with the powers $1,\ldots,\beta^3$: $\Gamma_E=[c\tau]$, the definitions of both factors, and $`\ell^{*}=0`$. The sum is an equation $\sum\mathsf{a}(w,i)b(w,i)=\mathsf{v}$ in $E$, over the linear words that are not late. Read its coordinates $`\mathsf{a}_j,\mathsf{v}_j`$, for $`j<6`$, as integers in $[0,q)$.
- **5. Into the exponent.** Let $`k_j=2^{17}-1-\lfloor\sum\mathsf{a}_jb/q\rfloor`$, so that $`\sum\mathsf{a}_jb+qk_j=\mathsf{v}_j+q(2^{17}-1)`$ over the integers.
  - For $`\vartheta<2`$, the late word $`b_{w_{\vartheta}^{*}}`$ packs $`k_{3\vartheta},k_{3\vartheta+1},k_{3\vartheta+2}`$ in 17 bits each. Send $`D_{\vartheta}=b_{w_{\vartheta}^{*}}+u_{\vartheta}`$, which commits to it without a second tree.
  - Pack three equations as limbs of 42 bits. Put $`T_{\vartheta}(w,i)=1+g^{\mathsf{e}}`$, where $`\mathsf{e}=\sum_{j<3}2^{42j}\mathsf{a}_{3\vartheta+j}(w,i)`$ on the words of step 4, $\mathsf{e}=2^{42j+o}q$ at bit $o$ of $`k_{3\vartheta+j}`$, and $\mathsf{e}=0$ elsewhere. The factors $`1+T_{\vartheta}b`$ should multiply to $`Y_{\vartheta}=g^{\mathsf{y}}`$, where $`\mathsf{y}=\sum_j2^{42j}(\mathsf{v}_{3\vartheta+j}+q(2^{17}-1))`$.
  - Arrange the factors in two trees. The leaves are $`V_{16}(\vartheta,i,w)=\prod_{i'\in\{i,i+32\}}(1+T_{\vartheta}(w,i')b(w,i'))`$, for $`i<32`$ and $`w<2^{11}`$. Above them, $`V_{n-1}=L_n\circ R_n`$, where $L_n$ and $R_n$ are the halves of $V_n$ along a fixed variable other than $\vartheta$.
  - $\to\mu_0$ [5]. Set $\Gamma=\tilde{Y}(\mu_0)$, at the point $(\mu_0)$.
  - Descend the trees. For $n=1,\ldots,16$, run $n$ eq rounds of degree 2 on $`\tilde{L}_n\tilde{R}_n`$ [5], multiply at the scale $`\mu_{n-1}`$, and record $\Gamma+[LR]$. $\to\mu_n$ [5]. Set $\Gamma=(1+\mu_n)L+\mu_nR$, at the rounds' end point extended by $\mu_n$. The last challenge, $`\mu_{16}`$, comes with another, $\beta'$.
- **6. Sum over words.** Write the point as $(r^{(1)},r^{(2)})\in F^{6+11}$. The leaves and the claim of step 3 are both sums over words, and together their summand is $`\Upsilon(x;s)=\mathrm{eq}((r^{(2)},0,0),x)\sum_{\vartheta,i<32}\mathrm{eq}(r^{(1)},(\vartheta,i))\prod_{i'}(1+\tilde{T}_{\vartheta}(x,i')s_{i'})+\beta'\sum_{i<64}\widetilde{\mathrm{wt}}(x,i)s_i`$.
  - With $\Gamma:=\Gamma+\beta'\Gamma_B$, run 13 plain rounds of degree 5 over the word indices on $\Upsilon(\cdot;\tilde{b}(\cdot))$ [7], with challenges $x$. The masks count as words, and $b=0$ from $128R$ on.
  - Send $s_i=\tilde{b}(x,i)$ in the clear for $`i<64`$, and record $\Gamma+\Upsilon(x;s)$.
- **7. The ring switch.** $\to(\alpha,\sigma_0,\ldots,\sigma_7)$ [11]. Take the equation $\sum_iX^i\mathsf{P}(s_i)=\sum_w\mathsf{P}(\mathrm{eq}(x,w))b_w$, with the $\mathsf{P}$ of Lemma 3 at $\mathsf{b}=8$. Add $\alpha^n$ times the $n$-th zero claim, for $n=1,\ldots,21$. Collect terms as $\langle W,\Omega\rangle=\theta$.
- **8. Fold and mask.** Run steps 8 and 9 of Section B, with the entries of $G$ on $I_p$ as pads, and with challenges $r''$ and $\lambda$ [5]. Send the whole vector $f=f_W+\lambda G$. The verifier checks that $\langle f,\lambda\Omega'+\Xi\rangle=e_0+\lambda\theta+\lambda^2e_2$.
- **9. Open.** $\to$ one point in each stratum [$`\mathsf{g}_q`$]. A point *passes* if it lies in $\mathcal{S}(g_0)$, and $\hat{f}$ equals $`\sum_{\eta}\mathrm{eq}(r'',\eta)U_{\eta+1}+\lambda(U_{R+1}+yU_{R+2})`$ there. Accept if all $t$ points pass.

The challenges are **good** if three conditions hold.

- All 22 scales, $\lambda$ and $`\Omega'[p^{*}]`$ are nonzero. The last depends only on challenges, since the pads in column $`p^{*}`$ belong to step 6.
- The $\mathrm{eq}(x,w)$, taken over the masks, span $F$ over $`\mathbb{F}_2`$.
- $\mathrm{eq}(r'',R-2)$ and $\mathrm{eq}(r'',R-1)$ span $F$ over $K$.

### Soundness

**Theorem 3 (soundness of the stand-alone proof).** The protocol has the round-by-round knowledge errors below. For the shapes of Section H, grinding brings all of them to $2^{-132}$ or less.

| Challenge | Error before grinding | Bits after grinding |
|---|---|---|
| Seed | $\varepsilon_1$ of Fact 4, with $w=R+2$ | See Section H |
| Step 1 | $19/2^{128}$ | 132.8 |
| A round of degree $a$ over $F$, with or without a scale, the folds of step 8 included | $a/2^{128}$ | At least 132.0 |
| $\gamma$, $\mu_n$, $\lambda$ | $2/2^{128}$ | 132.0 |
| $\gamma'$ | $4/2^{128}$ | 132.0 |
| $(r_E,s_E)$ | $`(254+k)\pi_{64}`$ | 133.0 |
| A round over $E$ | $`2\pi_{42}`$ | 137.0 |
| $\beta$ | $`3\pi_{42}`$ | 136.4 |
| Step 7 | $2^7/2^{128}$ | 132.0 |
| Step 9 | $`((A^{*}-1)/n)^t`$ | See Section H |

*Proof.* The first bad set holds the seeds that Fact 4 excludes, whatever the statement. The last holds the tuples of passing points if fewer than $`A^{*}`$ points pass, and is empty otherwise. Its probability is a product of $t$ densities, one for each stratum, whose mean is at most $`(A^{*}-1)/n`$. So we must show that, without a witness or an earlier bad challenge, fewer than $`A^{*}`$ points pass.

If $`|\mathcal{S}(g_0)|<A^{*}`$, we are done. Otherwise, find the $D$ and $P_i$ of Fact 4 by linear algebra. The fractions $P_i/D$ do not depend on which solution is found. Put $`P_G=P_{R+1}+yP_{R+2}`$ and $`P=\sum_{\eta}\mathrm{eq}(r'',\eta)P_{\eta+1}+\lambda P_G`$. The polynomial $D\hat{f}+P$ has degree below $`\kappa+\rho-1\le A^{*}`$, and vanishes at every passing point. So it is enough to force $D\hat{f}\ne P$.

The pin only makes the rows fractions, and we want polynomials. Call a member of $F[Y]$ *legal* if it is $D$ times a polynomial of degree below $\kappa$, as $D\hat{f}$ is. The legal polynomials form a subspace, and $P_G$ is legal exactly when both its parts are. If some $P_i$ is illegal, take a linear functional that kills the subspace but not $P_i$. It shows that each fold of step 8, and then $\lambda$, makes the whole remaining family legal for at most one value. Away from those values, $P$ is illegal.

Otherwise $`(W,G)=(P_i/D)_i`$ is a single table, fixed before the second challenge, and the extractor outputs its witness words. The table fixes all the pads, and every triple's $\delta$. Suppose that the witness is invalid. As in Theorem 1, we follow a failed clause from challenge to challenge. Zero claims and definitions join the conjunction when they are made.

- *Step 1.* (layers) says that the table $\mathrm{out}+\mathsf{RRRR}(\mathrm{in})$ on 19 variables is zero, and (rows) says the same of $AB+C$ on 15. The new clauses say that their extensions vanish at the points drawn, so Lemma 2(a) applies. If the first does not vanish, then $v_o$ is false, or $\Gamma$ differs from the sum for the computed outputs.
- *Step 2.* The clause is that $\Gamma$ is the remaining sum (Lemma 1). After the last round it is $`d(x_{\mathrm{last}})+\tilde{m}(x^{\circ})\epsilon^2\delta=0`$, where $d=\bar{g}+g\ne 0$. Whatever $\delta$ is, this is a nonzero polynomial in $`x_{\mathrm{last}}`$ and $\epsilon$, of total degree at most 3. If that clause fails, then either the zero claim fails or some $\beta_i$ that the verifier holds is false. In the second case the new error is a nonzero polynomial in $\gamma$, of degree at most 2. The true value of the new $\Gamma$ is $\sum_j\mathrm{eq}(x,j)\langle m,a_j\rangle$, and $a_j$ is the output of the round below.
- *Step 3.* Argue likewise, with $d+\epsilon^2\delta$. If that is nonzero and $A,B$ are true, the fifth equation fails. So some coefficient in $\gamma'$ is nonzero.
- *Step 4.* By linearity, $\sum_uc_u\tau_u=\sum_is_E^i(ct_i)(r_E)$. So a false ring equation gives a nonzero polynomial in $(r_E,s_E)$, of degree at most $255+k-1$. The rest is as in step 3, over $E$. If only $`\ell^{*}=0`$ fails, the coefficient of $\beta^3$ is nonzero.
- *Step 5.* Let $\delta_n$ be the error of the triple of level $n$, with $`\delta_{17}=0`$. After $\mu_n$ the clause is $`\Gamma=\tilde{V}_n(\text{point})+\mu_n^2\delta_{n+1}`$.
  - Suppose that the equation of step 4 fails in coordinate $j$. For any $`D_{\vartheta}`$, the root $V_0(\vartheta)$ is $g$ raised to an exponent with the limbs $`\sum\mathsf{a}_jb+qk_j<2^{18}q<2^{42}`$, and limb $j$ differs modulo $q$ from that of $\mathsf{y}$. By Lemma 8(c), some $`d_{\vartheta}=V_0(\vartheta)+Y_{\vartheta}`$ is nonzero. Hence so is the polynomial $(1+\mu_0)d_0+\mu_0d_1+\mu_0^2\delta_1$.
  - The rounds of level $n$ follow Lemma 1 for $`\tilde{L}\tilde{R}+\mu_{n-1}^2\delta_n`$, since eq weights sum to 1. At their end, either the zero claim fails, or the errors $(d_0,d_1)$ of $(L,R)$ are not both zero and the same polynomial appears in $\mu_n$.
  - At $n=16$, the error of the merged claim is $`(1+\mu_{16})d_0+\mu_{16}d_1+\beta'd_B`$, where $d_B$ is the error of $\Gamma_B$.
- *Steps 6 and 7.* The sum of $\Upsilon$ over the cube is $`\tilde{V}_{16}(\text{point})+\beta'\sum\mathrm{wt}\,b`$. So at the end either $s$ is false, and Lemma 3(b) applies, or a zero claim fails, and Lemma 3(a) leaves a nonzero polynomial in $\alpha$ of degree at most 21.
- *Step 8.* By Lemmas 1 and 6, the true $f_W+\lambda G$ fails the check. So the sent $f$ differs from it, and $D\hat{f}\ne P$. $\square$

### Privacy

The **simulator** needs no witness, because nearly everything in a view is uniform. It sends uniform values of the right format (elements of $E$ in step 4) for every message up to $e_0$ and $e_2$. It sends an $f$ that is uniform among the vectors that pass the check. In each opened symbol it draws uniform entries of $W$, and sets those of $G$ and $U_0$ so that the point passes. It outputs nothing if the challenges are not good.

**Theorem 4 (privacy of the stand-alone proof).** Leave grinding aside. For a valid witness, the verifier's checks hold for all random values and all challenges. On good views, $p_w(v)$ equals the simulator's probability. Challenges drawn as the protocol says fail to be good with probability below $2^{-62}$.

*Proof.* Fewer than $2^{17}$ bits have $\mathsf{a}\ne 0$, so $`0\le k_j<2^{17}`$ and the limbs agree. With $\delta=0$ and true messages, every error in the proof of Theorem 3 is zero.

Fix good challenges. The weights $\Omega$ vanish on the tail, on $I_p$ and on the fillers, while $\Xi$ is supported on $I_p$ and has an entry 1. Fix the last tail column, and the fillers outside rows $R-2$ and $R-1$. Then apply Lemma 4 to the following blocks.

1. The 18 pads in $E$ other than the triple's product are uniform, with reduced coordinates. They mask the messages of step 4, whose true values read the witness. This fixes $\mathsf{a}$, $T$ and the $k_j$.
2. $u_0$ and $u_1$ mask $D_0$ and $D_1$.
3. The mask words mask $s$, by the span over $`\mathbb{F}_2`$ in each bit position.
4. The pads in $F$, other than the triples' products, mask the remaining padded and scaled messages of steps 1 to 6. Their true values read the witness and blocks 1 and 3. This fixes $\Omega$.
5. The two remaining fillers mask $\phi=\langle f_W,\Omega'\rangle$.
6. $G$ on $I_p$ masks the round messages of step 8, which read neither the tail nor $I_p$ of $W$.
7. $W$ on $I_p$ masks $f$ there.
8. The first $t$ tail columns mask the opened entries of $W$, because $`\chi_{128+j}=s_7\chi_j`$ and $s_7\ne 0$ on the domain.
9. $G$ off $I_p$ masks $f$ there.
10. $U_0$ masks $g_0$.

Now $e_2=(\langle f,\Omega'\rangle+\phi)/\lambda$, and the check determines $e_0$. So $(\phi,f)\mapsto(e_0,e_2,f)$ is a bijection onto the values that pass. As $\lambda\Omega'+\Xi\ne 0$, the simulator samples this set uniformly too. The other opened entries are forced.

It remains to count the challenges that are not good. $`\Omega'[p^{*}]`$ is a nonzero polynomial in them, of degree at most $21+17+6$, and a scale is zero with probability $2^{-128}$ or at most $`\pi_{42}`$. So the two spans dominate. The indices $R-2$ and $R-1$ differ in their lowest bit. So, off 12 roots, the ratio of their eq weights takes each value with probability at most $2^{-128}$, and lies in $K$ with probability at most $2^{-64}$.

For the masks, let $`\mathcal{V}_j`$ be the $`\mathbb{F}_2`$-span of $`\mathrm{eq}(x_{<j},\cdot)`$, so that $`\mathcal{V}_{j+1}=\mathcal{V}_j+x_j\mathcal{V}_j`$. The dimension doubles from $2^j$ unless $x_j$ is zero or a ratio of nonzero members, which excludes at most $2^{2\cdot 2^j}$ values. So $`\dim\mathcal{V}_6=64`$, except with probability $2^{-64}(1+2^{-31})$. Let $\mathcal{U}$ be its annihilator under the trace form, which has size $2^{64}$.

The masks include row $R-1$ and the upper half of row $R-2$; call the weights of these rows $`\mathsf{w}_1`$ and $`\mathsf{w}_0`$. If the masks do not span, then some $a\ne 0$ has $`a\mathsf{w}_1,a\mathsf{w}_1x_6,a\mathsf{w}_0x_6\in\mathcal{U}`$. Off 13 roots, all three are nonzero. Each of the fewer than $2^{192}$ choices for them fixes the independent values $x_6$ and $`\mathsf{w}_0/\mathsf{w}_1`$, so this case costs $2^{-64}$. The total is below $3.1\cdot 2^{-64}$. $\square$

### The non-interactive proof

We compile as in Section A, with these rules.

- A family is (kind, shape number, index), in a range of tweaks that no circuit evaluates and the base proof does not use. A table gives each combination of format, parameter set and shape its own shape number, so that a family names one call of one layout.
- A Merkle leaf is a chain with no salt, over the rows of $W$ in order, then $G$ and $U_0$. Each call has a family of its own. The first call takes the first 12 words, and each later call takes 8 more, with the previous digest as key. Each stratum has a binary tree, and the roots are chained.
- The first key of the transcript is a digest $\mathsf{sid}$ of the format label, all constants of the relation other than the statement, the shape, its number and the grinding table. It is computed without $H$, so it is fixed first, as the knowledge game requires. The prover's build is no part of it, and enters only the prover's randomness (Section G).
- The statement is absorbed into the transcript before the first challenge, but not sent.
- The prover takes the least nonce, and aborts if there is none below $2^{28}$. Grinding is never more than $\mathsf{g}=21$ bits. A nonce is sent at seven bits to a byte, in the fewest bytes. The verifier refuses any other encoding, and any nonce of $2^{28}$ or more, so that a nonce never reaches the family's bits.

The leaves need no salt because of the one spare tail column: after $t$ openings, it still leaves every other symbol unpredictable. To state this, we use the *simulation game*. The adversary queries $H$, and makes $N$ adaptive requests, each a statement with a valid witness, and each answered by one attempt at a proof. It must tell the prover from a simulator that sees only the statements, and may overwrite entries of $H$.

**Theorem 5 (the compiled stand-alone proof).** (a) For the shapes of Section H, Lemma 7 holds with $\varepsilon=2^{-132}$. (b) With true randomness and classical queries, the advantage in the simulation game is at most $NQ'/2^{256}$, where $Q'$ counts all queries, including the provers'.

*Proof.* (a) The layout is readable, with nonces read as input, and Theorem 3 applies.

(b) Change the prover so that it draws fresh outputs for all the calls in its leaf chains. When an attempt gives a proof, it writes those of the opened leaves into $H$. It never writes the others, which are *hidden*. The games agree until the input of an attempt's leaf-chain call equals that of an earlier query by anyone else, or a later query equals a hidden input.

In the new game, the leaf digests are uniform and independent of the prover's randomness. The challenges are computed from them, from $H$ and from earlier messages. So is each least nonce, and we treat the search for it as part of computing the challenge, with a missing nonce counted as not good. By Lemma 5 and Theorem 4, the simulator can replace the prover in each attempt. It draws the digests, builds the trees and programs the opened chains.

We must still bound the event that separates the games, and we do so in the new one. Two calls of one attempt differ in their families. So pair an attempt with a query by another party, whose family names at most one call of the attempt. If that call is not the first of its chain, it has a fresh uniform key, which influences nothing if it is hidden. So the inputs are equal with probability $2^{-256}$.

A first call holds rows 0 to 11 at its point $x$. These are uniform when drawn, and at an unopened point they stay uniform given everything visible. To see this, let $Z$ vanish exactly on the opened points, with $Z=1$ after an abort. For any $`\xi_{\eta}\in K`$, add $`\xi_{\eta}s_7Z`$ to row $\eta$, which changes only tail columns. Add $`\lambda^{-1}\sum_{\eta}\mathrm{eq}(r'',\eta)\xi_{\eta}s_7Z`$ to $G$ if $f$ was computed, and add to $U_0$ whatever keeps $g_0$ the same. These shifts permute the prover's random values, keep all messages and opened symbols, and act transitively on the entries of $W$ at $x$. There are at most $NQ'$ pairs, and each falls under one of the two cases. $\square$

The bounds in (a) reach 1 at $Q=2^{128.4}$ classical queries, or $2^{64.3}$ quantum ones. The relation never calls the proof's own hash, so (a) is an ordinary random-oracle theorem. If a merge proof ran this verifier in its circuit, soundness would rest on the random-oracle heuristic (see [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118)), and the programming in (b) would have no meaning. A quantum analogue of (b) is open.

## F. The ML-DSA instance

ML-DSA's hashes fit (layers), and its ring equation fits (ring). That leaves the range checks, the rounding with hints, and the sampler that turns a hash into $c$. The first two turn out to need no constraints beyond (ring).

We follow FIPS 204, and pairs of figures are again for ML-DSA-65 / 87. Put $\gamma=(q-1)/32$, and $B_z=2^{19}-\beta_0-1$ with $\beta_0=196$ / 120. The polynomial $c$ has $\tau=49$ / 60 nonzero coefficients, and the hint $h$ has weight at most $\Omega_h=55$ / 75. Write $\mathsf{S}$ for SHAKE256. Take a key $pk=(\rho_0,t_1)$, a 6-byte context $ctx$ and a 32-byte message $M$. The verifier decodes the signature as $(\tilde{c},z,h)$, and computes

```math
tr=\mathsf{S}(pk),\qquad\mu=\mathsf{S}(tr\Vert 0\Vert 6\Vert ctx\Vert M),\qquad c=\mathrm{SampleInBall}(\tilde{c}),
```

```math
r=Az-2^{13}ct_1,\qquad w_1=\mathrm{UseHint}(h,r).
```

It accepts if and only if $`\Vert z\Vert_{\infty}\le B_z`$ and $\tilde{c}=\mathsf{S}(\mu\Vert w_1)$.

### Ranges and hints

A range needs no check if every pattern of bits lands inside it. For example, three bits with the weights 1, 2 and 2 reach exactly the integers from 0 to 5.

**Lemma 10 (ranges).** If $`2^n-1\le B<2^{n+1}`$, then the sums $`\sum_{i<n}2^ib_i+(B+1-2^n)b_n`$, over all bits $b_i$, are exactly the integers of $[0,B]$.

*Proof.* They form $[0,2^n)$ and $[B+1-2^n,B]$, and $0\le B+1-2^n\le 2^n$. $\square$

Roughly, UseHint returns the index of the multiple of $2\gamma$ nearest to $r$, or of the second nearest if the hint bit is set. So the prover can supply $w_1$, and show that $r-2\gamma w_1$ is small: within $\gamma$ for free, or within $2\gamma$ at the price of one hint. This is sound, and it is exact on all but three inputs, as in Lemma 3 of [the page on hidden standard signatures](hidden-stock-signatures.md).

Precisely, for $r\in[0,q)$ take $r_0\equiv r\pmod{2\gamma}$ in $(-\gamma,\gamma]$. If $r-r_0=q-1$, set $r_1=0$ and lower $r_0$ by one; otherwise set $r_1=(r-r_0)/2\gamma$. Then $\mathrm{UseHint}(0,r)=r_1$, and $\mathrm{UseHint}(1,r)$ is $r_1+1$ for $r_0>0$ and $r_1-1$ for $r_0\le 0$, modulo 16.

**Lemma 11 (hints).** (a) Let $r\equiv 2\gamma w_1+u+\gamma(p-p')\pmod q$, with $w_1\in[0,16)$, $u\in(-\gamma,\gamma]$ and bits $p,p'$. Then $\mathrm{UseHint}(h,r)=w_1$ for some bit $h\le p+p'$. (b) Every pair $(r,h)$ has such a form with $w_1=\mathrm{UseHint}(h,r)$ and $p+p'=h$, except $(0,1)$, $(q-2\gamma,1)$ and $(q-\gamma,0)$. The last has one with $p+p'=1$.

*Proof.* Multiplying by 16 removes the special case. Put $v=16r_0-r_1$. Since $32\gamma\equiv-1$, we have $v\equiv 16r\pmod q$. Also $-v\equiv r_1\pmod{16}$, $|v|\le 16\gamma=(q-1)/2$, and $r_0>0$ exactly when $v>0$.

The interval $(-q,q]$ holds two integers congruent to $16r$. One is $v$. The other is $v-q$ if $v>0$ and $v+q$ otherwise, and has absolute value above $16\gamma$. So each pair $(r,h)$ corresponds to one $\mathsf{E}\in(-q,q]$, with $h=1$ exactly when $|\mathsf{E}|>16\gamma$. Since $q\equiv 1\pmod{16}$, we get $\mathrm{UseHint}(h,r)=(-\mathsf{E})\bmod 16$.

(a) Let $\epsilon=u+\gamma(p-p')\in(-2\gamma,2\gamma]$, and take $\mathsf{E}=16\epsilon-w_1\in[2-q,q-1]$. If $p=p'$, then $|\mathsf{E}|\le 16\gamma$.

(b) Take $\epsilon=\lceil\mathsf{E}/16\rceil$, with $p=1$ exactly when $\epsilon>\gamma$, and $p'=1$ exactly when $\epsilon\le-\gamma$. Then $\epsilon$ leaves $(-2\gamma,2\gamma]$ only at $`\mathsf{E}\in\{q,1-q\}`$, and $p+p'\ne h$ only at $\mathsf{E}=-16\gamma$. $\square$

### The sampler

SampleInBall is a shuffle driven by rejection sampling. From its stream it reads sign bits $\varsigma_e$, and then bytes $B_0,B_1,\ldots$. In step $`e<\tau`$, with $i=256-\tau+e$, it skips bytes above $i$ and takes the next byte $J$. It sets $c_i:=c_J$, and then $c_J:=(-1)^{\varsigma_e}$.

So two addresses depend on hidden data: the cell that a step touches, and the byte that it takes. We mark each with a vector that has a single 1. Step $e$ commits to:

- vectors $N_e$ and $S_e$ of 256 bits, which mark the nonzero and the negative cells of $c$ so far, with $N_0=S_0=0$;
- the byte $J$, a vector $O$ of 256 bits that marks cell $J$, and that cell's contents $(\mathsf{n},\mathsf{s})$;
- vectors $P_e$ and $Z_e$ of 64 bits, where $P_e[u]$ says that the step looks at byte $e+u$, and $Z_e[u]$ that it takes it.

Each byte $`m<\tau+63`$ also has carries $`\mathsf{c}_{m,0},\ldots,\mathsf{c}_{m,7}`$, for its comparison with $i$. The *sampler constraints* below are over $`\mathbb{F}_2`$. We pack bytes and 64-bit pieces into $K$, so that one constraint of (rows) states several of these equations.

1. $O[x]=1$ implies $(J,\mathsf{n},\mathsf{s})=(x,N_e[x],S_e[x])$. That is, $O[x]$ times the packed difference is 0.
2. $O$ and $Z_e$ have odd weight.
3. $`N_{e+1}=N_e+(\mathsf{n}+1)O+\mathsf{n}\mathbf{1}_i`$ and $`S_{e+1}=S_e+(\mathsf{s}+\varsigma_e)O+\mathsf{s}\mathbf{1}_i`$.
4. $`P_e[u]=Z_{e-1}[u]+P_e[u-1]+Z_e[u-1]`$, with $`Z_{-1}=\mathbf{1}_0`$ and with zero at index $-1$.
5. $`Z_e[u]=P_e[u](1+\mathsf{c}_{e+u,7})`$ and $`Z_e[u](J+B_{e+u})=0`$.
6. $`\mathsf{c}_{m,k}`$ is the majority of three bits: $`\mathsf{c}_{m,k-1}`$ (or 0 for $k=0$), bit $k$ of $B_m$, and the sum of $P_e[m-e]$ over those $e$ with $`0\le m-e<64`$ for which $\tau-1-e$ has bit $k$ set.

**Lemma 12 (sampler).** The sampler constraints have a solution if and only if fewer than 64 bytes are skipped, and then $`N_{\tau}-2S_{\tau}=c`$.

*Proof.* When the algorithm looks at byte $m$, it has taken some $e$ bytes and skipped $u=m-e$. We show by induction on $m$ that, among the pairs with $e+u=m$, constraints 4 to 6 force $P$ to mark just that one, or none once it is out of range. Constraint 4 gives the case $m=0$. If only $(e,u)$ is marked, constraint 6 adds $\tau-1-e$ to $B_m$, which carries out exactly when $B_m>i$. So $Z_e[u]$ says whether the byte is taken, the other $Z$ for this $m$ vanish, and constraint 4 marks $(e+1,u)$ or $(e,u+1)$ next.

Each $Z_e$ thus has at most one 1. So all of them have odd weight exactly when every step takes a byte with $`u<64`$, and then $J$ is that byte. The vector $O$ vanishes off $J$ and has odd weight, so $`O=\mathbf{1}_J`$ and $(\mathsf{n},\mathsf{s})$ is cell $J$. Cell $i$ is empty before step $e$, since earlier writes are below $i$. So constraint 3 copies cell $J$ to cell $i$, and sets cell $J$ to $(1,\varsigma_e)$. This is right also for $J=i$, where $\mathsf{n}=\mathsf{s}=0$. Conversely, these values satisfy all the constraints. $\square$

### The whole relation

The statement is $\mu$. The parameter set, $ctx$ and the seed $\rho_0$ are constants in $\mathsf{sid}$. A public seed makes $A$ public, so that $Az$ is linear in the witness, and this is why the stand-alone proof needs a shared matrix.

- The linear words hold $t_1$ and $w_1$ in the standard's byte encodings, at 10 and 4 bits per coefficient, the bits $p,p'$ of each coefficient, and $`N_{\tau},S_{\tau}`$. With the weights of Lemma 10, they also hold $z+B_z$ ($B=2B_z$), $u+\gamma-1$ ($B=2\gamma-1$) and a slack $\sigma'$ ($B=\Omega_h$).
- (layers) is the 24 / 31 Keccak permutations that compute $tr$, $\mu$, $\tilde{c}$ and the first block of $\mathsf{S}(\tilde{c})$, cut into segments. The eight Keccak lanes that output $\mu$ are constants.
- (rows) is the sampler constraints on that block.
- (ring) is $c\cdot(-2^{13}t_1)=2\gamma w_1+u+\gamma(p-p')-Az$, with $`c=N_{\tau}-2S_{\tau}`$, and the count of hints, $\sum(p+p')+\sigma'-\Omega_h=0$.

**Theorem 6 (the relation is ML-DSA).** A valid witness gives $(t_1,M,\sigma)$ such that $\mu$ is their digest as above, and FIPS 204 accepts the signature $\sigma$ on $(ctx,M)$ under the key $(\rho_0,t_1)$. Conversely, an accepted $\sigma$ has a witness, except in three cases: 64 or more bytes are skipped; some coordinate has $`(r,h)\in\{(0,1),(q-2\gamma,1)\}`$; or the weight of $h$, plus the number of coordinates with $(q-\gamma,0)$, exceeds $\Omega_h$.

*Proof.* Segment by segment, the committed states are those of the sponges. So $tr$, $\mu$, $\tilde{c}$ and the stream are the standard's, and Lemma 12 gives $c$. Every string $t_1$ decodes. The integer $\sum(p+p')+\sigma'-\Omega_h$ is below $q$ in absolute value, so it is zero and $\sum(p+p')\le\Omega_h$. Then Lemma 11(a) gives an $h$ of weight at most $\Omega_h$ with $\mathrm{UseHint}(h,r)=w_1$. Let $\sigma$ be the standard's encoding of $(\tilde{c},z,h)$. Since $z$ and $h$ are within their bounds, it decodes to the same triple (Lemma 4 of [the page on hidden standard signatures](hidden-stock-signatures.md)), and both of the verifier's tests pass.

Conversely, the decoder admits only hints of weight at most $\Omega_h$. Apply Lemmas 10, 11(b) and 12. $\square$

For a uniform stream, [we compute](../../code/signing/product-lane-signature-proof/parameters.out) that 64 or more skips have probability $2^{-104.2}$ / $2^{-78.4}$. The exceptions for hints are far more common, at [an estimated](hidden-stock-signatures.md) $2^{-22}$ / $2^{-21}$, so the signer must test for them and sign again. For a threshold signer that means a new session.

### Use in a spend

On its own, the proof says only that somebody signed something. It gains meaning when the wallet proof publishes the same $\mu$, and shows that it is the digest of the account's key and of this transaction. This is the *digest form* of [the page on hidden standard signatures](hidden-stock-signatures.md). There, each *part* of a transaction spends under one *policy*, a small Merkle tree whose leaves each name two handles and the dates between which they may sign. The wallet proof makes every check on the policy:

- the path to a leaf, and the leaf's dates;
- that the leaf's two handles are equal, or that each has its own $\mu$;
- that the handle is the hash of the scheme's name, the type "direct" (a key that signs for itself), and $tr$;
- that the signed message covers this part, and that $M$ is the hash of that message and a salt;
- that $\mu$ is computed from $tr$ and $M$, under the context reserved for approvals.

The scheme's name and the hash domain of $M$ serve this form only. The checks on the path and the leaf are those of any form. Each published $\mu$ adds two hash calls, for the handle and for $M$, and one Keccak permutation, since the input of $\mu$ has 104 bytes. The signed message takes one more call. Since $\mu$ does not depend on $\sigma$, the wallet proof can be made before signing, though it fixes who will sign.

With correct circuits, Theorems 1 and 2 of that page then bound theft. Our Theorem 6 is their hypothesis on the relation, and Theorem 5(a) gives an extraction error that adds to the wallet proof's. Theorem 2 there needs independent oracles, which the two proofs have when their families of $H$ are disjoint. Hashing the message and salt to $M$, which the device does itself, adds one more case of a collision.

Here and for the inline check, the bound is relative to that page's multi-user forgery game, in which the adversary chooses the signer's randomness. Ordinary unforgeability gives security in that game for the signers of its Lemmas 1 and 6, at a factor of the number of keys. For threshold signers the question is open. A constant $\rho_0$ departs from the standard's key generation, and key derivation must hash it. Unforgeability under it is then an assumption of its own. Lemma 7 of that page reduces it to the standard's if $\rho_0$ is uniform and drawn before any key, and otherwise gives evidence with SHAKE as a random oracle.

**Corollary 3 (key privacy).** Fix one $\mathsf{sid}$, and two lists of keys for its parameter set and $\rho_0$. Let $`\eta_{\mu}`$ be the advantage in telling digests $\mu$ under one list from those under the other, for an observer who names, adaptively, a place in the list and a message, and sees $\mu$ under a fresh secret salt. Let the signer sign again until Theorem 6 gives a witness, which does not change $\mu$. In the setting of Theorem 5(b), with at most $N$ attempts at a proof and $Q'$ queries in each world, an observer who also sees the stand-alone proofs has advantage at most $`\eta_{\mu}+2NQ'/2^{256}`$.

*Proof.* By Theorem 5(b), replace the prover by the simulator in each world, at a cost of $NQ'/2^{256}$. The simulator reads only $\mathsf{sid}$ and the digests, and $\mu$ does not depend on $H$. So a distinguisher for the digests can run the simulator, and sample $H$ itself. $\square$

The corollary leaves out the wallet proof, whose witness holds $tr$ and the salt. Let that proof obey Fact 3, with at most $N$ attempts, and let its circuit have the simulation trapdoor. Let the rest of its statement be computed in the same way in both worlds and without the salt, as when both keys are in one policy. Before the steps above, replace it in each world by a proof from the trapdoor. This adds twice the bound of Fact 3, a term that [we compute](../../code/signing/product-lane-signature-proof/privacy.out) to be below $2^{-97.7}$ for $2^{40}$ attempts with $n_s=8$ and $n_0\le 48\cdot 2^{12}$, as in the base proof's main shape. Then $Q'$ also counts these provers' queries, and $`\eta_{\mu}`$ is against observers who hold the trapdoor.

We assume of salted SHAKE256 that $`\eta_{\mu}`$ is small, even for observers who know the candidate public keys. As evidence, treat $\mathsf{S}$ and the hash that gives $M$ as random oracles in that game alone, with 32-byte salts and $Q$ classical queries. The digests are uniform in both worlds until a query holds some $M$ or salt, or two of the $M$ are equal. So $`\eta_{\mu}\le(NQ+N^2)/2^{256}`$, which is about $2^{-88}$ for $N=2^{40}$ and $Q=2^{128}$.

Whoever learns the salt, or the key behind the salt or the prover's randomness, can test a candidate. Everyone sees the parameter set, the shape, the context, and which parts share a $\mu$. So parts that should stay unlinked each need their own salt, signature and proof. Two-key policies are visible too, unless everyone pays for two proofs, with a single signer signing twice under separate salts. The digest form has no delegation by certificate: a certificate is meant to be reused, and its published $\mu$ would link the delegate's spends.

The lane's statistical privacy does not carry over to the stand-alone proof, because witness indistinguishability is vacuous here. Heuristically, any given other key has a 256-bit $M$ for the same 512-bit $\mu$ only with probability $2^{-256}$. One could try adding a simulation trapdoor that frees $\mu$, with coset leaves and true randomness, and then applying Fact 3. The relation would then call the proof's hash, on other tweaks. We leave this open.

## G. Randomness and state

Both privacy proofs let each pad meet only one set of challenges. But wallets get cloned and rolled back, and their random generators can repeat. Suppose that the same pads meet two sets of challenges. Step 1 of Section B sends the coefficients of $R$ plus G-pads, and $R$ depends only on the witness and the point $r$. So an observer with a candidate witness can solve both proofs for the pads, and see whether the answers agree. The remedy is to derive the randomness from everything that the proof depends on, so that a repeat gives the same proof, rather than a second look at the same pads.

**Proposition 2 (seeded randomness).** Let the published proof be a deterministic function of an input $\mathcal{I}$ and of the randomness $\mathrm{PRF}(k;\mathcal{I})$, for a uniform key $k$ that serves nothing else. Let the PRF have output of any length, and make no call to $H$. Then any sequence of runs, by any number of clones, is close to one that has fresh true randomness for each distinct $\mathcal{I}$, and identical output on repeats. The distance is at most the PRF advantage of a program that runs the observer and the provers, and simulates $H$.

*Proof.* Replace the PRF by a random function. $\square$

A game with two worlds and several independent keys pays this term once for each key in each world. So for the lane, let the observer hold no key, and let the pairs $(k,\mathcal{I})$ repeat at the same places in both worlds. Then the bound of Fact 3 holds with these PRF advantages added. This covers a quantum observer too, with the advantages taken against quantum programs that call the PRF classically. Fact 3 holds for every hash, so such a program computes $H$ rather than simulating it.

The difficulty is all in meeting the hypotheses of the proposition, which takes five rules.

- **The input** $\mathcal{I}$ injectively encodes the transcript key, a digest of the circuit and shape, a digest of the prover's build, the statement, all witness bits, the hash of the chain's tip, any fresh randomness, and the attempt number. Where the witness holds the signature, nothing can be committed before signing.
- **The build digest** is fixed at compile time. It covers the order in which nonces are tried, and the layout of the random values. It must be a field of its own. Every compatible prover uses the same $\mathsf{sid}$, so a digest inside $\mathsf{sid}$ could not separate the randomness of two builds.
- **The key** $k$ is derived from the prover's secret seed under a label of its own, and never from the fresh randomness. The derivation is one more use of a PRF, whose advantage adds to the bound. A key shared by all who can prove a part is not enough. If randomness repeats, its other holders can recompute a proof from the signing keys and signing randomness, should they have those, and so name the signer.
- **Pads in $E$** are drawn by rejection. Reducing 64 bits modulo $q$ could add as much as $2^{-36.5}$ to the advantage for each proof.
- **The prover** is deterministic, whatever the schedule of its threads, and suffers no faults. It takes the least nonce. A verifier cannot check that, and any other rule would fingerprint the wallet.

Faults are the known weakness of derived randomness, as [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) show for deterministic lattice signatures, and an attack of that kind applies to the stand-alone proof. With repeated randomness, take one faulty node in an unopened part of the Merkle tree, or another nonce rule under a copied build digest. The second proof can still verify, so the prover publishes it, but it has new challenges on old pads. Now step 4 of Section E sends $\tilde{\tau}+\epsilon_Ep'$, where $\tilde{\tau}$ depends only on the challenges and the public key. So an observer with a candidate key can solve both proofs for $p'$, and see whether the answers agree. [A test](../../code/signing/product-lane-signature-proof/standalone/tests/privacy.rs) names the key in this way, after either kind of fault. Against the lane, the test above needs the whole witness, signature included. Whether a candidate key is enough there is open.

Hashing the tip narrows the window for such a pair of proofs, but does not close it. Proving twice and comparing stops one transient fault, at twice the proving time.

With these rules nothing is stored on the *host*, the computer that drives the signing device and makes the proofs. So a single signer keeps [no memory that matters](../../goals.md#r39), provided that everyone uses one parameter set, shape and number of checks, and that each host either has working randomness or follows the rules. Repeats remain visible, though. Call one run of signing and proving a *finish*. If neither host nor device has fresh randomness, two finishes of one transaction at one tip are equal exactly when their signer and prover are. A simulator that sees only $\mu$ therefore covers only distinct inputs.

### The salt rule

The salt cannot be derived from $\mathcal{I}$, which holds $\mu$ and the signature. Instead we take 32 bytes of

```math
\mathrm{salt}=\mathrm{PRF}(k_s;\mathsf{sid},\text{handle},\text{message},\text{tip hash},\text{fresh bytes}),
```

where $k_s$ is derived, under a label of its own, from a secret shared by all who can prove the part. If every part publishes two digests, the salt's input also says which of them it serves, so that a single signer's two salts differ. Every finish draws new bytes, and hence redoes the wallet proof, the signature and the stand-alone proof. A rebroadcast repeats the old bytes.

**Proposition 3 (salts).** (a) Let the prover follow the five rules. For observers who hold no $k_s$, no $k$ and no secret from which one is derived, Corollary 3 holds for finishes whose salt inputs are distinct in both worlds, after adding for each world the PRF advantages for deriving and for using every such key, $N^2/2^{257}$ and the probability of a collision in the hash that gives $M$. (b) Let the salt be any function of the seed, part, handle, message, tip and the digest's place alone. Then, barring a collision of $\mathsf{S}$, two finishes of one part with equal seed, message and tip show equal $\mu$ in one place if and only if they use the same $tr$ there.

*Proof.* (a) Replace the PRF under $k_s$ by a random function, so that distinct inputs get fresh uniform salts. Two of them are equal with probability at most $N^2/2^{257}$. Otherwise, barring a collision, the $M$ differ. They are witness bits, so the inputs $\mathcal{I}$ differ too, and Proposition 2 gives every attempt fresh true randomness, independent of $H$ and of the salts. (b) Equal $tr$ gives an equal handle, salt, $M$ and $\mu$. Different $tr$ give different inputs to $\mathsf{S}$. $\square$

So fresh randomness in the salt hides a change of signer between two finishes, and so does a new tip. With neither, no rule of the form (b) can hide it, because $\mu$ always hashes the key. The bound on theft is unaffected, since its adversary chooses the salt.

Another arrangement keeps the signer out of the statement. The lane can check the signature in a *separate base proof*, a second proof of the base system that stands beside the wallet proof. The two can then be tied by a hash of the policy rather than of the key, as in the [detached form](hidden-stock-signatures.md), whose salt does not depend on the signer either. So a new signer can reuse the wallet proof. If it does, fresh randomness on either host or device hides the change. With none at all and no new tip, the change still shows, because the same signer and prover would have repeated the second proof byte for byte.

## H. Parameters and measurements

All shapes have round errors of at most $2^{-132}$. Reaching $2^{-256}$, as in [our profile P2](../../conventions.md#security-bounds), would need larger fields in both constructions. Times are for one core with AVX-512, and do not carry over to phones.

### The ring check alone

| Matrix | Product constraints | $e$; $\nu$ | Blocks | Blocks with adders | Lane's hash calls | Lane's bytes | Calls to hash the key |
|---|---|---|---|---|---|---|---|
| Public $A$ | 5,376 / 7,424 | 13; 10 | 84 / 120 | 336 / 479 | 72 | 4,704 | 69 / 92 |
| Hidden $A$ | 11,968 / 17,984 | 14 / 15; 11 | 120 / 178 | 630 / 972 | 76 / 81 | 4,968 / 5,280 | 414 / 736 |

[The blocks](../../code/signing/product-lane-signature-proof/ring.out) include the check's inputs, and [the other columns](../../code/signing/product-lane-signature-proof/parameters.out) are computed. For a public $A$, the adders are fused with the butterflies of the transform. Their count includes the range and hint checks, which take 6 / 8 further blocks beside the lane. The proofs below use narrower fused adders, of 341 / 495 blocks, whose matrices have a quarter fewer entries. The last column is the number of calls that hash the words of the key which the lane's ring check reads. For a hidden $A$ the adders are untuned, and their encoding of the key takes 69 / 92 calls more than that. The whole handle takes two further calls, for the standard's digest of the key and for the scheme's name.

The pads fit throughout. The shapes of our circuits use at most 232 W-pads of the 318 allowed, and have $`t^{*}=59,55,51,47`$ at $\nu=9,\ldots,12$.

### The whole signature check, inline

These wallet proofs, with two inputs and two outputs, verify real signatures. Numbers in parentheses are for adder circuits. [The counts](../../code/shared/signature-rows/sizes.out) are exact. For [the times and sizes](../../code/shared/signature-rows/times.out) we report the median over five runs on a Xeon 8488C, with ten proofs in every run.

| Signature check | Blocks | Prove (ms) | Proof (kB) | Verify (ms) | Verifier's hash calls |
|---|--:|--:|--:|--:|--:|
| None | 503 | 118 | 66.2 | 2.1 | 1,131 |
| 65, shared matrix | 691 (944) | 163 (180) | 76.4 (75.9) | 4.5 (5.3) | 1,294 (1,295) |
| 87, shared matrix | 759 (1,128) | 185 (220) | 76.9 (78.0) | 5.5 (6.3) | 1,301 (1,344) |
| 65, shared, two checks | 884 (1,391) | 201 (251) | 80.8 (81.9) | 6.0 (7.4) | 1,367 (1,399) |
| 87, shared, two checks | 1,020 (1,759) | 256 (279) | 81.6 (87.6) | 7.5 (8.6) | 1,393 (1,501) |
| 65, standard key | 1,072 (1,653) | 227 (229) | 81.8 (86.0) | 4.6 (5.3) | 1,397 (1,474) |
| 87, standard key | 1,461 (2,349) | 284 (345) | 88.5 (89.8) | 5.2 (6.2) | 1,504 (1,552) |
| 87, shared, in a separate base proof | 271 (640) | 109 (145) | 73.0 (73.8) | 4.6 (5.8) | 1,261 (1,300) |

The unsigned proof here checks the path to a leaf of the policy. The separate base proof (Section G) holds no payment, and checks that path itself. The unsigned proof beside it then has 497 blocks and 1,130 calls.

A proof with one check inline has 499 blocks besides the check and the hash of the key. Without the hash of the key, a check takes 121 / 166 blocks with a shared matrix, against 374 / 535 with adders. With a standard key it takes 157 / 224, against 669 / 1,020. The lane's proving time is 0.75 to 0.99 of the adders', where the last is a tie, and its verifying time 0.8 to 0.9.

### Merging

Here is [the cost of merging](../../code/shared/signature-rows/times.out) 128 transactions, in milliseconds of one core for each. Unsigned, it is 92.

| | 65, shared | 87, shared | 65, shared, two checks | 87, shared, two checks | 65, standard | 87, standard |
|---|--:|--:|--:|--:|--:|--:|
| Product lane | 105 | 107 | 112 | 115 | 116 | 119 |
| Adders | 112 | 111 | 116 | 127 | 115 | 119 |

The lane gains up to 9% with a shared matrix, and nothing with standard keys, because it has costs of its own to set against the smaller circuit. At a fixed shape, one check costs the verifier 71 to 81 more hash calls, and [accumulating the deferred claim](../../code/signing/product-lane-signature-proof/ring.out) takes 2.7 to 6.0 ms for each proof. Deciding the accumulated claims takes 17 ms with one signature circuit, 44 ms with four and 59 ms with six. In these six cases the *block proof*, the final merged proof that goes on chain, grows by 288 bytes with the lane, and by 288 to 336 with adders.

With the lane, shapes as fast as those of the table above fit our merge proofs up to 2,048 blocks ($\nu=11$). Two ML-DSA-87 checks with standard keys take 2,424 blocks. Their fast shape (517 ms, 95.8 kB, 1,644 calls) overflows the merge proof. A slower one fits (756 ms, 89.4 kB, 1,537 calls), and merging 16 such proofs takes 126 ms for each.

The [wrapped form](hidden-stock-signatures.md) restores signing and proving in either order: a second proof verifies the first, and checks the signatures. The first proof takes about 115 ms, before signing. With two ML-DSA-87 checks, in a shape common to all transaction sizes, the second takes 416 ms, 89.7 kB and 1,549 calls with a shared matrix. With standard keys it needs a slower shape, and takes 1.2 s, 90.9 kB and 1,519 calls. Both fit the merge proof, at 124 ms each for 128 of the first kind and 128 ms each for 16 of the second. The first kind leaves little room: a node that merges two such proofs makes 3,184 calls, and its [shape](../../code/shared/blake3-proof/stamp/src/lib.rs) holds 3,231.

### Against signatures designed for the proof

| Signature | Blocks added | One check: kB; calls | Two checks: kB; calls |
|---|--:|--:|--:|
| [Line signatures](aes-line-signatures.md), 128-bit key | 174 | 71; 1,211 | 75; 1,276 |
| [Preimage-proof signature](one-call-device-signatures.md) | 258 | 74; 1,252 | 76; 1,306 |
| ML-DSA-87 on the lane, shared matrix | 256 | 77; 1,301 | 82; 1,393 |
| [Ladder hypertree](ladder-hypertree-signatures.md), shared roots | 630 | 79; 1,348 | 87; 1,490 |

The blocks are those that one check adds to the unsigned proof, including the hash of the key. The ladder's figures are from Section I of [the page on the preimage-proof signature](one-call-device-signatures.md). Two ladder checks cost about as much as one ML-DSA-87 check with a standard key. What ML-DSA offers is a standard signer, and a device that sends less: 7.2 kB for an ML-DSA-87 key and signature, against 11 to 38 kB for the other three. Section G of [the page on hidden standard signatures](hidden-stock-signatures.md) compares the work on the device.

### The stand-alone proof

The witness has $n_w=5{,}636$ / 7,291 words, of which $n_l=1{,}297$ / 1,737 are linear. With 252 / 261 masks, they fill $R=46$ / 59 rows. There are 144 / 186 segments, and 20,202 / 24,624 sampler constraints. [We compute](../../code/signing/product-lane-signature-proof/parameters.py) three shapes for each set, which trade proving time for bytes. [The prover's](../../code/signing/product-lane-signature-proof/standalone) mean sizes, over [100 proofs](../../code/signing/product-lane-signature-proof/standalone/sizes.out), equal the computed ones. [Its times](../../code/signing/product-lane-signature-proof/standalone/times.out) are medians on the same processor as above.

| Set | $t,d$ | $`\kappa,\rho,A^{*}`$ | $`\mathsf{g}_q`$ | Bits: seed; step 9 | Bytes | Prove (ms) | Verifier's hash calls |
|---|---|---|--:|---|--:|--:|--:|
| 65 | 14, 13 | 183, 48, 324 | 14 | 168.8; 132.6 | 27,852 | 35 | 712 |
| 87 | 14, 13 | 177, 47, 315 | 13 | 159.3; 132.2 | 29,156 | 43 | 738 |
| 65 | 16, 12 | 185, 43, 311 | 9 | 150.8; 132.6 | 28,964 | 27 | 734 |
| 87 | 16, 12 | 179, 42, 302 | 8 | 136.9; 132.3 | 30,476 | 35 | 762 |
| 65 | 12, 15 | 181, 59, 355 | 11 | 138.3; 132.4 | 27,044 | 69 | 704 |
| 87 | 12, 15 | 175, 58, 346 | 11 | 138.3; 132.9 | 28,140 | 88 | 724 |

In bytes, a proof takes

```math
96+8(\kappa+\rho-1)+16(688+\kappa)+376+t(8(R+3)+32d),
```

plus 292 on average for 273 nonces. In the first row, the 688 messages in $F$ and the $t$ openings take about 11 kB each. The 96 bytes are the root and the statement $\mu$, which we count because it is published with the proof. At $(t,d)=(14,13)$ a prover makes about a million hash calls, so Theorem 5(b) gives an advantage of $2^{-88}$ for $2^{40}$ proofs and $2^{128}$ queries.

Verifying takes 4 to 5.5 ms, and the prover's check of its own proof adds as much to the times above. Besides hashing, the verifier must compute the tables that depend on challenges. Each of the 83,000 / 111,000 bits of the linear words has a coefficient in $E$ in step 4, and two powers of $g$ in step 5. This is why the proof is checked only outside a circuit. A proof of the signature that can be merged is the separate base proof, which in a slower shape than the inline table's takes 64 / 66 kB and 1,088 / 1,125 calls.

The stand-alone proof is best suited to [a short wallet proof](../short-proofs/standalone-leaf-proof.md) of 15.3 kB, for a total of 43 / 44 kB with the first two shapes. Even there it has strong competition. For four actions (two spends and two outputs), lattice signatures under rerandomized keys take 11.5 kB [with a new verifier](../keys/list-rejection-signature.md) or 29 kB [with the standard's](../keys/stock-verifier-key-shift.md), plus a circuit, and [a device's proof under a hidden AES key](hidden-key-authorization.md) takes 12 kB.

## I. Lean and code

The theorems here are proved on paper. Lean checks the cores of several ingredients, within the scope that their own pages describe.

| Ingredient | In Lean |
|---|---|
| Lemma 1 at degree 2 in characteristic 2, the algebra of Lemma 3, and Lemma 6 | `eq_round_sound`, `plain_round_sound`, `ring_switch`, `moore_inj` and `lam_inner`, in [the model of the base proof](../../lean/short-proofs/johnson-correlated-agreement) |
| The opening of Fact 2 | A part of `mca_soundness_zk` there, without the extractor. It assumes mutual correlated agreement, which `mca_soundness_zk_cert` replaces by a certificate |
| The classical half of Lemma 7, when each family feeds one parent slot | `compile_bound_classical`, in [the base proof's folder](../../lean/short-proofs/blake3-leaf-proof) |
| Fact 3 | `compilation_adaptive`, in [the folder on coset leaves](../../lean/zero-knowledge/statistical-unlinkability) |
| Fact 4 | `pin_sharp` and `pin_unique`, in [the pin's folder](../../lean/short-proofs/seeded-polynomial-pin) |
| Lemma 11, and the encoding step of Theorem 6 | `two_flags` and `sub_complete`, in [the folder on hidden signatures](../../lean/signing/hidden-stock-signatures), and `sigDecode_sigEncode`, in [note 000014](../../../000014-standards/lean/Standards/Fips204/Lemmas/Encoding.lean) |

[Our script](../../code/signing/product-lane-signature-proof) also tests Lemma 11 on all pairs.

[The shared prover](../../code/shared/blake3-proof) implements Section B, including the accumulation of deferred claims. The circuits for the whole ML-DSA verifier are in [a second folder](../../code/shared/signature-rows), with the tests and benchmarks. One of the tests follows the proof of Theorem 2, and constructs the random values under which a second witness gives the same view. The code needs AVX-512. Anyone who adapts it should know five things.

- It is not constant-time. Its table lookups depend on secret digits, and can expose the key's identity; [Mukherjee, Rechberger and Schofnegger](https://eprint.iacr.org/2024/1390) study such leakage.
- It relies on fresh randomness from the system, rather than on the rules of Section G. Its callers pass constants for the prover's secret, and its build digest is taken at run time, from the executable. Its merge provers use a constant seed, which is safe only where they hide nothing.
- Only the prover asserts that the G-pads of steps 6 and 8 lie outside $I_w$.
- The shape field of its tweaks has 8 bits, a number that the caller picks or else a hash of the shape. The hash reads neither the lane nor $e$, and can collide. So the code meets Corollary 1 only if the caller numbers each combination itself.
- The name of the key's layout, in the handle, has only 40 bits.

[The stand-alone prover](../../code/signing/product-lane-signature-proof/standalone) implements Section E and the relation of Section F, with the five rules and the salt rule of Section G. It makes and checks the proof for $\mu$, apart from any wallet proof. Its tests compare the relation with an independent implementation of FIPS 204, refuse invalid witnesses and false messages, run the simulator of Theorem 5(b), and follow the proof of Theorem 4 to explain a view by another witness. It is not constant-time either, and it proves once, so it has no guard against faults.

## J. Related work

**Integers in the exponent.** Binius64 checks integer multiplication in the exponent of a binary field, with a fixed generator, a committed base, and leaves that use the linearity of squaring. Our bases and power leaves, in Corollary 2(b) and (c), have the same structure. In BitZ, [Bloemen et al.](https://eprint.iacr.org/2026/2141) prove linear equations in committed bits with the leaves $1+(g^a+1)b$ over $\mathrm{GF}(2^{128})$, which are also the factors of step 5 in Section E, and they keep the tables small. [Note 000001](../../../000001-threshold-ml-dsa/ideas/aggregate/proving-mldsa.md#linking-bits-to-integers-in-the-exponent) uses these leaves with a random base, to link the bits of a batch of ML-DSA signatures to ring equations that it checks modulo $q$, and [Baum and Beckmann](https://eprint.iacr.org/2026/2473) join binary and prime-field commitments in the exponent in edaBitE. [Zhang and Zhang](https://eprint.iacr.org/2026/2936) join them by parity checks. Other routes to arithmetic in a foreign ring are Zinc, by [Garreta, Waldner, Hristova and Dall'Ava](https://eprint.iacr.org/2025/316), Zinc+, by [Abdugafarov et al.](https://eprint.iacr.org/2026/855), and GlueLUT, by [Wei et al.](https://eprint.iacr.org/2026/494)

**Sumcheck and masking.** [Chen, Bünz, Boneh and Zhang](https://eprint.iacr.org/2022/1355) run sumcheck on custom gates of high degree, and [Setty, Thaler and Zhu](https://eprint.iacr.org/2025/105) check memory with one-hot addresses, as our sampler does. Ways to mask a sumcheck are given by [Xie et al.](https://eprint.iacr.org/2019/317), by [Frigo and shelat](https://eprint.iacr.org/2024/2010), and by [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683). [Yang, Sarkar, Weng and Wang](https://eprint.iacr.org/2021/076) check masked products in QuickSilver. Scaling an unverified triple by a challenge is the *sacrificing* used by Baum and Nof, and refined by [Kales and Zaverucha](https://eprint.iacr.org/2022/588).

**Short proofs of lattice statements.** Feneuil and Rivain build hash-based commitments for small witnesses, in [Threshold Computation in the Head](https://eprint.iacr.org/2023/1573) and in [SmallWood](https://eprint.iacr.org/2025/1085), which proves purely algebraic lattice relations in under 25 kB. [Policharla, Westerbaan, Faz-Hernández and Wood](https://eprint.iacr.org/2023/414) prove knowledge of a signature in a modified Dilithium, in 85 to 175 kB and 0.3 to 5 s. Lattice-based proofs of a signature are short when the key is public and the relation holds no hash. [Beullens, Lyubashevsky, Nguyen and Seiler](https://eprint.iacr.org/2023/077) reach 22 kB for blind signatures. [Bootle, Lyubashevsky, Nguyen and Sorniotti](https://eprint.iacr.org/2023/560) reach 26 to 29 kB for anonymous credentials, under an interactive assumption, and [Lyubashevsky, Seiler and Steuer](https://eprint.iacr.org/2024/1846) show such a credential in 29 kB and 0.2 s.
