# Lemmas on sampling, folding, dithering and randomized encodings

This page proves lemmas that are used elsewhere in these notes, which explore what hashes and lattices can do for [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol. Its four parts can be read separately.

**Part A puts ML-DSA's range tests and sampler into a circuit.** The standard describes them with branches and a loop of unknown length. We give a fixed list of constraints on bits that decides the tests exactly, and that computes the sampler exactly whenever it stops within one block of SHAKE256 output. [Note 000001](../../../000001-threshold-ml-dsa/ideas/aggregate/proving-mldsa.md#ranges-from-bit-weights) gets the range of $z$ from weighted bits, with no comparison.

**Part B follows a false claim through a hash-based proof.** The proof works over a binary field and shows that many other proofs verify. For each of its rounds, we bound the fraction of the verifier's challenges that could rescue a cheating prover.

**Part C shows when a linear digest hides its input.** The digest takes a random blinder as an extra input, and random noise, a *dither*, is added to some of its outputs. If the two have enough entropy between them, the result is close to uniform for most keys of a suitable family. Under three hypotheses, a digest and its proof together have nearly the same distribution for all private inputs that fit the same public data.

**Part D builds randomized encodings of degree 2.** A randomized encoding of $f$ is a function of $x$ and some random bits that reveals $f(x)$ and hides everything else about $x$, up to a statistical distance $\varepsilon$ called the *privacy error*. We show that every function on bit strings of fixed length has an encoding of degree 2 over $`\mathbb{F}_2`$ that always decodes correctly, for any $\varepsilon>0$. For a branching program, its size is polynomial in the number of nodes and in $\log_2(1/\varepsilon)$. This answers Question 5.5 of [Applebaum et al.](https://eprint.iacr.org/2017/036), which goes back to Ishai and Kushilevitz (2000), and the answer is proved in Lean.

The numbered results are exact or statistical, so they need no hardness assumption and allow an attacker unlimited computation. [Scripts](../../code/recursion/sampling-folding-encoding-lemmas) compute the numbers on this page and run the constructions on small cases. Letters are local to each part.

## A. The range tests and the sampler of ML-DSA, as constraints on bits

A wallet can hide an ML-DSA signature by proving that it verifies, and for that it needs the verifier as a circuit. Our circuits work on bits, where XOR is linear and each AND takes one product constraint. This part treats the verifier's comparisons and its sampler. The hints, the signature's encoding and the whole relation are Lemmas 3 to 5 of [hiding standard signatures](../signing/hidden-stock-signatures.md), and the ring equation is Lemma 9 of [checking a hidden signature in a binary field](../signing/product-lane-signature-proof.md).

Lemmas Z, H and B of [the ML-DSA-87 circuit](../signing/stock-signer-row-lemmas.md) apply Lemmas A1(c), A1(d) and A2 at that set's sizes, and Appendix E.4 of [the standard-parts design](../systems/standard-parts-design.md) assembles the whole verifier. [Our signature circuit](../../code/shared/signature-rows) follows the same plan in `z_in`, `v_in` and `ball_in`, and [its tests](../../code/shared/signature-rows/mldsa/tests/adder.rs) run the first two on all their inputs and the third on sample streams. The lemmas are about the constraints as written here, and no proof covers that code.

Names are those of FIPS 204. The modulus is $q=8380417=2^{23}-2^{13}+1$. We treat ML-DSA-65 and ML-DSA-87, which both have $\gamma_1=2^{19}$, and whose challenge polynomials have $\tau=49$ and $\tau=60$ nonzero coefficients. All variables in the constraints are bits. We write $\oplus$ for XOR, $\wedge$ for the entrywise product and $\neg x$ for $x\oplus 1$. A *plane* holds one bit position of a list of integers.

### Range tests

To compare a number with a constant, add the constant's complement and see whether the sum overflows. Only the carries matter, and each is one product. An absolute value costs nothing more: negating a number means flipping its bits and adding 1, and that 1 can enter as the first carry.

For example, to test $|x|\le 5$ on three bits we add $7-5=2$. For $x=-5$ the flipped bits read 4, and $4+2+1=7$ fits. For $x=-6$ they read 5, and $5+2+1=8$ overflows.

**Lemma A1 (ranges and hint flag).** Let $x\in[-2^n,2^n)$ be an integer, given by the $n+1$ bits $x_0,\ldots,x_n$ of $x+2^n$. Put $s=\neg x_n$, $m_k=x_k\oplus s$ for $`k<n`$, and $`m=\sum_{k<n}2^km_k`$.

- (a) We have $s=1$ iff $`x<0`$. If $x\ge 0$ then $m=x$, and if $`x<0`$ then $m=-x-1$. So $|x|=m+s$.
- (b) Let $`0\le B<2^n`$, and let $\kappa_k$ be bit $k$ of the constant $\kappa=2^n-1-B$. Put $c_0=s$. For each $`k<n`$, one product constraint defines $`c_{k+1}=m_k\wedge c_k`$ if $\kappa_k=0$, and $`c_{k+1}=\neg(\neg m_k\wedge\neg c_k)`$ if $\kappa_k=1$. Then $|x|\le B$ iff $c_n=0$. With $c_0=0$ instead, $m\le B$ iff $c_n=0$.
- (c) For a coefficient $z$, take $n=19$ and $B=2^{19}-\beta-1$. The 19 constraints of (b) hold with $`c_{19}=0`$ iff $`|z|<\gamma_1-\beta`$.
- (d) For a coefficient $v$, take $n=23$. Then $`-q\le v<q`$ iff $m\le 2^{23}-2^{13}$, and $|v|>(q-1)/2$ iff $m+s>2^{22}-2^{12}$. The bits $x_0,\ldots,x_3$ are those of $v\bmod 16$.

*Proof.* (a) The top bit of $x+2^n$ is 1 iff $x\ge 0$, and then the low $n$ bits are those of $x$. Otherwise they are those of $x+2^n$, and flipping them gives $2^n-1-(x+2^n)=-x-1$.

(b) In both cases $`c_{k+1}`$ is the majority of $m_k$, $\kappa_k$ and $c_k$, so the $c_k$ are the carries of the addition $m+\kappa+c_0$. Thus $c_n=0$ iff this sum is at most $2^n-1$, that is, iff $m+c_0\le B$. Now use (a). Statement (c) is a special case.

(d) For either sign of $v$, the range reads $m\le q-1=2^{23}-2^{13}$. The second claim is (a) with $(q-1)/2=2^{22}-2^{12}$, and the third holds because 16 divides $2^{23}$. ∎

Statement (c) is the standard's test on the response $z$. The standard's encoding carries $z\in(-2^{19},2^{19}]$, and the one value that has no bits here, $z=2^{19}$, fails that test. Statement (d) serves the hints. Our circuits pack a coefficient and its hint bit into one integer $v\in[-q,q)$, so that the hint bit $h$ is 1 iff $|v|>(q-1)/2$ and the output of UseHint is $v\bmod 16$. Both tests in (d) are comparisons of the form (b). So the circuit computes each $h$ exactly, and counting them tests the weight of the hint.

For ML-DSA-44, the test on $z$ is (b) with $n=17$ and $B=2^{17}-\beta-1$, and Lemma A2 below holds unchanged at $\tau=39$. But there UseHint has 44 values rather than 16, so it cannot be read off four bits. Section S6 of [the supplement on the flat ledger](../systems/flat-ledger-theorems-details.md) has further constraints that reduce modulo 44.

[A script](../../code/recursion/sampling-folding-encoding-lemmas/ranges.py) tests (a) and (b) for $n\le 8$, and (c) and (d) on every value of $z$ and $v$, the latter against the standard's UseHint.

### The sampler

SampleInBall turns a SHAKE256 stream into the challenge polynomial $c$. The stream's first block has 136 bytes: eight bytes of sign bits $s_0,s_1,\ldots$, and then bytes $`b_0,\ldots,b_{127}`$. The algorithm starts from $c=0\in\mathbb{Z}^{256}$. In step $`t<\tau`$, with $i=256-\tau+t$, it skips bytes above $i$ and takes the next byte $j_t\le i$. It sets $`c_i:=c_{j_t}`$, and then $`c_{j_t}:=(-1)^{s_t}`$.

A circuit can neither skip a byte nor write to a secret address. So we have the prover *mark* the bytes that are skipped, and we check the marks, squeeze the marked bytes out, and write through indicator vectors.

To close the gaps, each unmarked byte must move down by the number of marks below it. We move it one binary digit at a time: by 1, by 2, by 4 and so on. Suppose that $b_1$, $b_3$ and $b_4$ are marked, so that $b_2$ must move by 1 and $b_5$ by 3.

| Index | 0 | 1 | 2 | 3 | 4 | 5 |
|-|-|-|-|-|-|-|
| Marks below this index | 0 | 0 | 1 | 1 | 2 | 3 |
| At the start | $b_0$ | | $b_2$ | | | $b_5$ |
| After the moves by 1 | $b_0$ | $b_2$ | | | $b_5$ | |
| After the moves by 2 | $b_0$ | $b_2$ | $b_5$ | | | |

The counts need not travel with the bytes. When $b_5$ arrives at index 4, it finds the count 2, which agrees with its own count 3 in the digits that it has yet to use. The proof shows that this always happens.

Here are the constraints. Given the stream, the only free input is the vector of marks, $`\mathrm{rej}\in\{0,1\}^{128}`$.

1. *Counts.* Put $M_0=\mathrm{rej}$. For $`k<7`$, put $`\pi_k[p]=\bigoplus_{p'<p}M_k[p']`$ and $`M_{k+1}=M_k\wedge\pi_k`$, which keeps every second mark. Put $`\delta_p=\sum_{k<7}2^k\pi_k[p]`$.
2. *Test.* For all $`p<128`$, $\mathrm{rej}[p]=1$ iff $b_p+\delta_p>256-\tau+p$. At least $\tau$ positions are unmarked.
3. *Compaction.* For each of the eight planes $y$ of the bytes $b_p$, put $y_0=y\wedge\neg\mathrm{rej}$. For $`k<7`$, let $u=y_k\wedge\pi_k$, read as zero from index 128 on, and put $`y_{k+1}[p]=y_k[p]\oplus u[p]\oplus u[p+2^k]`$. Let $J_t$ be the byte at index $t$ of the planes $y_7$.
4. *Shuffle.* Vectors $`N,S\in\{0,1\}^{256}`$ start at zero. In step $`t<\tau`$, with $i=256-\tau+t$, let $O$ be the indicator vector of $J_t$: its entry $16a+a'$ is the product of the indicators that the high half of $J_t$ is $a$ and that the low half is $a'$. Put $P=O\wedge\neg N$ and $R=O\wedge(S\oplus s_t\mathbf{1})$. With $\operatorname{par}$ the parity of a vector and $e_i$ the $i$-th unit vector, set $N:=N\oplus P\oplus(1\oplus\operatorname{par}P)e_i$ and $S:=S\oplus R\oplus(s_t\oplus\operatorname{par}R)e_i$.

**Lemma A2 (SampleInBall).** The constraints have a solution iff SampleInBall stops within the first 136 bytes of its stream. The solution is then unique. The final vectors satisfy $c=N-2S$ for the output $c$ of SampleInBall, and $`(\neg N,\;N\oplus S)`$ are the low and high planes of $c+1$.

*Proof.* Let $\mathrm{rej}$ be arbitrary, and let $d_p\le 127$ be the number of marks below $p$.

*The counts are right: $\delta_p=d_p$.* Number the marks $1,2,\ldots$ from the lowest position. By induction, $M_k$ keeps exactly the marks whose number is divisible by $2^k$: the mark numbered $a2^k$ has $a-1$ kept marks below it, so it survives in $`M_{k+1}`$ iff $a$ is even. Hence $M_k$ has $\lfloor d_p/2^k\rfloor$ marks below $p$, and $\pi_k[p]$ is bit $k$ of $d_p$.

*The marks are the skipped bytes.* Since $d_p$ depends only on marks below $p$, the tests fix $\mathrm{rej}$ by induction on $p$. Suppose that the marks below $p$ are the skipped bytes, and that $`t=p-d_p<\tau`$ bytes were taken. Then the algorithm is in step $t$, with $i=256-\tau+p-d_p$, and our test reads $b_p>i$, as the algorithm's does. Once $p-d_p\ge\tau$, a mark would need $b_p>256$, so later bytes stay unmarked. Thus at least $\tau$ positions are unmarked iff the algorithm finds its $\tau$ bytes among $`b_0,\ldots,b_{127}`$, and then the first $\tau$ unmarked bytes are $`j_0,\ldots,j_{\tau-1}`$.

*Compaction gives $J_t=j_t$.* We show by induction on $k$ that the planes $y_k$ hold each unmarked byte $b_p$ at index $p^{(k)}=p-(d_p\bmod 2^k)\ge 0$, and zero elsewhere. These indices are distinct, since for unmarked $`p<p_1`$,

```math
p_1-p>d_{p_1}-d_p\ge(d_{p_1}\bmod 2^k)-(d_p\bmod 2^k).
```

The first inequality holds because $p$ itself is unmarked, and the second because $\lfloor\cdot/2^k\rfloor$ is monotone. Stage $k$ moves the content of index $p'$ down by $2^k$ iff bit $k$ of $`d_{p'}`$ is set. For $p'=p^{(k)}$ we have $`d_p-(d_p\bmod 2^k)=d_p-(p-p')\le d_{p'}\le d_p`$. So $`d_{p'}`$ and $d_p$ agree from bit $k$ up, and the byte lands at $p^{(k+1)}$. The targets are distinct, so the XOR never adds two bytes. Finally, $p^{(7)}=p-d_p$ is the number of unmarked positions below $p$.

*The shuffle is the algorithm's.* The invariant is that $N$ is the support of the current $c$, and $S$ the set of its entries $-1$. Let $j=j_t\le i$. Earlier steps wrote only below $i$, so $N[i]=S[i]=0$. The update adds $(1\oplus N[j])e_j\oplus N[j]e_i$ to $N$, and $(S[j]\oplus s_t)e_j\oplus S[j]e_i$ to $S$. For $`j<i`$ this copies entry $j$ to entry $i$ and sets entry $j$ to $(1,s_t)$. For $j=i$ it sets entry $i$ to $(1,s_t)$. At the end, $(N,S)=(0,0),(1,0),(1,1)$ give $c+1=1,2,0$, whose low bit is $\neg N$ and whose high bit is $N\oplus S$.

All values but $\mathrm{rej}$ are defined by their constraints. So a solution exists iff item 2 can be met, and it is unique. ∎

A valid signature whose sampler reads past the first block therefore has no witness. For a uniform stream, step $t$ takes each byte that it reads with probability $(257-\tau+t)/256$. Following the number of bytes taken through 128 reads, [we compute](../../code/recursion/sampling-folding-encoding-lemmas/sampler.py) that the stream runs out with probability $2^{-87.7}$ at $\tau=60$, $2^{-140.3}$ at $\tau=49$ and $2^{-202.9}$ at $\tau=39$. Software can read on at no cost, and the code of [note 000003](../../../000003-fast-mlkem-mldsa/SOUNDNESS.md) allows the sampler two blocks. The same script compares the constraints with the algorithm, at full size and, for small versions, on every stream and every vector of marks.

## B. The rounds of a block proof over a binary field

[The standard-parts design](../systems/standard-parts-design.md) is an experimental ledger on ML-DSA-87 and ML-KEM-1024. Wallets prove their own payments, and the design's Appendix F covers a block of these *wallet proofs* with one non-recursive *block proof*, called a seal there, which shows that they all verify. Each wallet proof gets a *slot*. The prover runs the verifier in every slot, commits to all the runs as one table of bits $W$, and argues that they are correct.

The argument reduces every constraint to linear claims on $W$. These are set aside as *pending claims*, and are proved together at the end. After the commitment, the stages run in this order.

| Stage | What it does | Result |
|-|-|-|
| Layers | Checks the verifiers' calls of BLAKE3 | Theorem B8 |
| Accumulation | Checks the evaluations of a large public matrix, which the slots' verifiers take on trust, as hints | Theorem B9 |
| Glue | Checks all other constraints | Theorem B10 |
| Batching | Combines the pending claims into one | Lemma B11 |
| Switch | Turns that claim on bits into a claim on field elements | Lemma B1 |
| Opening | Proves the claim against the commitment | Lemmas B2 to B4 |

We begin with the last two stages, which apply to any table of bits. The results concern the interactive protocol as written here. No proof covers [our prototype](../../code/shared/sealed-cells/seal), whose [tests](../../code/shared/sealed-cells/seal/tests/attacks.rs) run attacks on the checker's checks. Appendix F assumes that the constraints express the wallet proofs' verifier and that the glue stage is as written (Assumption H2). It also treats the Fiat–Shamir transform.

### Notation and rounds

We work in $K=\mathrm{GF}(2^{128})$, of size $q$. The characteristic is 2, so there are no minus signs, and the Frobenius map $\mathrm{Fr}(y)=y^2$ is additive. The subfield $B=\mathrm{GF}(2^{32})$ has the $`\mathbb{F}_2`$-basis $`e_0,\ldots,e_{31}`$.

Tables are indexed by a *cube* $`\{0,1\}^n`$, and an integer stands for its binary digits. Their inner product is $\langle\cdot,\cdot\rangle$. The multilinear extension of a table $f$ is

```math
\tilde{f}(r)=\sum_b\mathrm{eq}(r,b)f(b),\qquad\text{where}\quad\mathrm{eq}(r,b)=\prod_i(1+r_i+b_i).
```

We have $\sum_b\mathrm{eq}(r,b)=1$ and $`\sum_b\mathrm{eq}(r,b)\,\mathrm{eq}(r',b)=\mathrm{eq}(r,r')`$. Most bounds come from the Schwartz–Zippel lemma: a nonzero polynomial of total degree $\delta$ vanishes at a uniform point with probability at most $\delta$ over the size of the field. The verifier's random messages, its *challenges*, are uniform and independent unless we say otherwise.

A *claim* is a value that the prover asserts for some expression in a table. A star marks the *true* value of a claim or message, computed from the table under discussion. A value $v$ is *false* if its *error* $`v+v^{*}`$ is nonzero. Each round replaces one claim with another, and we show that few challenges turn a false claim into a true one.

Formally, a protocol has *round errors* $\varepsilon_i$ if each partial transcript that ends with the prover's $i$-th message defines a *bad set*, holding at most a fraction $\varepsilon_i$ of the values of the next challenge, such that the stated conclusion holds on every accepted transcript that avoids all bad sets. Further checks by the verifier, and proof-of-work nonces that the prover skips, only remove accepted transcripts. This is a form of the round-by-round soundness of [Canetti et al.](https://eprint.iacr.org/2018/1004), with bad sets in place of their doomed states. As there, these need not be efficiently recognizable.

The errors below are per try and before grinding. A round whose bad challenges are the zeros in $K$ of a polynomial of degree $a$ has error $a/q\ge 2^{-128}$, up to $254/q\approx 2^{-120}$ in the layers. So [profile P1](../../conventions.md#profiles-p1-and-p2) already needs grinding, which Appendix F of the design supplies, and P2 would need 128 bits of it or more, or a larger field.

The basic round is that of the sumcheck protocol, and it has two versions. In both, the true message is a polynomial $`h^{*}(Z)=\sum_ih_i^{*}Z^i`$ of degree at most $a$, and the prover leaves out the one coefficient that the claim implies.

- A *sum round* of degree $a$ starts from a claim $v$ for $`h^{*}(0)+h^{*}(1)`$. The prover sends all coefficients of a polynomial $h$ but that of $Z$, which is set so that $h(0)+h(1)=v$.
- An *eq round* starts from a claim $v$ for $`(1+r)h^{*}(0)+rh^{*}(1)=h_0^{*}+r\sum_{i\ge 1}h_i^{*}`$, with $r$ public. The prover sends $h_1,\ldots,h_a$, and $h_0$ is set to $`v+r\sum_{i\ge 1}h_i`$. This serves sums that are weighted by $\mathrm{eq}$, which [Thaler](https://eprint.iacr.org/2013/351) and [Gruen](https://eprint.iacr.org/2024/108) study, and keeps that factor out of the polynomial.

The verifier then draws $z$, and $v:=h(z)$ becomes the claim for $`h^{*}(z)`$. A false $v$ forces $`h\ne h^{*}`$, so the claim stays false except for at most $a$ challenges. A round is *quadratic* if $a=2$ and *cubic* if $a=3$.

### B.1 The switch from bits to symbols

The constraints speak of bits $W(y,c)$, with $`c<32`$, but the commitment packs them 32 at a time into *symbols* $m(y)=\sum_ce_cW(y,c)\in B$. We need to turn a linear claim on the bits into one on the symbols. The incoming claim $v_0$ is for

```math
\sum_c\lambda_cs_c^{*},\qquad\text{where}\quad s_c^{*}=\sum_yw(y)W(y,c),
```

with any public weights $\lambda_c\in K$ and $w(y)\in K$.

The prover can send the 32 sums $s_c$, and the true ones satisfy $\sum_ce_cs_c=\langle w,m\rangle$, which is a claim on symbols. But one equation cannot fix 32 elements of $K$: a cheat could add $e_1$ to $s_0$ and $e_0$ to $s_1$. Squaring supplies more equations. It is additive and leaves bits alone, so the true sums also satisfy $\sum_ce_cs_c^2=\langle w^2,m\rangle$, and likewise for every power $2^j$. The equations for $j=0,\ldots,31$ fix the $s_c$, and the verifier tests a random combination of them. This is a relative of the ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504), who also describe the use of Frobenius powers in Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster).

**The switch.** The prover sends $`s_0,\ldots,s_{31}\in K`$. The verifier checks that $v_0=\sum_c\lambda_cs_c$ and draws $\sigma\in K^{32}$. Put $`\Phi=\sum_{j<32}\sigma_j\mathrm{Fr}^j`$, $A(y)=\Phi(w(y))$ and $v=\sum_ce_c\Phi(s_c)$. The outgoing claim is $\langle A,m\rangle=v$.

**Lemma B1 (switch).**

- (a) If $`s=s^{*}`$, then $\langle A,m\rangle=v$ for every $\sigma$.
- (b) If $`s\ne s^{*}`$, as it must be if $v_0$ is false and the check passes, then $\langle A,m\rangle\ne v$ except for a fraction $1/q$ of the $\sigma$.
- (c) If $`w(I,g)=w'(I)\,\mathrm{eq}(\xi,g)`$, then $`\sum_g\mathrm{eq}(z,g)A(I,g)=\sum_j\sigma_j\,\mathrm{eq}(\xi^{2^j},z)\,w'(I)^{2^j}`$, with powers of $\xi$ taken by coordinate. More generally, if $w$ is a product of tables on disjoint index bits, then $\mathrm{Fr}^jw$ is the product of their $2^j$-th powers.

For weights that factor in this way, (c) lets the verifier evaluate the extension of $A$ without writing $A$ out.

*Proof.* (a) Since $\Phi$ is additive and the $W(y,c)$ are bits, $`\Phi(s_c^{*})=\sum_y\Phi(w(y))W(y,c)`$. So $`\langle A,m\rangle=\sum_ce_c\Phi(s_c^{*})`$.

(b) With $`\delta_c=s_c+s_c^{*}`$, the error of $v$ is $\sum_j\sigma_jD_j$, where $D_j=\sum_ce_c\delta_c^{2^j}$. It is enough to show that some $D_j$ is nonzero. The automorphism $\mathrm{Fr}^{-j}$ of $K$ acts on $B$ as $\mathrm{Fr}^i$ with $i=-j\bmod 32$, so $\mathrm{Fr}^{-j}(D_j)=\sum_ce_c^{2^i}\delta_c$. These values cannot all vanish, because the matrix $`(e_c^{2^i})_{i,c<32}`$ is invertible over $K$. Indeed, if $\sum_ia_ie_c^{2^i}=0$ for all $c$, then the additive polynomial $\sum_ia_iZ^{2^i}$, of degree at most $2^{31}$, vanishes on all $2^{32}$ elements of $B$, and so is zero.

(c) $\mathrm{Fr}^j$ is a ring map that fixes 0 and 1, so $\mathrm{eq}(\xi,g)^{2^j}=\mathrm{eq}(\xi^{2^j},g)$. Sum over $g$. ∎

### B.2 Pinned levels

The prover commits to a vector by cutting it into rows and encoding each row with a Reed–Solomon code. The verifier reads only a few columns, so the most it can learn is that they come from something close to a codeword. The less agreement it settles for, the fewer columns it needs. But beyond the radius of [unique decoding](../../06-short-proofs.md), a whole list of codewords may qualify, and a prover that could choose among them late would get several chances in each round before its choice.

A *pin* takes that choice away. Straight after the commitment, the verifier asks for the value of the vector's extension at a random point, and the answer is unlikely to fit two members of the list. This is the out-of-domain sample of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336).

To prove a linear claim, the prover *folds* the rows: it combines the two halves with a random coefficient $z$, and repeats until one row is left. It then commits to that row afresh, as in the STIR of [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390) and the Ligerito of [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). One such pass is a *level*.

The folding coefficients are the challenges of a sumcheck on the claim, an idea from the BaseFold of [Zeilberger, Chen and Fisch](https://eprint.iacr.org/2023/1705), which [WHIR](https://eprint.iacr.org/2024/1586), by the authors of STIR, joins to out-of-domain samples. Closest to our pins is the DeepFold of [Guo et al.](https://eprint.iacr.org/2024/1595), whose prover carries such samples through the folds as affine functions of each folding challenge. It draws a new sample at every fold, where we draw a level's pins once.

The proof of soundness must undo each fold, and the pins do this job too. Before $z$ is drawn, the prover states the pins' values after the fold, as affine functions of $z$. Now picture, over all $z$, the codewords that are close to the fold at $z$ and have the stated values. As far as the pins can see, they lie on a line. Random pins seldom mistake a triangle for a line, so with enough pins they really do lie on one, except at a few $z$. And a line of codewords is just the fold of one codeword with twice as many rows.

Lemmas B2 and B3 make this exact. They are variants of Lemmas 4 and 5 of [the flat proof over many blocks](flat-block-seal.md).

**Pinned openings.** An *oracle* is a partial function on positions. An absent position agrees with nothing, and the verifier rejects if it reads one. A *pinned opening* for $K^N$ has two phases. The transcript of the *commit phase* defines one vector $`f^{*}\in K^N`$. The *open phase* takes a claim $(A,v)\in K^N\times K$, which may depend on everything before it. The bad sets depend only on the opening's own messages and challenges and on the claim. The conclusion is that $`\langle A,f^{*}\rangle=v`$ and that an efficient extractor outputs $`f^{*}`$. An honest vector with a true claim is accepted.

**Arrays.** Fix $k\le 2^{n'}$, distinct points $\xi_1,\ldots,\xi_n\in K$, and polynomials $X_I$ of degree $I$ for $`I<k`$. An *array of height $h$* is a matrix $\mathsf{m}\in K^{2^h\times k}$. Its row $\rho$ stands for the polynomial $\sum_I\mathsf{m}(\rho,I)X_I$, and $\mathsf{m}(\xi)$ is the column of their values at $\xi$. The array *agrees* with an oracle $u$ at position $x$ if $\mathsf{m}(\xi_x)=u(x)$.

The first bit of the row index splits $\mathsf{m}$ into halves $\mathsf{m}^0,\mathsf{m}^1$. The *fold* at $z$ is $\mathsf{m}[z]=\mathsf{m}^0+z(\mathsf{m}^0+\mathsf{m}^1)$, and oracles and weights fold in the same way. A *line* is an affine map from $K$ to the arrays of height $h$. It equals $z\mapsto\ell[z]$ for exactly one array $\ell$ of height $h+1$.

**Pins.** A *pin of height $h$* is a point $\eta\in K^{h+n'}$. Its value on an array is $`\zeta_{\eta}(\mathsf{m})=\sum_{\rho,I}\mathrm{eq}(\eta,(\rho,I))\,\mathsf{m}(\rho,I)`$, and it *kills* the array if this is zero. If $\eta'$ drops the first coordinate of $\eta$, then $`\zeta_{\eta}(\mathsf{m})=\zeta_{\eta'}(\mathsf{m}^0)+\eta_1\zeta_{\eta'}(\mathsf{m}^0+\mathsf{m}^1)`$.

A *family of strength $s$* is either $s$ independent uniform pins or, if $n'\ge 2$, a list of $s+3$ *coded* pins. In coded pin $p$, two fixed column coordinates are $(w_p,w_p^2+w_p)$, for distinct constants $w_p$, and all other coordinates are independent and uniform.

**One level** turns a pinned opening for $K^k$, the *inner* one, into one for $K^{rk}$, where $r\le 2^R$ and $R\ge 1$. Vectors and weights in $K^{rk}$ are read as $r$ rows, by a fixed bijection of indices, and are padded with zero rows to height $R$. The prover's array is $`\mathsf{m}_0`$, and $`\mathsf{m}_i`$ is that array after $i$ folds.

- *Commit.* The prover sends the oracle $`u_0(x)=\mathsf{m}_0(\xi_x)`$, whose rows from $r$ on are read as zero. In round 0, the verifier draws a family of pins $\eta_p$ of height $R$. Let $\eta_p^{(i)}$ drop the first $i$ coordinates, and call $`d_{p,i}=\zeta_{\eta_p^{(i)}}(\mathsf{m}_{i-1}^0+\mathsf{m}_{i-1}^1)`$ the $i$-th *slope*. For each pin, the prover sends the value $`\alpha_{p,0}=\zeta_{\eta_p}(\mathsf{m}_0)`$ and the first slope $`d_{p,1}`$.
- *Folds.* Start from $(A_0,v_0)=(A,v)$. In round $i=1,\ldots,R$, the prover sends the slopes $`d_{p,i}`$ if $i>1$, and the two coefficients of a quadratic sum round on $`h_i(Z)=\langle A_{i-1}[Z],\mathsf{m}_{i-1}[Z]\rangle`$ with claim $`v_{i-1}`$. The verifier draws $z_i$. Fold $u$, $\mathsf{m}$ and $A$ at $z_i$, and put $v_i=h_i(z_i)$ and $`\alpha_{p,i}=\alpha_{p,i-1}+(z_i+\eta_{p,i})d_{p,i}`$.
- *Queries.* Run the inner commit phase on $`g=\mathsf{m}_R`$. The verifier draws $t$ positions $x$, each a uniform 64-bit integer modulo $n$, and one coefficient in $K$ for each pin and each position. The claims on $g$ are $\langle A_R,g\rangle=v_R$, $`\zeta_{\eta_p^{(R)}}(g)=\alpha_{p,R}`$ and $g(\xi_x)=u_R(x)$. Add them with these coefficients, the first with coefficient 1, and run the inner open phase on the sum.

In the next lemma, (a) is the Johnson bound and (c) is the argument about triangles. [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336) find a line by counting triples in this way, for their Theorem 4.1.

**Lemma B2 (lists and lines).** Let $a_0^2>n(k-1)$ and $a_0\le n$, and put

```math
L=\left\lfloor\frac{n(a_0-k+1)}{a_0^2-n(k-1)}\right\rfloor.
```

- (a) At most $L$ arrays agree with a given oracle on $a_0$ or more positions.
- (b) Let $h+n'\le n_v$. A fixed nonzero array of height $h$ is killed by all pins of a family of strength $s$ with probability at most $(n_v/q)^s$.
- (c) Let $D\ge 1$ be an integer. Let $\mathcal{P}$ be a set of at most $qL$ pairs $(z,\mathsf{m})$, with $\mathsf{m}$ of height $h$, fixed independently of such a family. Given *answers* $`(\beta_p,d_p)_p`$, a pair *survives* if $`\zeta_{\eta_p}(\mathsf{m})=\beta_p+zd_p`$ for all $p$. A line $\ell$ is *admissible* if at most $D$ values $z$ have a survivor other than $(z,\ell[z])$. Except with probability below $\mathsf{p}=(qL/D)^3(n_v/q)^s$ over the family, all answers have an admissible line.

*Proof.* (a) Take $L'$ such arrays, and for each a set of exactly $a_0$ positions where it agrees. Two arrays differ in some row by a nonzero polynomial of degree below $k$, so two sets meet in at most $k-1$ positions. If $n_x$ sets contain $x$, then Cauchy–Schwarz gives $(L'a_0)^2\le n\sum_xn_x^2\le nL'(a_0+(L'-1)(k-1))$. Rearrange.

(b) The value $`\zeta_{\eta}(\mathsf{m})`$ is a nonzero polynomial of degree at most $n_v$ in $\eta$, which settles the case of uniform pins. For coded pins, write it as $P_0+P_1x+P_2y+P_3xy$ in the two fixed coordinates, where the $P_i$ are polynomials in the others and are not all zero. Along $(x,y)=(w,w^2+w)$, the four monomials have degrees 0, 1, 2 and 3 in $w$. So we have a nonzero polynomial of degree at most 3 in $w$ over an integral domain, and it remains a nonzero polynomial at all but three of the $w_p$. That leaves at least $s$ independent pins.

(c) Call a triple of $\mathcal{P}$ *killed* if $z_1\ne z_2$, the third pair is off the line $\ell$ through the first two, and yet all pins kill $`\mathsf{m}_3+\ell[z_3]`$. By (b), the expected number of killed triples is at most $(qL)^3(n_v/q)^s$.

Suppose that some answers have no admissible line. Then survivors occur at more than $D$ values $z$. We can choose two with different $z$ in at least $(D+1)D$ ways, and a third off their line $\ell$ in at least $D+1$ ways. The affine maps $`\zeta_{\eta_p}(\ell[z])`$ and $\beta_p+zd_p$ agree at two points, hence also at $z_3$, so the triple is killed. Thus more than $D^3$ triples are killed, and Markov's inequality finishes the proof. ∎

Undoing a fold may cost $d$ positions of agreement, for a parameter $d$ of our choice. So the queries test for $a=a_0+Rd$ positions, which leaves $a_0$ when all $R$ folds are undone.

**Lemma B3 (errors of pins, folds and queries).** Take $a_0$ and $L$ as in Lemma B2, integers $d,D\ge 1$ and $n_v\ge R-1+n'$, and a family of strength $s$. Put $a=a_0+Rd$, and suppose that $a-2Rd\ge k$. Put $\mathsf{p}=(qL/D)^3(n_v/q)^s$ and $`\vartheta=\sum_{i=1}^R\mathsf{p}^{1/i}`$.

- (a) The level is a pinned opening. Its round errors are $\vartheta$ at the pins, $(n/d+D+2)/q+\vartheta$ at each fold, $((a-1)(1/n+2^{-64}))^t+1/q$ at the queries, and those of the inner opening. Since $`f^{*}`$ is one vector, the size of the list multiplies the error of no other round.
- (b) The bad set of the pins depends only on the oracle $u_0$, and $`f^{*}`$ is a function of $u_0$, the pins, their values and the first slopes. So the statement to be proved may be sent after the commit phase.
- (c) If the points $\xi_x$, the coefficients of the $X_I$ and the entries of $u_0$ lie in $B$, then $`f^{*}\in B^{rk}`$ on every accepted transcript that avoids the bad sets. So a protocol may let $`W^{*}`$ be the bits of $`f^{*}`$ if $`f^{*}\in B^{rk}`$, and otherwise leave the bad sets between the two phases empty.

The standard-parts design takes $s=R+3$. Then $\mathsf{p}=(L/D)^3n_v^{R+3}/q^R$, so the term $\mathsf{p}^{1/R}$ scales as $1/q$, as the first term of a fold's error does.

*Proof.* Write $`\zeta_{p,i}`$ for $`\zeta_{\eta_p^{(i)}}`$. Put $`\beta_{p,i}=\alpha_{p,i-1}+\eta_{p,i}d_{p,i}`$, so that $`\alpha_{p,i}=\beta_{p,i}+z_id_{p,i}`$.

*Completeness.* For an honest prover $`\beta_{p,i}=\zeta_{p,i}(\mathsf{m}_{i-1}^0)`$, so $`\alpha_{p,i}=\zeta_{p,i}(\mathsf{m}_i)`$. The sum rounds keep $`v_i=\langle A_i,\mathsf{m}_i\rangle`$, and evaluation at $\xi_x$ commutes with folding.

*A line for each fold.* Let $`\mathcal{P}_i`$ be the set of pairs $(z,\mathsf{m})$ such that $\mathsf{m}$ agrees with $`u_{i-1}[z]`$ on at least $a_0$ positions. It has at most $qL$ members, and it depends only on $`u_0,z_1,\ldots,z_{i-1}`$. The $\eta_p^{(i)}$ are a family of strength $s$ and height $R-i$, independent of these. Let $E_i$ be the event that Lemma B2(c) fails for this set and family. Given $u_0$, it has probability below $\mathsf{p}$, and it is decided by the challenges of rounds $0,\ldots,i-1$ alone.

We must charge $E_i$ to single rounds. If it happens, its conditional probability climbs from below $\mathsf{p}$ to 1 in $i$ rounds, so one of them makes a large jump. Call the challenges *lucky* after round $\tau\ge-1$ if, for some $i$ with $`\max(\tau,0)<i\le R`$,

```math
\Pr[E_i\mid\text{challenges of rounds}\le\tau]\ge\mathsf{p}^{(i-1-\tau)/i}.
```

They are not lucky at $\tau=-1$. If they are not lucky after round $\tau-1$, then this probability has mean below $\mathsf{p}^{(i-\tau)/i}$ over round $\tau$. By Markov's inequality, it reaches its threshold with probability at most $\mathsf{p}^{1/i}$. We declare bad the challenges that turn lucky, at most a fraction $\vartheta$, and leave the level's later bad sets empty after one of them.

At $\tau=i-1$ the threshold is 1 and $E_i$ is decided, so without luck $E_i$ does not happen. Let $\ell_i$, an array of height $R-i+1$, then be the first admissible line for the answers $`(\beta_{p,i},d_{p,i})`$. Let $`f^{*}`$ be the first $r$ rows of $\ell_1$, or 0 if the pins were lucky. This gives (b).

*Bad values of $z_i$.* Say that $\ell_i$ *fits* if $`\zeta_{p,i}(\ell_i^0)=\beta_{p,i}`$ and $`\zeta_{p,i}(\ell_i^0+\ell_i^1)=d_{p,i}`$ for all $p$. If it does not fit, then $\ell_i[z]$ matches all the answers for at most one $z$. So at most $D+1$ values have a survivor, and these are bad. If it fits, let $`\mathcal{I}_i`$ be the set of positions where it agrees with $`u_{i-1}`$. Three kinds of value are then bad.

- Those with a survivor off the line. There are at most $D$.
- Those where $\ell_i[z]$ agrees with $`u_{i-1}[z]`$ on more than $d$ positions outside $`\mathcal{I}_i`$. Such a position agrees for at most one $z$, so there are at most $n/d$.
- Those where the prover's $h_i$ meets $`h_i^{*}(Z)=\langle A_{i-1}[Z],\ell_i[Z]\rangle`$, if the two differ. There are at most 2.

*Bad queries.* Let $`g^{*}`$ be the vector that the inner commit phase defines, and let $\mathcal{I}$ be the set of positions where it agrees with $u_R$. The challenges are bad if $`|\mathcal{I}|<a`$ and all drawn positions lie in $\mathcal{I}$. A draw hits a given position with probability at most $1/n+2^{-64}$, which gives the first term. They are also bad if all drawn positions are present, some claim is false of $`g^{*}`$, and the sum is true. Given the positions, the error of the sum is a nonzero affine form in the coefficients, which gives $1/q$.

*Undoing the folds.* Take an accepted transcript that avoids all bad sets. By the inner opening, the sum is true of $`g^{*}`$. So all its claims are true, all drawn positions lie in $\mathcal{I}$, and $|\mathcal{I}|\ge a$. Put $`\ell_{R+1}=g^{*}`$ and $`\mathcal{I}_{R+1}=\mathcal{I}`$. We show for $i=R,\ldots,0$ that

```math
|\mathcal{I}_{i+1}|\ge a_0+id,\qquad\zeta_{p,i}(\ell_{i+1})=\alpha_{p,i}\ \text{ for all }p,\qquad\langle A_i,\ell_{i+1}\rangle=v_i.
```

Suppose that this holds at $i\ge 1$. Then $`(z_i,\ell_{i+1})`$ lies in $`\mathcal{P}_i`$ and survives. Since $z_i$ is not bad, $\ell_i$ fits and $`\ell_{i+1}=\ell_i[z_i]`$, and $`\mathcal{I}_i\subseteq\mathcal{I}_{i+1}`$ misses at most $d$ positions. Fitting gives $`\zeta_{p,i-1}(\ell_i)=\beta_{p,i}+\eta_{p,i}d_{p,i}=\alpha_{p,i-1}`$. From $`h_i^{*}(z_i)=v_i=h_i(z_i)`$ we get $`h_i=h_i^{*}`$, and so $`\langle A_{i-1},\ell_i\rangle=v_{i-1}`$. This is the statement at $i-1$. At $i=0$ it gives $`\langle A,f^{*}\rangle=v`$, since $A_0$ vanishes on the padding.

*Extraction.* The array $\ell_1$ agrees with $u_0$ on all but $Rd$ positions of $\mathcal{I}$. The extractor gets $`g^{*}`$ from the inner extractor and computes $\mathcal{I}$. It takes $k+2Rd\le a$ positions of $\mathcal{I}$, and decodes each row uniquely from at most $Rd$ errors.

For (c), we have $`|\mathcal{I}_1|\ge a_0\ge k`$, so each row of $\ell_1$ takes values in $B$ at $k$ points of $B$. It therefore lies in $B[Z]$, where the $X_I$ are a basis below degree $k$. ∎

Each level shortens the vector by a factor $r$. The last vector, the *tail*, is simply sent.

**Lemma B4 (tail).** Commit by sending $`f^{*}=f`$ in the clear, padded with zeros to a cube. On a claim $(A,v)$, run quadratic sum rounds on $\sum_b\tilde{A}(b)\tilde{f}(b)$ to a point $\rho$, and check that the last value is $\tilde{A}(\rho)\tilde{f}(\rho)$. This is a pinned opening with error $2/q$ per round. By induction with Lemma B3, levels that end in it form a pinned opening.

*Proof.* The verifier knows both tables. A false claim stays false except for at most 2 challenges per round, and the check rejects a false last value. Any values of $A$ on the padding meet zeros of $f$. ∎

### B.3 Layers

Every bit that the prover commits to must be encoded and hashed, so we would rather not commit to all the wires inside the verifiers' BLAKE3 calls. Besides each call's inputs and output, we commit to a quarter of its wires. We derive the rest in *layers*, in the manner of [Goldwasser, Kalai and Rothblum](https://doi.org/10.1145/1374376.1374396). A layer is a table of gates $AB+C$, and a sumcheck reduces a claim on its outputs to claims on its inputs.

This *layer step* treats 512 copies of a gate at once. Four bits are packed into a byte, so that one product in $\mathrm{GF}(2^8)$ holds all four products of bits. This is a reverse multiplication-friendly embedding, in the sense of [Cascudo, Cramer, Xing and Yuan](https://eprint.iacr.org/2018/429). Then one polynomial interpolates 128 such bytes, so that a single round does the work of seven, as in the univariate skip of [Gruen](https://eprint.iacr.org/2024/108).

Let $G_8=\mathrm{GF}(2^8)\subset K$, with trace $`\mathrm{Tr}(y)=\sum_{j<8}y^{2^j}`$. We interpolate on the kernel of the trace, $`\mathcal{D}=\{w_d:d<128\}`$. Its Lagrange polynomials $L_d$ have degree 127 and sum to 1.

**Lemma B5 (packing).**

- (a) A function $G_8\to K$ has an interpolant of degree at most 254 iff its values sum to 0.
- (b) There are $\nu_i,\theta_i\in G_8$, for $`i<4`$, with $\sum_i\nu_i=1$, such that $\varphi(a)=\sum_ia_i\nu_i$ satisfies $\mathrm{Tr}(\theta_i\varphi(a)\varphi(b))=a_ib_i$ for all $`a,b\in\mathbb{F}_2^4`$. Hence $\mathrm{Tr}(\theta_i\varphi(c))=c_i$, and $\varphi$ is injective.

*Proof.* (a) Since $Z^{256}+Z$ has derivative 1, the Lagrange polynomials of $G_8$ are $(Z^{256}+Z)/(Z+y)$. They are monic of degree 255, so the sum of the values is the interpolant's coefficient of $Z^{255}$.

(b) Both sides are bilinear in $a$ and $b$, so it is enough that $\mathrm{Tr}(\theta_i\nu_j\nu_k)$ is 1 for $i=j=k$ and 0 otherwise. Write elements of $`\mathbb{F}_2[x]/(x^8+x^4+x^3+x+1)`$ as bytes in hexadecimal, and take $\nu=(02,10,4\mathrm{d},5\mathrm{e})$, whose sum is 01. The table gives the ten products, and under each its AND with four masks.

| $jk$ | 00 | 11 | 22 | 33 | 01 | 02 | 03 | 12 | 13 | 23 |
|-|-|-|-|-|-|-|-|-|-|-|
| $\nu_j\nu_k$ | 04 | 1b | fa | e4 | 20 | 9a | bc | bc | 97 | 91 |
| Mask 87 | **04** | 03 | 82 | 84 | 00 | 82 | 84 | 84 | 87 | 81 |
| Mask 19 | 00 | **19** | 18 | 00 | 00 | 18 | 18 | 18 | 11 | 11 |
| Mask c9 | 00 | 09 | **c8** | c0 | 00 | 88 | 88 | 88 | 81 | 81 |
| Mask 89 | 00 | 09 | 88 | **80** | 00 | 88 | 88 | 88 | 81 | 81 |

Only the bold entries have an odd number of ones. So the parities under the masks are linear forms with the required values. Every linear form is $y\mapsto\mathrm{Tr}(\theta y)$ for some $\theta$, since the trace form is nondegenerate. For the last sentence, take $b=(1,1,1,1)$. ∎

The forms belong to $\theta=(93,8\mathrm{a},\mathrm{da},7\mathrm{e})$, as [a script](../../code/recursion/sampling-folding-encoding-lemmas/packing.py) shows. This is the embedding of [the batch prover for Keccak](../short-proofs/batch-keccak-prover.md), and the identity in (b) is proved [in Lean](../../lean/short-proofs/batch-keccak-prover) for these constants (`ByteFieldEmbed.rmfe_eval_points`).

**The layer step.** Here $A,B,C$ are tables of bits indexed by $(i,d,x)$, with $`i<4`$, $`d<128`$ and $x$ in a cube, and $T=AB+C$. The incoming claim $v$ is for

```math
\sum_{i,d,x}\tau_i\,\omega_d\,\Omega(x)\,T(i,d,x),
```

with public $\tau_i,\omega_d\in K$ and a public *tensor* $\Omega(x)=\prod_b\mu_b(x_b)$, which has one factor for each bit of $x$. Pack and interpolate $A$ as $A_x(Z)=\sum_dL_d(Z)\varphi(A(\cdot,d,x))$, and likewise $B$ and $C$. Then $P_x=A_xB_x+C_x$ has degree at most 254, and $T(i,d,x)=\mathrm{Tr}(\theta_iP_x(w_d))$ by Lemma B5(b).

The obstacle is that the trace is not linear over $K$. It is a sum of eight Frobenius powers, so we split the claim into eight pieces, and in each we move the power onto the public weights. For $`j<8`$, put

```math
M_j=\sum_x\Omega(x)^{2^j}P_x,\qquad c_j=\sum_i\tau_i^{2^j}\theta_i,\qquad y_j^{*}=c_j\sum_d\omega_d^{2^j}M_j(w_d).
```

1. The prover sends $y_0,\ldots,y_6$. The verifier puts $`y_7=v^{128}+\sum_{j<7}y_j^{2^{7-j}}`$ and draws $\gamma$. Now $\sum_j\gamma^jy_j$ is a claim for $`\sum_{j,d}\Gamma(j,d)M_j(w_d)`$, where $\Gamma(j,d)=\gamma^jc_j\omega_d^{2^j}$.
2. Three quadratic sum rounds on the bits of $j$ end at a point $\rho$, with a claim $v'$ for $`\sum_d\Gamma'(d)N^{*}(w_d)`$. Here $\Gamma'=\sum_j\mathrm{eq}(\rho,j)\Gamma(j,\cdot)$ and $`N^{*}=\sum_j\mathrm{eq}(\rho,j)M_j`$. The prover gives a polynomial $N$ by its values on $G_8$, which must sum to 0 and satisfy $\sum_d\Gamma'(d)N(w_d)=v'$. (If $\Gamma'\ne 0$, this implies two of the values, and 254 are sent.) The verifier draws $z$. Now $N(z)$ is a claim for $\sum_x\Omega'(x)P_x(z)$, where $\Omega'=\sum_j\mathrm{eq}(\rho,j)\Omega^{2^j}$.
3. Replace $\Omega'(x)$, $A_x(z)$, $B_x(z)$ and $C_x(z)$ in this sum by their extensions in $x$. Cubic sum rounds on all bits of $x$ end at a point $r$, with a claim $v''$. The prover sends $a,b,c$, and the verifier checks that $v''=\tilde{\Omega}'(r)(ab+c)$. It computes $\tilde{\Omega}'(r)$ as $\sum_j\mathrm{eq}(\rho,j)\prod_b((1+r_b)\mu_b(0)^{2^j}+r_b\mu_b(1)^{2^j})$.

The values $a,b,c$ are the outgoing claims, and they are linear in the gates' inputs: $`a^{*}=\sum_{i,d,x}\nu_iL_d(z)\,\mathrm{eq}(r,x)A(i,d,x)`$, and likewise $`b^{*}`$ and $`c^{*}`$.

**Lemma B6 (layer step).** True messages keep a true claim true. A false $v$ leads to rejection or to $`(a,b,c)\ne(a^{*},b^{*},c^{*})`$. The round errors are $7/q$ at $\gamma$, $2/q$ in the quadratic rounds, $254/q$ at $z$ and $3/q$ in the cubic rounds.

*Proof.* We have $`y_j^{*}=\sum_{i,d,x}(\tau_i\omega_d\Omega(x))^{2^j}\theta_iP_x(w_d)`$. Raising this to the power $2^{7-j}$ gives every piece the same weights, and summing over $j$ assembles the trace:

```math
\sum_{j<8}(y_j^{*})^{2^{7-j}}=\sum_{i,d,x}(\tau_i\omega_d\Omega(x))^{128}\,T(i,d,x)=(v^{*})^{128}.
```

The verifier's $y$ obeys this identity with $v$, and $\mathrm{Fr}$ is injective. So a false $v$ gives $`y\ne y^{*}`$, and the next claim's error has at most 7 roots in $\gamma$. The rounds on $j$ are quadratic, since they run on a sum of products of two tables. A false $v'$ gives $`N\ne N^{*}`$, and both have degree at most 254, by Lemma B5(a) for $N$. In step 3 the round polynomials are cubic, and the formula for $\tilde{\Omega}'(r)$ holds because each $\Omega^{2^j}$ is a tensor. True $a,b,c$ make the right side of the check the true value, even if $\tilde{\Omega}'(r)=0$, so they cannot pass with a false $v''$. ∎

**BLAKE3 in four planes.** Write $+$ for XOR and $\boxplus$ for addition modulo $2^{32}$. BLAKE3's mixing function takes 32-bit words $(a,b,c,d)$ and message words $x,y$ to $(a_2,b_2,c_2,d_2)$, by

```math
a_1=a\boxplus b\boxplus x,\qquad d_1=(d+a_1)\ggg 16,\qquad c_1=c\boxplus d_1,\qquad b_1=(b+c_1)\ggg 12,
```

```math
a_2=a_1\boxplus b_1\boxplus y,\qquad d_2=(d_1+a_2)\ggg 8,\qquad c_2=c_1\boxplus d_2,\qquad b_2=(b_1+c_2)\ggg 7.
```

As a circuit, the hash is very deep. But look at bit positions modulo 4. XOR and the rotations by 16, 12 and 8 keep them. Only a carry or the rotation by 7 changes a position modulo 4, and both raise it by 1. So information flows around a cycle of four classes of positions. If we commit to everything that enters one class, the cycle is cut, and all the hash's rounds together unroll into four layers.

Split each sum of three words into two adders. Here *plane* $`l<4`$ is the set of bit positions $4j+l$. Its *wires* are the carries into these positions and the bits of each $b_2$ there.

**Lemma B7 (four planes).**

- (a) Every operand bit and state bit in plane $l$ is an XOR of wires of plane $l$ and of plane-$`l`$ bits of the chaining value, the message and the public constants (IV, counter, length and flags).
- (b) For an adder with operands $p,p'$ and carry word $\kappa$, we have $\kappa_0=0$, and the carry into position $i+1\le 31$ is $`(p_i+\kappa_i)(p'_i+\kappa_i)+\kappa_i`$. Bit $4j+l+1$ of $b_2$ is bit $4(j+2)+l$ of $b_1+c_2$, with positions taken modulo 32. So gates on plane $l$ give the wires of plane $l+1\bmod 4$.
- (c) Commit to the chaining value, the message, the final state and the wires of plane 0, with $\kappa_0=0$ fixed, and define the wires of planes 1, 2 and 3 by (b). The *closing constraints* say that the gates of plane 3 equal the committed wires of plane 0. The *output constraints* say that, in each plane, the final state as given by (a) equals the committed one. These constraints all hold iff the committed wires and final state are those of the compression function.

*Proof.* A bit of a sum is $`p_i+p'_i+\kappa_i`$, the bits of $b_2$ are wires, and the other operations keep positions modulo 4. This gives (a) by induction in program order. For (b), the stated expression is the majority of $p_i$, $`p'_i`$ and $\kappa_i$, and $`(b_2)_i=(b_1+c_2)_{i+7}`$.

(c) If the constraints hold, then so does every equation for a carry or a bit of $b_2$, by definition or by a closing constraint. Induct on the operations in program order, and inside an adder on the bits, from $\kappa_0=0$. All wires have their true values, and the output constraints fix the final state. Conversely, true wires in plane 0 define true wires in planes 1, 2 and 3 in turn, and the constraints hold. ∎

[A script](../../code/recursion/sampling-folding-encoding-lemmas/planes.py) builds the circuit, checks (a) and (b) on every wire, and tests (c) against BLAKE3. Plane 0 has 2,800 wires, and each of the others has 3,136.

**The four layers.** An *instance* $I=(i,d,e)$, where $e$ has $\mathit{NE}$ bits, holds a pair of hash calls, with committed bits $W(I;\cdot)$. An absent instance has zero words and zero constants. A *gate* is a pair $g=(p,\beta)$ with $`p<64`$ and $`\beta<128`$, and the index of the layer step is $x=(e,p,\beta)$.

Layer $l$ is the table $T_l=A_lB_l+C_l$. At $(I;p,\beta)$, each of $A_l,B_l,C_l$ is a public constant plus an $`\mathbb{F}_2`$-linear form in $W(I;\cdot)$ and, for $l>0$, in $`T_{l-1}(I;\cdot)`$. The constant may depend on $I$, but the linear form is the same for all instances.

For $`l<3`$, the table $T_l$ holds the wires of plane $l+1$. On a set $O$ of gates, it also holds the errors $R_l$ of the output constraints of plane $l$, where a constraint's error is the sum of its two sides. The table $T_3$ holds the errors of the closing constraints and of the output constraints of plane 3. Other gates are 0.

**The four-layer protocol** must show that $T_3$, $R_0$, $R_1$ and $R_2$ are all zero. It starts from the claim that a random combination of $T_3$ is zero, and works down. Above layer 0, a layer step leaves a claim on $W$ and on the layer below, to which we add the claim that the $R$ of the layer below is zero. The part on $W$ is set aside, and the rest is handed down.

- *Top.* The verifier draws $c'\in K^9$, $r'\in K^{\mathit{NE}}$, $\kappa'\in K^6$ and $t\in K$. The claim on $T_3$ is $v=0$, with $\tau_i\omega_d=\mathrm{eq}(c',(i,d))$ and $`\Omega=\mathrm{eq}(r',e)\,\mathrm{eq}(\kappa',p)\,t^{\beta}`$.
- *Layer $l=3,2,1,0$.* Run the layer step, which ends at $r=(r_e,r_g)$. Its challenges define the *fold* of a table $S$ over the instances, $`\bar{S}(\cdot)=\sum_I\nu_iL_d(z)\,\mathrm{eq}(r_e,e)S(I;\cdot)`$. The verifier draws $\alpha$, and sets $v$ to $c+\alpha a+\alpha^2b$ plus the folded constants. This is a claim for $`\langle U,\bar{W}\rangle+\langle U',\bar{T}_{l-1}\rangle`$. The weights $U$ and $U'$ are $\mathrm{eq}(r_g,\cdot)$ times $1,\alpha,\alpha^2$, pulled back through the linear forms of $C_l,A_l,B_l$, and $U'$ has the further term $\alpha^3\mathrm{eq}(r_g,\cdot)$ on $O$. For $l=0$ there is no $U'$, and $v$ is a pending claim on $\bar{W}$.
- *Hand-over, for $l>0$.* The prover sends a claim $v_w$ for $`\langle U',\bar{T}_{l-1}\rangle`$, which leaves $v+v_w$ as a pending claim for $\langle U,\bar{W}\rangle$. Seven quadratic sum rounds from $v_w$, on $p$ and the top bit $\beta_6$ of $\beta$, end at $`(\kappa'',r_{\beta})`$. For each value $`\beta'<64`$ of the other six bits, the prover sends a claim $`n_{\beta'}`$ for the extension of $`\bar{T}_{l-1}`$ at $`(\kappa'',r_{\beta},\beta')`$. The verifier checks that $`\sum_{\beta'}\tilde{U}'(\kappa'',r_{\beta},\beta')\,n_{\beta'}`$ is the last value of the rounds, and draws a new $t$. The claim on $`T_{l-1}`$ is $`v=\sum_{\beta'}t^{\beta'}n_{\beta'}`$, with $\tau_i=\nu_i$, $\omega_d=L_d(z)$ and $`\Omega=\mathrm{eq}(r_e,e)\,\mathrm{eq}(\kappa'',p)\,\mathrm{eq}(r_{\beta},\beta_6)\,t^{\beta\bmod 64}`$.

A pending claim may be *shortened* by quadratic sum rounds on its index.

**Theorem B8 (layers).** Fix $W$ before the top challenges. If a constraint of Lemma B7(c) fails in some instance, then the protocol ends in rejection or with a false pending claim. The round errors are $(142+\mathit{NE})/q$ at the top, those of Lemma B6 in the layer steps, $3/q$ at $\alpha$, $2/q$ in the quadratic rounds and $63/q$ at the $t$ of a hand-over. The bad sets depend only on $W$ and the transcript of these rounds. If all the constraints hold, then true messages leave true claims.

*Proof.* The linear forms do not depend on the instance, so folding commutes with them. With $\delta_a,\delta_b,\delta_c$ the errors of $a,b,c$, the error of $v$ after $\alpha$ is therefore

```math
\delta_c+\alpha\delta_a+\alpha^2\delta_b+\alpha^3\varrho_l,\qquad\text{where}\quad\varrho_l=\sum_{g\in O}\mathrm{eq}(r_g,g)\bar{R}_{l-1}(g)\quad\text{and}\quad\varrho_0=0.
```

*A false claim on $T_l$ travels down.* Every weight $\Omega$ is a tensor, since $t^{\beta}=\prod_b(t^{2^b})^{\beta_b}$. So Lemma B6 makes some $\delta$ nonzero, and $v$ is false except for at most 3 values of $\alpha$. For $l=0$ this is a false pending claim. For $l>0$, either the pending claim $v+v_w$ is false, or $v_w$ is. A false pending claim stays false except for at most 2 challenges in each round that shortens it, and other rounds do not touch it. A false $v_w$ stays false through the seven rounds, so the check forces a false $`n_{\beta'}`$. Then the claim on $`T_{l-1}`$ is false except for at most 63 values of $t$.

*A failed constraint starts a false claim.* If $T_3\ne 0$, then the true value of the top claim is a nonzero polynomial in the top challenges, because the weights are linearly independent polynomials. Its degree is at most $9+\mathit{NE}+6+127$.

Otherwise $`R_{l-1}\ne 0`$ for some $1\le l\le 3$. Fix such an $l$, and leave empty all bad sets before the $z$ of layer $l$. Extend $`R_{l-1}`$ by zero outside $O$. Since $\varphi$ is injective, there is an $x$ for which $`\sum_dL_d(Z)\varphi(R_{l-1}(\cdot,d,x))`$ is a nonzero polynomial, of degree at most 127. So the table of these polynomials' values at $z$ is nonzero except for at most 127 challenges. Each cubic round binds one variable of this table, and makes a nonzero table zero for at most one challenge. Hence $\varrho_l\ne 0$, so $v$ is false except for at most 3 values of $\alpha$, and it travels down as before. ∎

### B.4 Accumulation, glue and batching

Three stages remain. From here on the slots are indexed by $`i\in\{0,1\}^L`$. Each slot has 64-bit *words*, committed or public, which we read as elements of $k_0=\mathrm{GF}(2^{64})\subset K$.

#### Accumulation

A wallet proof's verifier needs inner products with large public matrices, and inside the block proof it takes them on trust. We treat slots that each need two values of one matrix $M$, and check them all with one evaluation of $\tilde{M}$.

A random combination of the slots' claims is a single claim for $\langle M,u\rangle$, and a sumcheck reduces it to $\tilde{M}(a)\tilde{u}(a)$ at one point $a$. The verifier computes $\tilde{M}(a)$ itself. A second sumcheck, over the slots, reduces $\tilde{u}(a)$ to claims that are linear in their words.

Those claims are in the wrong field. Wallet proofs work in $E=k_0[Y]/(Y^3+Y+1)$, which has $2^{192}$ elements and does not fit in $K$. But both lie in $E'=K[Y]/(Y^3+Y+1)$. (These are fields, since 3 divides neither 64 nor 128.) There an equation over $E$ is three equations over $K$, one for each power of $Y$, and we test a random combination of them.

Read $M$ as a table over $E$ on $`\{0,1\}^m`$. For $j=1,2$, slot $i$ has a table $u_j(i)$ and a hint $v_j(i)\in E$, made of three words, that should equal $\langle M,u_j(i)\rangle$. The tables have *product form* if, for every $a\in E^m$, each $`\tilde{u}_j(i)(a)`$ is a product of *factors* $f(i)$, each an $E$-affine function of the words of slot $i$, with public coefficients that do not depend on $i$.

For example, if a slot wants $\tilde{M}$ at a point $x$ among its words, then its table is $\mathrm{eq}(x,\cdot)$, and the factors are the $1+x_t+a_t$. Several of them become one factor if their monomials in $x$ are committed as further words. The product form then holds once the constraints that define those words do.

Count $v_1+\eta v_2$ as one more factor, for the challenge $\eta$ below. Let $\Delta$ be the largest number of factors in a product, and let $`f_0,\ldots,f_{n_f-1}`$ be all the factors, with constant terms $`f_{\mu}^{\circ}`$. The challenges of steps 1 and 2 lie in $E$, except for $\lambda$.

1. *Matrix.* The verifier draws $r_0\in E^L$ and $\eta$. Put $u=\sum_i\mathrm{eq}(r_0,i)(u_1+\eta u_2)(i)$. The prover sends a claim $V$ for $\langle M,u\rangle$, and $m$ quadratic sum rounds end at a point $a$, with a claim $w$. The prover sends $T$. The verifier checks that $T=\tilde{M}(a)$ and draws $\kappa$.
2. *Slots.* Now $w+\kappa V$ is a claim for $`\sum_i\mathrm{eq}(r_0,i)\,[T(\tilde{u}_1+\eta\tilde{u}_2)(a)+\kappa(v_1+\eta v_2)]`$. Read the bracket as a polynomial in the extensions of the factors, and run $L$ eq rounds of degree $\Delta$, which end at $r'$. The prover sends claims $`F_{\mu}`$ for the $`\tilde{f}_{\mu}(r')`$. The verifier checks the last value against the bracket at the $`F_{\mu}`$, and draws $\beta$ and then $\lambda\in K$.
3. *Field.* Let $\psi:E'\to K$ be the $K$-linear map with $\psi(Y^j)=\lambda^j$ for $`j<3`$. Write $`\sum_{\mu}\beta^{\mu}(f_{\mu}+f_{\mu}^{\circ})=\sum_{j<3}g_jY^j`$ with $g_j(i)\in k_0$, and put $\Gamma_j(i)=\psi(\mathrm{eq}(r',i)Y^j)$. Then $`\psi(\sum_{\mu}\beta^{\mu}(F_{\mu}+f_{\mu}^{\circ}))`$ is a claim for $`\sum_{i,j}\Gamma_j(i)g_j(i)`$. Run $L$ quadratic sum rounds over $K$, which end at $r''$. They have their own messages, but may share their challenges with another claim. The prover sends claims for the $`\tilde{g}_j(r'')`$, and the verifier checks the last value, using $`\tilde{\Gamma}_j(r'')=\psi(Y^j\mathrm{eq}(r',r''))`$. It draws $`\theta'_0,\theta'_1,\theta'_2\in K`$, and adds the three claims, with these coefficients, to a running linear claim.

**Theorem B9 (accumulation).** Fix the words, and let the tables have product form. If $v_j(i)\ne\langle M,u_j(i)\rangle$ for some $i$ and $j$, then the protocol ends in rejection or with a false $K$-linear claim on the committed bits. The round errors are $(L+1)/|E|$ at $(r_0,\eta)$, $2/|E|$ in the rounds on $M$, $1/|E|$ at $\kappa$, $\Delta/|E|$ in the eq rounds and $(n_f-1)/|E|$ at $\beta$. They are $2/q$ at $\lambda$ and in the rounds of step 3, and $1/q$ at $\theta'$.

*Proof.* Let $\delta_j(i)$ be the errors of the hints. Then $\sum_i\mathrm{eq}(r_0,i)(\delta_1+\eta\delta_2)(i)$ is a nonzero polynomial of degree at most $L+1$. Except at its zeros, $V$ differs from $\langle M,u\rangle$ or from $\sum_i\mathrm{eq}(r_0,i)(v_1+\eta v_2)(i)$. In the first case the rounds leave $w\ne T\tilde{u}(a)$. So in either case the error of the claim in step 2 is a nonzero polynomial of degree at most 1 in $\kappa$.

The true round polynomials have degree at most $\Delta$, and a false last value passes the check only with a false $`F_{\mu}`$. So $`\epsilon=\sum_{\mu}\beta^{\mu}(F_{\mu}+F_{\mu}^{*})`$ is nonzero except for at most $n_f-1$ values of $\beta$. It then has a nonzero coordinate over $k_0$, so $\psi(\epsilon)$ is a nonzero polynomial of degree at most 2 in $\lambda$. This is the error of the claim in step 3: since $\mathrm{eq}$ sums to 1,

```math
\sum_{\mu}\beta^{\mu}(F_{\mu}^{*}+f_{\mu}^{\circ})=\sum_i\mathrm{eq}(r',i)\sum_jg_j(i)Y^j,
```

which $\psi$ takes to $`\sum_{i,j}\Gamma_j(i)g_j(i)`$. Linearity over $K$ also gives $`\tilde{\Gamma}_j(r'')=\psi(Y^j\sum_i\mathrm{eq}(r',i)\,\mathrm{eq}(r'',i))`$, which is the stated value. So the check forces a false claim for some $`\tilde{g}_j(r'')`$, and the error of the running claim is a nonconstant affine function of $\theta'$.

Finally, each $g_j$ is $k_0$-linear in a slot's words, with coefficients free of $i$, and a word is $k_0$-linear in its bits. So $`\tilde{g}_j(r'')`$ is $K$-linear in the bits. The verifier computes the part on public words itself, and moves it to the claimed value. ∎

With $J$ hints in a slot, combined by $1,\eta,\ldots,\eta^{J-1}$, the same proof holds and the first error is $(L+J-1)/|E|$.

The standard-parts design has two kinds of wallet proof, one for value and one for spend authority, and it runs the accumulation and the glue once for each kind. Theorem B9 covers the first. The second has two more hints, on a second matrix, and Lemma ACC2 in Appendix F.3 of [the design](../systems/standard-parts-design.md) extends the theorem to them.

#### Glue

The remaining constraints link the hash calls and the hints. All that we ask of them is that they are quadratic, and the same in every slot. A random combination of them is then the inner product of two vectors of linear functions, plus a linear term. A sumcheck collapses the slots into one. Then we halve the two vectors repeatedly, as in the inner-product argument of [Bootle et al.](https://eprint.iacr.org/2016/263), until a single product is left. The prover sends one of its factors, and that makes the claim linear.

**Layout.** Split the index of $W$ as $(I;g,c)$, where $`c<32`$ is a bit's position in its symbol, $g$ ranges over a fixed cube, and $I$ now collects all the other index bits. A slot sees its committed bits as finitely many tables $W_m(i;\ell,g,c)$, numbered by $m$, with $`\ell\in\{0,1\}^{n_{\ell}}`$. Each triple $(m,i,\ell)$ either *names* a public index $I$, and then $W_m(i;\ell,g,c)=W(I;g,c)$, or is *unused*, and then these bits are read as zero.

**Forms.** A *public column* is a function $`\{0,1\}^L\to K`$ that the verifier knows, such as the constant 1. A *form* is a function of $i$ that is a $K$-linear combination of public columns and bits $W_m(i;\cdot)$, with public coefficients that do not depend on $i$. Words and constants are forms. So is any fixed $`\mathbb{F}_2`$-linear map from them to $k_0$, such as a sum of multiples, a single bit or a power of $\mathrm{Fr}$. Indeed, its part on public words and constants is a public column, and its part on committed words is a fixed combination of their bits.

A *glue constraint* is $`R_p=\sum_{\tau}a_{p\tau}b_{p\tau}+d_p`$, where $`p<2^{n_r}`$ and the $`a_{p\tau},b_{p\tau},d_p`$ are forms. It is true in slot $i$ if $R_p(i)=0$, and unused constraints are zero. An equation over $E$ counts as three constraints, one for each coordinate. A product of more than two factors needs committed intermediate words, each with its own constraint.

**The glue stage** begins after the accumulation's challenge $\lambda$, and carries out step 3 of the accumulation as it goes. We call the claim that starts that step the *added claim*. All challenges lie in $K$, and $L$, $n_r$, $`n_{\ell}`$ and the $H$ below are arbitrary.

1. *Constraints.* The verifier draws $r\in K^L$ and $\gamma\in K^{n_r}$. Write $`\sum_p\mathrm{eq}(\gamma,p)R_p=\sum_{e<2^H}P_eQ_e+C`$ with forms $P_e,Q_e,C$: move each weight into the second factor, collect the products with the same first factor, and pad with zeros. Put $`\mathcal{G}=\sum_e\tilde{P}_e\tilde{Q}_e+\tilde{C}`$. The value $v=0$ is a claim for $\sum_i\mathrm{eq}(r,i)\mathcal{G}(i)$.
2. *Slots.* Run $L$ quadratic eq rounds, which end at $r''$. The sum rounds on the added claim run beside them, with their own messages and the same challenges. Now $v$ is a claim for $`\langle\mathsf{a},\mathsf{b}\rangle+s\,\tilde{C}(r'')`$, where $`\mathsf{a}_e=\tilde{P}_e(r'')`$, $`\mathsf{b}_e=\tilde{Q}_e(r'')`$ and $s=1$.
3. *Halving, $H$ times.* Split $\mathsf{a}=(\mathsf{a}^0,\mathsf{a}^1)$ and $\mathsf{b}=(\mathsf{b}^0,\mathsf{b}^1)$. The prover sends claims $y_0,y_1$ for $\langle\mathsf{a}^0,\mathsf{b}^1\rangle$ and $\langle\mathsf{a}^1,\mathsf{b}^0\rangle$, and the verifier draws $x$. Put $v:=y_0+xv+x^2y_1$, $\mathsf{a}:=\mathsf{a}^0+x\mathsf{a}^1$, $\mathsf{b}:=x\mathsf{b}^0+\mathsf{b}^1$ and $s:=xs$. The claim keeps its shape, and at the end $\mathsf{a},\mathsf{b}\in K$.
4. *Closing.* The prover sends a claim $y$ for $\mathsf{a}$, and claims $G_j$ for the $`\tilde{g}_j(r'')`$, which are checked as in the accumulation. The verifier draws $`\rho,\theta'_0,\theta'_1,\theta'_2`$. Then $`v:=v+\rho y+\sum_j\theta'_jG_j`$ is a claim for $`\rho\mathsf{a}+y\mathsf{b}+s\,\tilde{C}(r'')+\sum_j\theta'_j\tilde{g}_j(r'')`$. This is $\tilde{D}(r'')$ for one form $D$, whose coefficients the verifier knows. It adds the part on public columns to $v$. That leaves a claim for $\sum_m\langle U_m,S_m\rangle$, where the $U_m(\ell,g,c)$ are the coefficients of the bits in $D$, and $S_m(\ell,g,c)=\sum_i\mathrm{eq}(r'',i)W_m(i;\ell,g,c)$.
5. *Index.* Run $`n_{\ell}`$ quadratic sum rounds on the bits of $\ell$, which end at $\chi$. The last value is a pending claim for $\sum_m\langle U_m^{\chi},S_m^{\chi}\rangle$, where $`f^{\chi}(g,c)=\sum_{\ell}\mathrm{eq}(\chi,\ell)f(\ell,g,c)`$.

**Theorem B10 (glue).** Fix the glue constraints, the named indices, the bits and the public columns before the challenges. If some constraint is false in some slot, or the added claim is false, then the stage ends in rejection or with a false pending claim. The round errors are $(L+n_r)/q$ in step 1, $2/q$ in each round of steps 2, 3 and 5, and $1/q$ at the closing. If all the constraints and the added claim are true, then true messages pass the check and leave a true pending claim.

*Proof.* Let $\epsilon$ be the error of the current $v$. On the cube $\mathcal{G}(i)=\sum_p\mathrm{eq}(\gamma,p)R_p(i)$, so the first error is the extension of the table $R_p(i)$ at $(r,\gamma)$. Since $\mathcal{G}$ has degree at most 2 in each variable, the eq rounds are quadratic, and they end with a claim for $\mathcal{G}(r'')$. In a halving,

```math
\langle\mathsf{a}^0+x\mathsf{a}^1,\;x\mathsf{b}^0+\mathsf{b}^1\rangle=y_0^{*}+x\langle\mathsf{a},\mathsf{b}\rangle+x^2y_1^{*},
```

so the new error is $`(y_0+y_0^{*})+x\epsilon+x^2(y_1+y_1^{*})`$. At the closing, let $\delta$ and $`\delta'_j`$ be the errors of $y$ and $G_j$. The new error is $`\epsilon+\delta\mathsf{b}+\rho\delta+\sum_j\theta'_j\delta'_j`$, where $`\epsilon,\mathsf{b},\delta,\delta'_j`$ are fixed before the challenges. The form $D$ exists because the last $\mathsf{a}$ and $\mathsf{b}$ are public combinations of the $`\tilde{P}_e(r'')`$ and $`\tilde{Q}_e(r'')`$, the $g_j$ are forms, and $f\mapsto\tilde{f}(r'')$ is $K$-linear. The index rounds are quadratic, since they run on a sum of products of two tables. At every step true messages keep true claims true, which proves the last sentence.

*A false constraint.* The first error is a nonzero polynomial of degree at most $L+n_r$. Each eq round keeps $\epsilon\ne 0$ except for at most 2 challenges. So does each halving, whose new error has middle coefficient $\epsilon$. At the closing, the new error is $\epsilon$ if $\delta$ and all $`\delta'_j`$ vanish. Otherwise it is a nonconstant affine function of the challenges, which is zero with probability $1/q$. The index rounds are ordinary sum rounds.

*True constraints and a false added claim.* Leave the bad sets of steps 1 and 3 empty. The added claim stays false except for at most 2 challenges in each sum round, so the check forces some $`\delta'_j\ne 0`$. The error after the closing is then nonconstant, whatever $\epsilon$ and $\delta$ are, and the index rounds follow as before. The case is fixed before the stage begins, so the errors of the two cases do not add in the shared rounds. ∎

**With the accumulation.** Together the two stages catch a false constraint or a false hint. If a glue constraint is false, leave the bad sets of the accumulation's steps 1 and 2 empty. If all are true, including those that define committed monomials, then the product form holds, and the proof of Theorem B9 turns a false hint into rejection or a false added claim. We used only that the $g_j$ are forms and that $r'$, $\lambda$ and the added claim precede the stage, so any accumulation that ends in step 3 will do.

**Tables of different lengths.** Number the bits of $\ell$ from 0, and let table $m$ be unused at all $\ell\ge 2^{\bar{n}}$. Then $S_m^{\chi}$ is that of the table on $\bar{n}$ bits, times $`\prod_{\bar{n}\le t<n_{\ell}}(1+\chi_t)`$, since $\mathrm{eq}(\chi_t,0)=1+\chi_t$. So one more index bit for a longer table costs one more round of error $2/q$, and one more factor $1+\chi_t$ in the weights of the shorter tables.

#### Batching

Every pending claim now concerns tables of the same kind, $S_m(g,c)=\sum_Iw_m(I)W(I;g,c)$, with public weights $w_m$. For the glue stage, $w_m(I)$ is the sum of $`\mathrm{eq}(r'',i)\,\mathrm{eq}(\chi,\ell)`$ over the triples $(m,i,\ell)$ that name $I$. The claims from the layers are shortened until they lie on the same cube $(g,c)$. One sumcheck then moves all the claims to a common point, where they can be added into a claim that the switch accepts.

**Lemma B11 (end batching).** Take $N'$ such tables $S_m$ and public tables $U_m$, for $`m<N'`$, all on one cube. Split their indices into sets $`\mathcal{M}_n`$, for $`n<N`$, and let $v_n$ be a claim for $`\sum_{m\in\mathcal{M}_n}\langle U_m,S_m\rangle`$. The verifier draws $\mu$, and quadratic sum rounds from $\sum_n\mu^nv_n$ end at $(\xi,\xi')$. The prover sends claims for the $`\tilde{S}_m(\xi,\xi')`$, and the verifier checks the last value, using the $`\tilde{U}_m(\xi,\xi')`$. It draws $\nu$, and adds these claims with coefficients $\nu^m$ to get $\bar{v}$.

A false $v_n$ leads to rejection or to a false $\bar{v}$. The round errors are $(N-1)/q$ at $\mu$, $2/q$ in the sum rounds and $(N'-1)/q$ at $\nu$. The claim $\bar{v}$ is an incoming claim for Lemma B1, with $`w(I,g)=\sum_m\nu^mw_m(I)\,\mathrm{eq}(\xi,g)`$ and $\lambda_c=\mathrm{eq}(\xi',c)$.

*Proof.* The error of the combined claim is a nonzero polynomial of degree at most $N-1$ in $\mu$, and the rounds keep it nonzero. Passing the check then takes a false claim for some $`\tilde{S}_m(\xi,\xi')`$, so the error of $\bar{v}$ is a nonzero polynomial of degree at most $N'-1$ in $\nu$. For the last sentence, expand $`\sum_m\nu^m\tilde{S}_m(\xi,\xi')`$. ∎

## C. Statistical hiding of a dithered linear digest

In [the ledger from one-proof soundness](../systems/one-proof-ledger.md), a proof that merges other proofs comes with a [lattice digest](lattice-digest-link.md) of them. Neither the digest nor the proof about it should show which proofs were merged.

### The digest alone

A linear digest multiplies its input by a public matrix, the key. The usual way to make it hide is to append random entries to the input, a *blinder*. By the leftover hash lemma, the digest is then nearly uniform if the blinder has rather more entropy than the digest has bits. For a long digest, that is a long blinder.

But some outputs can tolerate noise, because their low bits are going to be rounded away. From these we subtract a random *dither*. Its entropy counts in full, although the key never mixes it, because two different dithers cannot collide under the same blinder. For example, take 100 outputs modulo a prime near $2^{63}$. Alone, the blinder needs 6,300 bits and a margin. With 46 bits of dither on each output, it needs 1,700 and the same margin.

For distributions $P,U$ on a finite set, the statistical distance is $\mathrm{SD}(P,U)=\frac{1}{2}\sum_v|P(v)-U(v)|$. We also use

```math
\chi^2(P\parallel U)=\sum_v\frac{P(v)^2}{U(v)}-1,\qquad\mathrm{KL}(P\parallel U)=\sum_vP(v)\ln\frac{P(v)}{U(v)},\qquad\mathrm{BC}(P,U)=\sum_v\sqrt{P(v)U(v)},
```

and the squared Hellinger distance $H^2=1-\mathrm{BC}$. Counting collisions bounds $\chi^2$. We convert that to $H^2$, so that the bound for $Q$ digests grows as $\sqrt{Q}$ rather than $Q$. The collision probability $\mathrm{cp}(X)$ is the probability that two independent copies of $X$ are equal.

[Yasunaga](https://eprint.iacr.org/2021/110) proves the leftover hash lemma in Hellinger distance, uses that distance in adaptive games in this way, and credits the step from collisions to Chung and Vadhan. Lemma C1 below also counts a dither, and bounds each good key rather than the mean.

Let $R_q$ be a finite commutative ring, $`G=R_q^{\,a}\times R_q^{\,b}`$, and $U_G$ the uniform distribution on $G$. A key is a pair $M=(A,B)$ of matrices over $R_q$, with $a$ and $b$ rows and $m$ columns. The blinder $`r\in R_q^{\,m}`$ and the dither $`\omega\in R_q^{\,b}`$ are random, and independent of each other and of $M$. Put

```math
F_M(r,\omega)=(Ar,\;Br-\omega),
```

and let $P_M$ be its distribution for a fixed $M$. A distribution of keys is *pairwise uniform* if $(A(r-r'),B(r-r'))$ is uniform on $G$ for all $r\ne r'$ in the support of the blinder.

**Lemma C1 (leftover hashing with a dither).**

- (a) If the keys are pairwise uniform, then $`\mathbb{E}_M\,\chi^2(P_M\parallel U_G)\le\gamma`$, where $`\gamma=|G|\,\mathrm{cp}(r)\,\mathrm{cp}(\omega)`$. So for each $\tau>0$, all but a fraction $\gamma/\tau$ of keys have $\chi^2(P_M\parallel U_G)\le\tau$.
- (b) Fix such a key. For every shift $s\in G$, the distribution $P$ of $s+F_M(r,\omega)$ has $\chi^2(P\parallel U_G)\le\tau$, $\mathrm{KL}(P\parallel U_G)\le\tau$, $H^2(P,U_G)\le\mathrm{KL}/2\le\tau/2$ and $\mathrm{SD}(P,U_G)\le\sqrt{\tau}/2$. The bounds on $H^2$ and $\mathrm{SD}$ also hold between the images of $P$ and $U_G$ under any fixed map, such as rounding.
- (c) Uniform keys are pairwise uniform if, for all $r\ne r'$ in the support, some coordinate of $r-r'$ is a unit of $R_q$. For $`R_q=\mathbb{Z}_q`$ with $q$ prime, this always holds.

Here $M$ is only the columns that meet the blinder. The input meets the other columns, and enters as the shift $s$. So (b) holds for every input, even one that is chosen after the key.

*Proof.* (a) Independent copies $(r,\omega)$ and $(r',\omega')$ collide under $F_M$ iff $(A(r-r'),B(r-r'))=(0,\omega-\omega')$. For fixed $r\ne r'$, $\omega$ and $\omega'$, this has probability $1/|G|$ over $M$. For $r=r'$, it holds iff $\omega=\omega'$. So $`\mathbb{E}_M\sum_vP_M(v)^2\le 1/|G|+\mathrm{cp}(r)\,\mathrm{cp}(\omega)`$. Now $\chi^2(P_M\parallel U_G)=|G|\sum_vP_M(v)^2-1$. This is nonnegative, so Markov's inequality applies.

(b) A shift permutes $G$ and fixes $U=U_G$, so it leaves $\chi^2$ unchanged. By Jensen's inequality, $`\mathrm{KL}=\mathbb{E}_P\ln(P/U)\le\ln(1+\chi^2)\le\chi^2`$ and $`\ln\mathrm{BC}=\ln\mathbb{E}_P\sqrt{U/P}\ge-\mathrm{KL}/2`$. Hence $1-\mathrm{BC}\le-\ln\mathrm{BC}\le\mathrm{KL}/2$. By Cauchy–Schwarz, $`2\,\mathrm{SD}=\mathbb{E}_U|P/U-1|\le\sqrt{\chi^2}`$. Merging points does not raise $\mathrm{SD}$, by the triangle inequality, and does not lower $\mathrm{BC}$, by Cauchy–Schwarz.

(c) Fix all columns of $M$ but the one that meets the unit $u$. That column is uniform on $G$, and multiplication by $u$ permutes $G$. ∎

**The values for our lattice digest.** [That digest](lattice-digest-link.md) has two stages, and Lemma Hide on its page applies Lemma C1 to each. The ring is $`R_q=\mathbb{Z}_q[X]/(X^f+1)`$, with $q=2^{63}+99$ and $f\ge 256$, and the condition of (c) is proved there. In both stages $a=\kappa$, and the dither has 46 bits per coefficient. Here we count the bad keys, and [a script](../../code/recursion/sampling-folding-encoding-lemmas/bad_keys.py) repeats the arithmetic.

The first stage cuts the input into pieces, called *columns* there, which all share one key. A piece has $b=l'$ dithered outputs, and its blinder consists of $\mathit{bl}$ ring elements with uniform 16-bit coefficients. Lemma Hide assumes that $(\kappa+l')f\le 2^{50}$ and $`16\,\mathit{bl}\,f\ge(63\kappa+17l')f+512`$. So

```math
\gamma\le 2^{-512}(1+99\cdot 2^{-63})^{(\kappa+l')f}<1.02\cdot 2^{-512}.
```

The second stage takes the pieces in groups of $\varphi$, and compresses the upper halves of their undithered outputs under another key. In the first group it also takes in a little more private input, which must be hidden too, and has $b=m'\le 15$ further dithered outputs. Those upper halves serve as the blinder. The lower half of a coefficient takes at most $2^{31}+2^{15}$ values, so once the first stage's outputs are replaced by uniform ones, the upper halves have $\mathrm{cp}(r)\le(2^{-32}(1+2^{-15}))^{\varphi\kappa f}$. Lemma Hide assumes that the first group is full, and that $\sigma=32\varphi\kappa-63\kappa-17m'$ is at least 3. We have

```math
\gamma\le 2^{-\sigma f}(1+2^{-15})^{\varphi\kappa f}(1+99\cdot 2^{-63})^{(\kappa+m')f}\le 2^{-(\sigma-0.75\,\varphi\kappa/2^{14})f}.
```

This is below $2^{-2.2f}\le 2^{-563}$. For $\varphi\kappa\le 2^{14}$, use $\sigma\ge 3$. For larger $\varphi\kappa$, use $\sigma\ge\varphi\kappa/2-255$, which holds because a positive $\sigma$ forces $\varphi\ge 2$. With $\tau=2^{-256}$, the two fractions of bad keys add up to less than $2^{-255}$.

### The digest with its proof

A witness-indistinguishable proof hides which witness of a statement was used. That seems too little here, since two inputs give different digests, and so different statements. But if the digest hides statistically, then nearly every digest of one input is also a digest of the other, under other randomness. So imagine drawing the digest first, and afterward the randomness that explains it. Now both sides prove the same statement, with different witnesses. The second draw need not be efficient, because we assume indistinguishability against unlimited computation.

Fix a key. A party gets a public part $x$ and a private input $y$, such as the proofs to be merged, from a set of inputs that are *admissible* for $x$. It draws randomness $\rho$, and computes the digest $D=\mathrm{Com}(y;\rho)$, a value $h=\mathrm{Dg}(D)$ for a fixed function $\mathrm{Dg}$, and a witness $w=w(x,y,\rho)$. It runs a prover on the statement $(x,h)$ and the witness $w$, with fresh randomness independent of $\rho$. The result is a proof $\pi$, where a refusal counts as one more value of $\pi$. The party outputs the *object* $\mathrm{Obj}(x,y)=(x,D,\pi)$. There are three hypotheses.

- **(V)** *The witness is valid.* For every admissible $y$ and every $\rho$, $w(x,y,\rho)$ is a witness for $(x,\mathrm{Dg}(D))$.
- **(H)** *The digest hides.* There is a distribution $`U_x^{*}`$ such that, for every admissible $y$, the distribution of $\mathrm{Com}(y)$ is within statistical distance $\delta$ and squared Hellinger distance $\alpha$ of $`U_x^{*}`$.
- **(WI)** *The proofs are witness indistinguishable.* Let an unbounded attacker adaptively name up to $Q$ statements, each with two witnesses $w_0,w_1$, and get proofs made from $`w_{\beta}`$. Its views for $\beta=0$ and $\beta=1$ are within statistical distance $\varepsilon_Q$.

**Theorem C2 (objects with equal public parts).** Assume (V), (H) and (WI).

- (a) For all $x$, and all $y_0,y_1$ admissible for $x$, we have $\mathrm{SD}(\mathrm{Obj}(x,y_0),\mathrm{Obj}(x,y_1))\le 2\delta+\varepsilon_1$.
- (b) Let an unbounded attacker adaptively name up to $Q$ such triples $(x,y_0,y_1)$ and get $`\mathrm{Obj}(x,y_{\beta})`$, each with fresh randomness. Its views for $\beta=0$ and $\beta=1$ are within statistical distance $2\sqrt{2Q\alpha}+4Q\alpha+\varepsilon_Q$.

*Proof.* Draw an object in this order: $D$, then $\rho$ from its distribution given $\mathrm{Com}(y;\rho)=D$, then $\pi$.

(a) The distributions of $\mathrm{Com}(y_0)$ and $\mathrm{Com}(y_1)$ are within $2\delta$, so they can be coupled to give the same $D$ except with probability $2\delta$. Given that $D$ and any $\rho_0,\rho_1$ drawn as above, both sides hold witnesses for $(x,\mathrm{Dg}(D))$, by (V). By (WI), the proofs can be coupled to agree except with probability $\varepsilon_1$.

(b) In a given call, let $`S_{\beta}`$ be the support of $`\mathrm{Com}(y_{\beta})`$. Game $\beta'$ is like game $\beta$, but each call draws $D$ from $`U_x^{*}`$, and halts the game if $`D\notin S_{\beta}`$. Given any history, the draws of $D$ in the two games have $\mathrm{BC}\ge 1-\alpha$, only points of $`S_{\beta}`$ contribute to this sum, and all other steps have the same conditional distribution. Summing out the steps from last to first gives $\mathrm{BC}\ge(1-\alpha)^Q\ge 1-Q\alpha$ for whole runs. Since

```math
2\,\mathrm{SD}=\sum|\sqrt{P}-\sqrt{U}|\,(\sqrt{P}+\sqrt{U})\le 2\sqrt{(1-\mathrm{BC})(1+\mathrm{BC})},
```

the two games are within $\sqrt{2Q\alpha}$.

Game $\beta''$ halts whenever $D\notin S_0\cap S_1$. By Cauchy–Schwarz $`1-\alpha\le\sqrt{U_x^{*}(S_{1-\beta})}`$, so a draw misses $`S_{1-\beta}`$ with probability at most $2\alpha$. Thus games $\beta'$ and $\beta''$ are within $2Q\alpha$.

Finally, one attacker against (WI) runs both games $0''$ and $1''$. It draws $D$, halts or draws $\rho_0$ and $\rho_1$, and names $(x,\mathrm{Dg}(D))$ with the two witnesses that (V) gives. Add the five distances. ∎

**A sketch of the application.** For [our lattice digest](lattice-digest-link.md), $x$ is fixed by the keys, the circuit, the proof's public values and its *rank*, which bounds the depth of the merges below it. So only objects of one rank are compared. With truly uniform keys, and true, fresh randomness for blinders and dither, Lemma Hide gives (H) for all but a fraction $2^{-255}$ of keys. For an input in $T$ pieces, $\alpha=(T+1)2^{-256}$ and $\delta=\sqrt{2\alpha}$. So by (b), the digests add $`2\sqrt{Q(2T+2)}\,2^{-128}+4Q\alpha`$ to the error of the proofs.

The other two hypotheses come from that page. Its Lemma C, whose proof is a sketch, gives (V), assuming that the circuit expresses the verifier (Assumption (rows) there). Its Theorem Z and Corollary W give (WI) for a prover with true randomness, on tables that are valid for all values of their masks, under its assumptions on which masks the constraints read, (Z) and (Z′), and on the prover's program, (C).

## D. Randomized encodings of degree 2

With a random bit $\rho$, the pair $`(a+\rho,\;b+\rho)`$ reveals $a+b$ and nothing else about the bits $a$ and $b$. It is a *randomized encoding* of their sum. Ishai and Kushilevitz (2000) showed that an encoding can be far simpler than its function: every function has one of degree 3, counting the input and the random bits together. Degree 2 would be better still. If several parties hold additive shares of all those bits, then a quadratic map splits into terms that involve at most two parties each. The section on replicated keys puts that to use.

With perfect privacy, Ishai and Kushilevitz found that degree 2 reaches only very special functions. They left open what happens if privacy is statistical, and [Applebaum et al.](https://eprint.iacr.org/2017/036) restate this as their Question 5.5. Does every finite function have encodings of degree 2 that always decode correctly, with negligible privacy error, and with length and randomness polynomial in the security parameter? They point out that the function $xyz+m$ on four bits would settle all the others, and that the question was open for it even at error $1/3$. They also show what a positive answer gives: by their Theorem 5.6, a collision-resistant hash in $\mathrm{NC}^1$ then yields a statistically hiding commitment of degree 2.

The answer is yes. Theorem D2 encodes $xyz+m$ with privacy error $2^{-s}$, using $O(s^2)$ output bits and random bits, and Corollary D4(b) extends this to every fixed function. We call an encoding of $xyz+m$ a *gadget*. If the decoder may give up with probability $2^{-s}$, then Theorem D3 has a gadget of only $O(s)$ bits.

**Definitions.** All arithmetic is in characteristic 2, and $\mathrm{SD}$ is statistical distance. Let $\hat{f}(x;\rho)$ be a map on bit strings, with $\rho$ uniform. It is a *never-wrong encoding* of $f$, with *failure* $\gamma$ and *privacy error* $\varepsilon$, if there are a decoder and a simulator such that, for every $x$,

- $\mathrm{Dec}(\hat{f}(x;\rho))$ is $f(x)$ or $\bot$ for all $\rho$, and is $\bot$ with probability at most $\gamma$;
- $\mathrm{SD}(\hat{f}(x;\rho),\mathrm{Sim}(f(x)))\le\varepsilon$.

It is *perfectly correct* if $\gamma=0$, which is Definition 5.4 of Applebaum et al., and *perfect* if also $\varepsilon=0$. Its *degree* is the largest total degree over $`\mathbb{F}_2`$ of an output bit, in $x$ and $\rho$ jointly. The random bits are for one use: the results say nothing about two inputs encoded with equal or related $\rho$.

With independent randomness, encodings can be concatenated. They can also be composed: an encoding of the function $(x,\rho)\mapsto\hat{f}(x;\rho)$ is an encoding of $f$. In both cases the privacy errors add, as Section 2 of [Applebaum's primer](https://eprint.iacr.org/2017/385) explains. If the decoder outputs $\bot$ as soon as one part does, then the failures add too, and the result is never wrong.

For vectors $p,q$ of length 2, put $\det(p,q)=p_1q_2+p_2q_1$. Other letters are local to each section below.

### A perfectly correct gadget

Suppose that we want to reveal $tyz+m$. We can publish $d=ty+b$, for a random bit $b$. Then $ty=b+d$, so the answer is one of two quadratic expressions: $k=bz+m$ if $d=0$, and $P=(b+1)z+m$ if $d=1$. Showing both would give away $z$. We need a *lock* that releases only the one that $d$ selects.

If $d$ were affine, we could output $k+d\rho$ and $P+(d+1)\rho'$, with fresh bits $\rho,\rho'$. But $d$ is quadratic, so those have degree 3. The way out is that $d$ is the determinant of a matrix with affine entries,

```math
M=\begin{pmatrix}1&y\\t&b\end{pmatrix}.
```

We keep $M$ secret, and apply it to random vectors. That has degree 2, and what it reveals depends on $d$.

- To release $k$, we output $(0,k)+M\sigma$. If $M$ is invertible, then $M\sigma$ is uniform and hides $k$. If $M$ is singular, then $M\sigma$ is a multiple of $(1,t)$, and anyone who knows $t$ can read $k$.
- To release $P$, we output $P+\det(h,r)$, together with $Mh$ and $Mr$. If $M$ is invertible, then its determinant is 1, so the pad equals $\det(Mh,Mr)$ and anyone can remove it. If $M$ is singular, then it loses one bit of each vector, and those bits keep the pad secret unless $Mh=Mr=0$. We add $n$ such pads to make that exception rare.

There is one flaw: when $d=0$, the lock shows $t$. So we never put the real $x$ in it. We split $x$ into $\tau$ random shares $t_i$, and give each its own lock. Each share leaks with probability $1/2$, and the leaked shares say nothing about $x$ unless all of them leak.

Formally, the lock $L_n(t,b,y,P,k)$ takes five bits, and draws uniform vectors $`h_1,r_1,\ldots,h_n,r_n,\sigma\in\mathbb{F}_2^2`$. With $M$ as above, it outputs the $4n+5$ bits

```math
d=ty+b,\qquad e=t(y+b+1),\qquad(Mh_j,Mr_j)_{j\le n},\qquad A=P+\sum_{j\le n}\det(h_j,r_j),\qquad g=(0,k)+M\sigma.
```

The bit $e$ hands $t$ to the decoder when $d=0$. The degree is 2 whenever $t,b,y$ are affine and $P,k$ are quadratic.

**Lemma D1 (the lock).** Fix $t,b,y,P,k$.

- (a) If $d=1$, then $e=0$, the vectors $Mh_j,Mr_j,g$ are uniform and independent, and $A=P+\sum_j\det(Mh_j,Mr_j)$.
- (b) If $d=0$, then $e=t$, $Mh_j=(w_j,tw_j)$, $`Mr_j=(w'_j,tw'_j)`$ and $g=(u,k+tu)$, where $`w,w'\in\mathbb{F}_2^n`$ and the bit $u$ are uniform and independent. Given $(w,w',u)$ with $(w,w')\ne 0$, the bit $A$ is uniform.

*Proof.* On bits, $t(d+1)=ty+tb+t=e$. For (a), $M$ is a bijection and $\det(Mp,Mq)=\det M\cdot\det(p,q)$.

For (b), we have $b=ty$, so $Mp=(p_1+yp_2)(1,t)$. Put $`w_j=h_{j1}+yh_{j2}`$, $`w'_j=r_{j1}+yr_{j2}`$ and $u=\sigma_1+y\sigma_2$. The bits $`w_j,h_{j2},w'_j,r_{j2},u`$ are uniform and independent, and $`\det(h_j,r_j)=w_jr_{j2}+w'_jh_{j2}`$, because the two terms $`yh_{j2}r_{j2}`$ cancel. For $(w,w')\ne 0$, the sum over $j$ is a nonzero linear form in bits that appear nowhere else. ∎

**The first gadget** encodes $f(x,y,z,m)=xyz+m$ on bits. Draw bits $`t_1,\ldots,t_{\tau}`$ uniform with sum $x$, bits $`m_1,\ldots,m_{\tau}`$ uniform with sum $m$, and uniform bits $`b_1,\ldots,b_{\tau}`$. Output $\tau$ *copies* of the lock, with independent randomness:

```math
L_n\big(t_i,\;b_i,\;y,\;(b_i+1)z+m_i,\;b_iz+m_i\big),\qquad i=1,\ldots,\tau.
```

From copy $i$, the decoder reads $v_i=A+\sum_j\det(Mh_j,Mr_j)$ if $d_i=1$, and $v_i=g_2+eg_1$ if $d_i=0$. It outputs $\sum_iv_i$.

**Theorem D2 (perfectly correct gadget).** For all $\tau,n\ge 1$, the first gadget has degree 2, is perfectly correct, and has privacy error at most $2^{-\tau}+\tau 4^{-n}/2$. It has $\tau(4n+5)$ output bits and $\tau(4n+5)-2$ random bits. All of this still holds when $x,y,z$ are replaced by affine forms and $m$ by a quadratic polynomial.

*Proof.* *Degree.* Take $t_i$ and $m_i$ for $`i<\tau`$ as random bits. Then $`t_{\tau}=x+\sum_{i<\tau}t_i`$ is affine, and $`m_{\tau}`$ is at most quadratic.

*Correctness.* If $d_i=1$, then $b_i+1=t_iy$, and $v_i=P$ by Lemma D1(a). If $d_i=0$, then $b_i=t_iy$, and $v_i=k$ by Lemma D1(b). Either way $v_i=t_iyz+m_i$, and these bits sum to $xyz+m$.

*Privacy.* Given the $t_i$, the $v_i$ are uniform with sum $f$, because of the $m_i$. The $d_i$ are uniform and independent of them, because of the $b_i$. So the vectors $(t_i)$, $(v_i)$ and $(d_i)$ are independent. The simulator draws $(d_i)$ uniform, $(v_i)$ uniform with the given sum, and $(t_i)$ uniform with no condition on its sum. It writes copy $i$ as in Lemma D1(a) with $P=v_i$, or as in Lemma D1(b) with $k=v_i$ and $A$ uniform.

Call an output *bad* if all $d_i$ are 0, or if some copy has $d_i=0$ and all its $Mh_j,Mr_j$ equal to zero. Fix a pattern $(d_i)\ne 0$. The shares $t_i$ with $d_i=0$ are a proper subset of an additive sharing, so they are uniform, and by Lemma D1(a) the other shares do not affect the output. With Lemma D1(b), every output that is not bad has the same probability in both experiments. The distance is therefore at most $\Pr[\text{bad}]\le 2^{-\tau}+\tau\cdot\frac{1}{2}\cdot 4^{-n}$. ∎

For error $2^{-s}$, both $\tau$ and $n$ grow linearly in $s$. The gadget has 3,977 bits at $s=40$ ($\tau=41$, $n=23$), and 35,733 at $s=128$ ($\tau=129$, $n=68$).

### A smaller gadget that may fail

The first gadget is large because it asks every copy to deliver its share, and every copy's pad to hold. If the decoder may occasionally give up, we can ask for much less. We keep only the half of the lock that opens when the determinant is 1, and give it a single pad, over a larger field. The copies now carry shares of the answer, in a secret-sharing scheme that tolerates many missing shares and a few failed pads.

A singular matrix may still show $t$. But here $t$ is only a one-time pad for $x$, and the padded bit $u=x+t$ goes inside the lock. A copy may show $t$ or $u$, and never shows both. Now $xyz=tyz+uyz$. When the lock opens, the first term is quadratic, as before. The decoder supplies the second, by multiplying $u$ with a masked copy of $yz$, and a term inside the lock cancels the mask.

Let $`K=\mathbb{F}_{2^k}`$ and $`W=\mathbb{F}_2^{k-1}`$, and read $K$ as $`\mathbb{F}_2\times W`$ through a fixed basis. Let $V,R$ be $`\mathbb{F}_2`$-spaces, and let the sharing $\mathrm{Sh}:V\times R\to W^{\tau}$ be a fixed linear map. A set $S$ of positions is *qualified* if $`\mathrm{Sh}(v;r)_S=0`$ implies $v=0$, so that the shares on $S$ determine $v$. A set $B$ is *private* if $`r\mapsto\mathrm{Sh}(0;r)_B`$ is onto $W^B$, so that the shares on $B$ are uniform for every $v$.

**The second gadget** encodes $f=xyz+m$ for bits $x,y$ and vectors $z,m\in V$. Draw $\zeta,\eta,a'\in R$ and $a\in V$, and put $\hat{z}=\mathrm{Sh}(z;\zeta)$, $\hat{m}=\mathrm{Sh}(m;\eta)$ and $\hat{a}=\mathrm{Sh}(a;a')$. Output $`c=y\,(z,\zeta)+(a,a')\in V\times R`$, once. Each copy $p\le\tau$ draws its own bits $t,\alpha$ and a matrix $H\in K^{2\times 2}$, with rows $H_1,H_2$. It puts

```math
M=\begin{pmatrix}\alpha&t\\y&1\end{pmatrix},\qquad u=x+t,\qquad w=\hat{m}_p+(\alpha+1)\hat{z}_p+u\hat{a}_p,
```

and outputs

```math
\delta=\alpha+ty,\qquad MH,\qquad(u,w)+\det H.
```

Let $v=yH_1+H_2$ be the second row of $MH$. A copy is *live* if $\delta=1$, *leaking* if $\delta=0$ and $v=0$, and otherwise *dead*. The decoder computes $\hat{c}=\mathrm{Sh}(c)$. From each live copy it removes the pad $\det(MH)$, and takes $`w+u\hat{c}_p`$ as share $p$. If the live set is qualified, it outputs the element of $V$ that these shares determine, and otherwise $\bot$.

**Theorem D3 (never-wrong gadget).**

- (a) The second gadget has degree 2, also when $x,y,z$ are affine and $m$ is quadratic. It is never wrong, and has $\tau(5k+1)+\dim V+\dim R$ output bits. For every input, the copies are independently live with probability $1/2$ and leaking with probability $\beta=1/(2|K|^2)$. The failure is the probability that the live set is not qualified. The privacy error is at most the probability that the leaking set is not private.
- (b) For all integers $s,s',L\ge 1$, there is an instance with $\dim V=L$, privacy error $2^{-s}$, failure $2^{-s'}$ and $O(s+s'+L)$ output bits.
- (c) For $L\le 7$, an explicit instance has 3,268 bits at $s=128$ and $s'=40$.

At the same privacy error, the first gadget takes about eleven times as many bits as (c), and carries a single bit.

*Proof.* (a) Since $\mathrm{Sh}$ is linear and $\det$ is bilinear, every output bit is a sum of bits of $\hat{m}$ and of products of two affine terms. Fix the input, and put $\eta'=\eta+xy\zeta$ and $\hat{f}=\mathrm{Sh}(f;\eta')=\hat{m}+xy\hat{z}$. The map $(\zeta,\eta,a,a')\mapsto(\zeta,\eta',c)$ is a bijection, and so is $(\alpha,t,H_1,H_2)\mapsto(\delta,t,H_1,v)$ in each copy. The new variables are therefore uniform and independent, which gives the probabilities of the three kinds of copy. Since $\hat{c}=y\hat{z}+\hat{a}$, $\alpha=\delta+ty$ and $t+u=x$,

```math
w+u\hat{c}_p=\hat{m}_p+(\alpha+1+uy)\hat{z}_p=\hat{f}_p+(\delta+1)\hat{z}_p.
```

*Live copies.* Here $\det M=\delta=1$, so $\det(MH)=\det H$, and the decoder always reads $`\hat{f}_p`$. Hence it is never wrong, and it fails exactly when the live set is not qualified. Given $t$ the matrix $MH$ is uniform, and $t$ makes $u$ uniform. So the copy is $`(1,\;H',\;(u,\hat{f}_p+u\hat{c}_p)+\det H')`$, with $(u,H')$ uniform.

*Dead copies.* If $\delta=0$, then $\alpha=ty$, so the rows of $MH$ are $tv$ and $v$. Adding $yH_1$ to the second row of $H$ shows that $\det H=\det(H_1,v)$. For $v\ne 0$ this is a nonzero $K$-linear form in $H_1$, which appears nowhere else. So the copy is $(0,(tv;v),U)$, with $U$ uniform.

*Leaking copies.* Here the pad is 0, so $(u,w)$ is in the clear. Suppose that the leaking set $B$ is private. By now $\zeta$ occurs only in the values $`w=\hat{f}_p+\hat{z}_p+u\hat{c}_p`$ with $p\in B$, and $`\hat{z}_B`$ is uniform. So these values are uniform given all other variables. Since $MH=0$, the bit $t$ shows only in $u$, and makes it uniform. So this copy too is $(0,(tv;v),U)$, with $U$ uniform.

The simulator draws $\eta'$, $c$ and all $\delta$ uniformly, computes $\hat{f}$ from $f$, and writes each copy as found above. The set $B$ can be read from the output, and has the same distribution in both experiments. Given a private $B$, the two distributions agree.

(b) Take $k=2$, so that $`W=\mathbb{F}_2`$, $\beta=1/32$ and a copy has 11 bits. Take $\tau=\lceil 2.7(L+s+s'+5)\rceil$ and $r=\dim R=\lceil\tau\log_2(33/32)\rceil+s+2$, and draw $\mathrm{Sh}$ as a uniform $\tau\times(L+r)$ matrix. A set $B$ fails to be private only if a nonzero combination of its rows vanishes on $R$, which has probability at most $2^{|B|-r}$. The mean of this over $B$ is $(33/32)^{\tau}2^{-r}\le 2^{-s-2}$.

A set $S$ fails to be qualified only if its rows all vanish on some nonzero vector, which has probability at most $2^{L+r-|S|}$. The mean over $S$ is $2^{L+r}(3/4)^{\tau}\le 2^{-s'-2}$, because $2.7(\log_2(4/3)-\log_2(33/32))>1$. By Markov's inequality, at least half of all matrices meet both bounds, $2^{-s}$ and $2^{-s'}$.

(c) Take $k=8$, $\tau=78$, $`V=W=\mathbb{F}_{128}`$ and $R=W^9$. Let $\mathrm{Sh}(v;r)$ be Shamir's sharing, the values of $`v+\sum_{j=1}^9r_jX^j`$ at 78 distinct nonzero points. Sets of at most 9 positions are private, and sets of at least 10 are qualified. The privacy error is at most $`\binom{78}{10}2^{-170}<2^{-129}`$, the failure is $`2^{-78}\sum_{j\le 9}\binom{78}{j}<2^{-40}`$, and the size is $78\cdot 41+70$ bits. ∎

The matrix in (b) is fixed once, before any input. The proof shows that good ones are common, but gives no way to test a given one. The matrix can be drawn instead. If it is uniform and published, then the means in the proof bound the two errors by $2^{-s-2}$ and $2^{-s'-2}$, over the matrix and the random bits together, even for inputs chosen after it. A party who may pick among $N$ drawn matrices multiplies these by at most $N$.

Packing several values into the sharing of (c) gives explicit instances for every $L$. Read $W$ as a field, and take $V=W^{\ell}$ with $\ell=\lceil L/(k-1)\rceil$, padding with zeros, and $R=W^r$. The shares are the values, at $`\tau<2^{k-1}`$ distinct nonzero points, of the polynomial whose $\ell$ low coefficients are the secret and whose next $r$ are random. Sets of at most $r$ positions are private, and sets of at least $\ell+r$ are qualified. Let $k$ be least with $2^{k-1}>4(L+s)+6s'$, and put $r=\lceil s/k\rceil$ and $\tau=\max(4(\ell+r),6s')$. Then the privacy error is at most $(\tau\beta)^{r+1}\le 2^{-k(r+1)}\le 2^{-s}$, and by Hoeffding's inequality the failure is at most $e^{-\tau/8}\le 2^{-s'}$. The size is $O(L+s+s'\log(L+s+s'))$, and at that size these gadgets can replace those of (b) in Corollary D4(a) and Proposition D6. At $L=128$, $s=199$ and $s'=47$, exact counts as in (c) allow $k=9$, $\tau=148$, $\ell=16$ and $r=13$, which we compute to take 7,040 bits, against 11,639 for (b).

### Branching programs

A deterministic branching program has inner nodes $0,\ldots,l-1$, an accepting sink $l$ and a rejecting sink. A walk starts at node 0. Node $j$ tests an affine form $x_j$ of the input $p$, and moves to $j_0$ or $j_1$ as $x_j$ is 0 or 1. Each of these is a sink or a larger node. The program computes $g(p)=1$ if the walk ends at $l$, and 0 otherwise.

[Ishai and Kushilevitz](https://doi.org/10.1007/3-540-45465-9_22) (2002) write $g(p)$ as the determinant of a matrix with affine entries, and hide everything else about that matrix by multiplying it on both sides by random triangular ones. The product has degree 3, but only in its last column. There the cubic part is one term $xyz$ for each node, with $z$ a vector, and we hand these terms to the gadgets.

**Corollary D4 (branching programs).**

- (a) Such a $g$ has a never-wrong encoding $\hat{g}(p;\rho)$ of degree 2 that uses one gadget of Theorem D3 per inner node. Its failure is at most $l2^{-s'}$, its privacy error is at most $l2^{-s}$, and its size is $O(l^2+l(s+s'))$.
- (b) It has a perfectly correct encoding of degree 2 with privacy error $2^{-s}$, whose size and number of random bits are $O(l^2(s+\log_2l)^2)$. So every function on bit strings of fixed length has a perfectly correct encoding of degree 2, for every positive privacy error.

*Proof.* *The determinant.* Let $A$ be the adjacency matrix, on the nodes $0,\ldots,l$, of the edges that $p$ chooses, leaving out those into the rejecting sink. It is strictly upper triangular, and its entries are affine in $p$. Let $N$ be $I+A$ without row $l$ and column 0. Since $\det(I+A)=1$, the cofactor formula gives

```math
\det N=((I+A)^{-1})_{0,l}=\sum_i(A^i)_{0,l}=g(p).
```

*Hiding the rest.* Let $\mathcal{H}$ be the set of matrices with rows $0,\ldots,l-1$ and columns $1,\ldots,l$ in which each row $j\ge 1$ has 1 in column $j$ and 0 before it. Then $N\in\mathcal{H}$. Let $R_1$ be uniform in the group of upper triangular matrices with unit diagonal. Let $R_2$ be uniform in the subgroup of those that differ from the identity only in the last column. Multiplying by $R_1$ on the left adds later rows to earlier ones, and multiplying by $R_2$ on the right adds earlier columns to column $l$. So both groups act on $\mathcal{H}$ and keep the determinant.

For $j=1,\ldots,l-1$ in turn, row $j$ can clear column $j$ above it without changing earlier columns. These columns can then clear column $l$ below row 0. One free entry is left, and it equals the determinant. So the orbits are the two level sets of $\det$. The product $R_1NR_2$ is uniform on the orbit of $N$, and is thus a perfect encoding of $g$.

*The cubic terms.* Columns $1,\ldots,l-1$ of $R_1NR_2$ are those of $R_1N$, and are quadratic. The last is $R_1Nr$, where $`r=(r_1,\ldots,r_{l-1},1)`$ is the last column of $R_2$. With $r_0=0$, $r_l=1$ and $r=0$ at the rejecting sink, we have $`(Nr)_j=x_jy_j+r_j+r_{j_0}`$, where $`y_j=r_{j_0}+r_{j_1}`$. Let $`z_j\in\mathbb{F}_2^l`$ be column $j$ of $R_1$. Then the last column is $\sum_jx_jy_jz_j+Q$, with $Q$ quadratic. For fresh uniform $`m_j\in\mathbb{F}_2^l`$, the vectors $x_jy_jz_j+m_j$ and $Q+\sum_jm_j$ are uniform with that sum, so they encode it perfectly.

For (a), encode each $x_jy_jz_j+m_j$ by Theorem D3(b), with $L=l$ and fresh randomness, and compose. For (b), encode each of their $l^2$ bits by Theorem D2, with $\tau=s+\lceil\log_2l^2\rceil+1$ and the least $n$ with $2n\ge s+\log_2(l^2\tau)$. For the last sentence, a decision tree is a branching program, so we can encode each output bit and concatenate. ∎

For a fixed function, (b) is $O(s^2)$, which answers Question 5.5. The constant depends on the function, and a decision tree may be exponentially large in the length of the input.

### Replicated keys

As an application, suppose that a group shares a secret $p$, and wants to reveal $g(p)$ when enough members approve. Each member should answer once, without talking to the others. Write $p$ as a sum of pieces, each held by most of the members. In a group of three, each pair holds one piece. Nobody holds all three pieces, but any two have a holder in common, so every term of a quadratic map can be computed by someone.

The next lemma turns those terms into Shamir shares of their sum, and adds a sharing of zero to hide everything else. It follows the share conversion and zero-sharing of [Cramer, Damgård and Ishai](https://doi.org/10.1007/978-3-540-30576-7_19) (2005).

Let $t\ge 1$ and $n\ge 2t+1$. Let $E$ be a finite field of characteristic 2 with more than $n$ elements, and name the $n$ members by distinct nonzero elements. Let $T$ range over the $\binom{n}{t}$ sets of $n-t$ members, and let $f_T$ be the polynomial of degree $t$ that is 1 at 0 and vanishes at the members outside $T$. The members of $T$ hold a string $a_T$ and elements $`r_{T1},\ldots,r_{Tt}\in E`$. For any $E$-valued functions $`g_{TT'}`$, put $`o=\sum_{T,T'}g_{TT'}(a_T,a_{T'})`$ and

```math
P=\sum_{T,T'}f_Tf_{T'}\,g_{TT'}(a_T,a_{T'})+\sum_Tf_T\sum_{j=1}^tr_{Tj}X^j.
```

**Lemma D5 (shares of a quadratic map).**

- (a) We have $\deg P\le 2t$ and $P(0)=o$. Member $i$ can compute $P(i)$ from the values of the sets that contain $i$.
- (b) Let $C$ be a set of at most $t$ members. Fix all $a_T$, and the $`r_{Tj}`$ with $T$ meeting $C$, and let the other $`r_{Tj}`$ be uniform. Then the values of $P$ on $`C\cup\{0\}`$ are fixed, and $P$ is uniform among the polynomials of degree at most $2t$ with those values. So its values at any $2t-|C|$ members outside $C$ are uniform, and together with $o$ and the values on $C$ they determine the rest.

*Proof.* (a) A term with $i\notin T$ or $i\notin T'$ vanishes at $i$.

(b) Put $`V_C=\prod_{c\in C}(X-c)`$. The sets $T$ that miss $C$ are the complements of $C\cup D$, with $D$ outside $C$ and $|D|=t-|C|$, and then $f_T$ is a nonzero multiple of $`V_C\prod_{e\in D}(X-e)`$. Fix $t-|C|+1$ members outside $C$. As $D$ omits each of them in turn, the last product runs over a Lagrange basis of the polynomials of degree at most $t-|C|$. So the $f_TX^j$ span $XV_C$ times all polynomials of degree at most $2t-|C|-1$. These are all the polynomials of degree at most $2t$ that vanish on $`C\cup\{0\}`$, and a uniform combination is uniform on the span. ∎

**The protocol, with ideal tapes.** Each $T$ has a *tape*, a function from positions to bits, which all honest members of $T$ hold alike. A static coalition $C$, with $|C|\le t$, fixes the tapes of the sets that meet it. It does so at the start, without seeing the other tapes, which are uniform. The secret is $p=\sum_Tp_T$, where $p_T$ is read at fixed positions of the tape of $T$.

A request is for a *context*, which names a program $g$ of at most $l$ inner nodes. The context selects positions that are neither among the fixed ones nor used by any other context. There each $T$ reads $\rho_T$ and, for each output bit of the encoding $\hat{g}$ of Corollary D4(a), its own $`r_{Tj}`$. Put $a_T=(p_T,\rho_T)$. Since $\hat{g}$ is quadratic, each bit of $\hat{g}(\sum_Ta_T)$ is a sum $o$ of terms in at most two of the $a_T$. A member $i$ who approves the context sends $P(i)$ for each bit, and reads no other member's message.

**Proposition D6 (one answer from each member).**

- (a) In a context, any $2t+1$ correctly computed answers give $g(p)$ or $\bot$, and they give $\bot$ with probability at most $l2^{-s'}$.
- (b) Let the coalition ask honest members for answers adaptively, with repeats, in at most $Q$ contexts. Its view, jointly with $p$, can be simulated within $Ql2^{-s}$ from its tapes and from the value $g(p)$ of each context that more than $2t-|C|$ honest members answered.

*Proof.* Some $T$ misses $C$. So in a new context $\rho=\sum_T\rho_T$ is uniform, given $p$, the coalition's tapes and all other contexts. For (a), interpolate by Lemma D5(a), and decode by Corollary D4(a).

(b) A repeated request gets the same answer. By Lemma D5(b), the first $2t-|C|$ honest answers in a context are uniform. The later ones are determined by these, by the values on $C$, which the simulator computes from the coalition's tapes, and by $\hat{g}(p;\rho)$. So $\rho$ enters the view only through that encoding. Replace it by $\mathrm{Sim}(g(p))$, one context at a time, at a cost of $l2^{-s}$ each. ∎

An output therefore needs at least $t+1$ honest approvals. The answers are not verified, so a wrong one can spoil or shift the output. A coalition of $t+1$ members meets every $T$, and so knows $p$. A failure repeats if the context is asked again, and over $Q$ contexts the bound in (a) becomes $Ql2^{-s'}$. We have no version for circuits in place of branching programs.

Each member holds $\binom{n-1}{t}$ tapes, which is 2 at $n=3$, 70 at $n=9$, $t=4$ and 184,756 at $n=21$, $t=10$. Its work is linear in that number, since the products in $\hat{g}$ can be evaluated on $\sum_Tf_T(i)a_T$. An answer has one element of $E$ for each bit of $\hat{g}$. For $l=128$ and $Q=2^{64}$, a distance of $2^{-128}$ in (b) takes $s=199$, and a failure of $2^{-40}$ per context takes $s'=47$. With the packed gadget above, we compute 909,376 bits for $\hat{g}$, or 227 kB per answer at $n=3$.

**From tapes to keys (a sketch).** The least member of $T$ draws a key $k_T$ and commits to it. It encrypts the key and its opening to each member of $T$, with security against chosen ciphertexts. It signs each ciphertext together with the list of members, $t$, $T$, the commitment and the recipient. A group identifier $\mathrm{gid}$ hashes that list, $t$ and all the commitments. Each holder checks it, and every context names it. The tape is then $F(k_T;\mathrm{gid},T,\cdot)$ for a PRF $F$, at all positions including the fixed ones, and a context's positions are hashed from the context. The bound gains terms for the PRF, the commitment's hiding and binding, collisions, the encryption and the signatures.

The identifier in the tape and the signatures are both needed. Without $\mathrm{gid}$ in the tape, a corrupt member of our protocol could deal one key afresh, and so obtain $g$ at known shifts of $p$. Without the signatures, an outsider could deal every key.

### Lean and tests

[The Lean files](../../lean/recursion/sampling-folding-encoding-lemmas) prove the perfectly correct case, with no further hypotheses. Their definition is Definition 5.4 of Applebaum et al., for polynomials of total degree at most 2, and everything is built from the first gadget.

- Theorem D2 is `first_gadget`, for the encoder and decoder above and a simulator that runs the locks on values of its own. `deg2_encoding_shared` states it for polynomials, and `gadget_128` is the instance with 35,733 bits.
- Corollary D4(b) is `dbp_poly`, with at most $21(l+1)^2(s+1+\lceil\log_2(l+1)^2\rceil)^2$ output and random bits together. For parity branching programs, where a node may have many edges, `bp_poly` gives a size that is cubic in the number of nodes, up to the same logarithms.
- The answer to Question 5.5 is `all_functions_size`: each function has a constant $C$ and, for all $s$, an encoding with error $2^{-s}$ and at most $C(s+1)^2$ bits. That proof splits the function into monomials instead of a decision tree.
- The privacy error cannot be removed: $xyz+m$ has no perfect encoding of degree 2 (`no_perfect`).

The definition bounds sizes and no running times. For a fixed function, `all_functions_uniform` shows that only the gadgets depend on $s$: the encoder, the decoder and the simulator are those of the first gadget, joined to finite maps that are chosen once. So all three are efficient in $s$. For branching programs, Lean does not bound the decoder's work in $l$. In the proof of Corollary D4 it adds vectors and takes a determinant.

Lean draws two more consequences. The encoding can be chosen so that each output bit reads at most three bits (`all_local3`, with no bound on size). And every finite multiparty functionality has a multiparty encoding of degree 2, in the sense of [Applebaum, Ishai, Karni and Patra](https://eprint.iacr.org/2022/813), that is private against every coalition, with error $2^{-s}$ and size $O(s^2)$ (`mpre_all`).

That notion concerns parties who follow the protocol. It is due to [Applebaum, Brakerski and Tsabary](https://eprint.iacr.org/2018/894), who reach an honest majority and ask whether degree 2 goes beyond it (Question 1.5 in the 2022 paper). The 2022 paper reaches up to two thirds of the parties, with perfect privacy. We reach all coalitions, with statistical privacy only, by a step from encodings of degree 2 that was known, as [Halevi et al.](https://eprint.iacr.org/2023/870) note. By Corollary 2.4 of the 2022 paper, which its authors state also for statistical errors, every finite functionality then has a three-round protocol from ideal two-round oblivious transfer, with statistical privacy against every passive coalition. That paper lets each party preprocess its input and Lean's definition does not, so `no_perfect_mpre`, which rules out error 0 for $xyz+m$, is no barrier to perfect privacy in its sense.

Theorem D3, Corollary D4(a), Lemma D5 and Proposition D6 are argued on paper, and so are the packed instances. [A script](../../code/recursion/sampling-folding-encoding-lemmas/gadgets.py) runs both gadgets on all inputs and random bits at small parameters. It finds degree 2, no wrong output, and exact distances to the simulator of about half the bounds. It also tests the steps of Corollary D4 and Lemma D5(b), and computes the sizes quoted above.

### Related work

The work closest to the first gadget is that of [Bitansky, Erabelli, Garg and Ishai](https://eprint.iacr.org/2025/1442) on additive randomized encodings, in which parties encode their inputs separately and only the sum is seen. They too begin with an encoding that sometimes leaks one input, and their Lemma 4.2 lifts it to full security by splitting that input into shares. We give additive encodings with no decoding error on [another page](../zero-knowledge/additive-randomized-encodings.md).

[Applebaum, Kachlon and Patra](https://eprint.iacr.org/2020/581) build locks of degree 2 whose selector is a public input, including the simple one from which we started. [Applebaum's primer](https://eprint.iacr.org/2017/385) is a good introduction to randomized encodings, and its Theorem 4.1 states the result of degree 3 for branching programs. Our [masks for Shamir shares](../signing/quorum-blind-masks.md) use shared keys in the same spirit as Lemma D5.
