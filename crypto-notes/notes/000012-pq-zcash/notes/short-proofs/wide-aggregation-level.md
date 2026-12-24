# A wide prover that merges hash-based proofs in about 10 ms each

How cheaply can many hash-based proofs be merged into one? The direct way is [recursion](../../07-recursion.md): an aggregator proves that it ran the verifier on each wallet's proof. Most of that circuit is hashing. Our verifier [makes](../../code/short-proofs/wide-aggregation-level/bench.out) about 1,520 *hash calls* for a payment, each one BLAKE3 compression, so a merge of 64 wallet proofs holds nearly 100,000 copies of one small Boolean circuit.

This page exploits the repetition. We start from [our binary-field proof for BLAKE3 circuits](../zero-knowledge/hiding-binary-iop.md), the *base protocol*, and replace its first rounds with ones that check the same gate in 1,024 hash calls at once. We call the result *wide*, and the original *narrow*. The commitment stays as it was, which keeps the new verifier small enough for one wide proof to verify eight others.

In [our prototype](../../code/short-proofs/wide-aggregation-level/), merging takes about 10 ms per transaction on one core, against about 60 ms with tuned narrow proofs. The price is that each *merge proof*, which verifies others on the way to the block, grows from 303 kB to 556 kB. The final proof, which goes in the block, stays at 67 kB. Theorem W bounds the soundness error of every round, and at our parameters each is below $2^{-132}$. For a single proof, this gives knowledge soundness against classical and quantum attackers in the random-oracle model. Through the recursion we assume extraction, as is usual.

## 0. The idea

A hash call is a list of *gates* $ab=c$, where $a$, $b$ and $c$ are XORs of committed bits. Call $ab+c$ the gate's *error*. A sumcheck can prove that a randomly weighted sum of all the errors is zero, but after its first challenge the prover's tables hold 192-bit field elements in place of bits. So it pays to shrink them as far as possible in the first round. A narrow proof puts 64 gates into each entry. A wide proof puts in 1,024, by the following steps.

**Four gates in a byte.** Start with two. Pack bits $(a_0,a_1)$ into the polynomial $\phi(a)=a_0(1+T)+a_1T$, whose values at 0 and 1 are the two bits. Then the values of $\phi(a)\phi(b)+\phi(c)$ are the two errors. Its degree is at most 2, so we can compute it in the field $\mathbb F_8$, whose elements are just such polynomials. One field multiplication has done two ANDs, and a linear map reads out each error. With well-chosen constants, a multiplication in $`\mathbb F_{256}`$ does four.

**256 bytes in a polynomial.** Now take the same gate in 1,024 hash calls. Pack its $a$-bits into 256 bytes, and make those the values of a polynomial $a(Z)$ on $`\mathbb F_{256}`$. Do the same for $b$ and $c$, and the single polynomial $P=ab+c$ holds all 1,024 errors. Packing and interpolation are linear, so a claim about a value of $a(Z)$ is a linear claim about the bits. The prover has nothing new to commit to.

**Reading errors out of a sum.** The catch is that $P$ need not vanish when every gate holds. In the small case, $a=(1,0)$, $b=(0,1)$ and $c=(0,0)$ satisfy both gates, yet give $T+T^2$. Only the readouts vanish. They are linear over $\mathbb F_2$ alone, so the verifier cannot simply apply them to a sum with weights in a large field.

But every readout on $`\mathbb F_{256}`$ is multiplication by a constant followed by the trace, $\mathrm{Tr}(u)=u+u^2+u^4+\dots+u^{128}$, and squaring respects sums in every binary field. So, with that constant multiplied into the bytes, the prover vouches for eight weighted sums of them, with the weights squared $0,1,\dots,7$ times. The verifier squares these sums $7,6,\dots,0$ times. That brings the weights to the same power in all eight, while each byte runs through the eight powers in its trace. Adding the results gives a weighted sum of the errors.

**Cheap weights.** Multiplying a 64-bit word by a 192-bit weight takes three carry-less multiplications. A 64-bit weight takes one, but would miss an error far too often. So we extend each six words of errors by two parity words, in such a way that any error shows in at least three of the eight, and draw the weights of the eight from independent 64-bit keys. An error must now escape three times, and the prover pays $8/6$ multiplications per word in place of 3.

The packing is a reverse multiplication-friendly embedding, as studied by [Cascudo, Cramer, Xing and Yuan](https://eprint.iacr.org/2018/429), and stacking 4 on 256 is their concatenation. In Appendix A of Limbo, [Delpech de Saint Guilhem, Orsini and Tanguy](https://eprint.iacr.org/2021/215) suggest keeping the witness in bits and embedding it only for the check, as we do. Replacing the first rounds by one polynomial is [Gruen](https://eprint.iacr.org/2024/108)'s univariate skip. Over small prime fields, [Wei et al.](https://eprint.iacr.org/2025/719) couple several sumcheck instances in each round, to avoid multiplying in an extension field.

## 1. Why the commitment stays

Our [batch prover for verifier traces](../recursion/verifier-trace-batch-prover.md) uses the same rounds with a commitment made for them, which encodes the bits directly. It commits faster, but its proof has 2.1 MB. Its verifier makes 33,000 hash calls, and it takes weighted sums of the opened bits in a step that the base protocol's circuits cannot express.

Here we keep the base protocol's commitment, which follows Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). It encodes 64-bit words with a Reed–Solomon code, and folds them through a few shrinking *levels*. A *ring switch* turns a claim about bits into a claim about those words. Level 0 has rate 0.61 here, with 100 words in each Merkle leaf.

The verifier is then an ordinary circuit of [9,197 hash calls](../../code/short-proofs/wide-aggregation-level/bench.out), which either kind of proof can run, and soundness needs no new coding lemma. Eight such verifiers fit in one wide proof with room to spare, while the batch prover [could hold](../../code/short-proofs/wide-aggregation-level/estimates.out) at most four of its own. So the upper merges of a large tree add $1/8+1/64+\dots=1/7$ to the number of first merges, rather than $1/3$.

## 2. Specification

We follow Section 3 of the base protocol, and replace steps 1 to 4 of its Section 3.4. Words lie in $`K=\mathbb F_{2^{64}}`$, with basis $1,X,\dots,X^{63}$, and challenges lie in an extension $F$ of size $q=2^{192}$. A table $f$ has the multilinear extension $\widetilde f(r)=\sum_x\mathrm{eq}(r,x)f(x)$, where $\mathrm{eq}(r,x)=\prod_b(1+r_b+x_b)$.

The witness has up to $2^{\mathrm{nb}}$ *blocks* of 256 words, one for each hash call. It is valid if every block satisfies its gates (bits), eight designated words equal the statement (pub), and the *glue* between blocks holds. Glue consists of linear constraints (lin) and products $a_lb_l=c_l$ over $F$ (mul), arranged in $\mathrm{Ln}$ ordinary *lanes* $l$ and one lane of dot products of length 8.

A proof's size parameters are its *shape*. A shape is wide if $k_0=7$, which means that each row of the committed matrix takes two words from every block. Only the first $R=100$ of the 128 rows are committed, and words 200 to 255 of every block are zero. A wide shape does not hide, and it holds a whole number of *tiles* of 2,048 blocks. We read a block's number as $(e,i,d)$, where $`i<4`$ is its place in a byte, $`d<256`$ names the byte, and $e=(n,\mathrm{tile})$ names the set of 1,024 blocks:

| Bits of the block number | 0 | 1 | 2, 3 | 4 to 10 | 11 and up |
|-|-|-|-|-|-|
| Meaning | $n$ | $d\bmod2$ | $i$ | $\lfloor d/2\rfloor$ | tile |

The code's first 256 evaluation points $w_d$ form the subfield $`D=\mathbb F_{256}`$. They are the roots of $s_8(Z)=Z^{256}+Z$, with Lagrange polynomials $\mathcal L_d(Z)=s_8(Z)/(Z+w_d)$. The code's polynomial basis is $\mathrm{ten}(Z)[p]=\prod_bs_b(Z)^{p_b}$, where $s_b$ is monic with the first $2^b$ points as its roots. Four bits are packed as $\phi(a)=\sum_ia_iv_i$ and read out by $`\mathrm{Tr}(\lambda_i\,\cdot)`$, with the constants $v_i,\lambda_i\in D$ of Lemma W1.

### The carry block

BLAKE3's only nonlinear steps are 336 additions of 32-bit words: six in each of four columns, in each of 14 half-rounds. A block commits to their carries, and every sum is then linear in the committed bits.

| Words | Contents |
|-|-|
| 0 to 165, 188, 189 | The 336 carry-out words, two to a word |
| 166, 167 | The tweak (BLAKE3's counter); the length, flags, a constant bit and six selector bits |
| 168 to 179 | The message and the key |
| 180 to 183 | A selected value, $\mathrm{cur}$ |
| 184 to 187 | The output, $\mathrm{out}$ |
| 190 to 199 | Free for glue |

A gate is $g=(\mathrm{grp},\iota,\mathrm{col},\mathrm{bit})$, with 4, 3, 2 and 5 bits. The following gates define matrices $A',B',C'$ over $\mathbb F_2$, which replace those of the base protocol. All other gates are zero.

- For $`\mathrm{grp}<14`$ and $`\iota<6`$, take addition $\iota$ of column $\mathrm{col}$ in half-round $\mathrm{grp}$. Let its operands be $\mathsf x,\mathsf x'$, its committed carry-out word $o$, and $o^\uparrow$ that word shifted up one bit. The *carry gates* say, bit by bit, that $(\mathsf x+o^\uparrow)(\mathsf x'+o^\uparrow)=o+o^\uparrow$. Later gates read $\mathsf x+\mathsf x'+o^\uparrow$ as the sum.
- For $\mathrm{grp}=14$ and $`\iota<6`$, selector bit $\iota$ times the difference between 128-bit piece $\iota$ of the input (key first) and half $\iota\bmod2$ of $\mathrm{cur}$ is zero. This lets a Merkle path choose the position of a child.
- For $\mathrm{grp}=15$ and $`\iota<2`$, the *output gates* are $`0\cdot0=\mathrm{out}_w+\mathrm{st}_w+\mathrm{st}_{w+8}`$, on 32-bit words, where $w=4\iota+\mathrm{col}$ and $\mathrm{st}$ is the final state.

In word 167, the compression reads the length from bits 0 to 7 and the flags from bits 32 to 39, and takes the higher bits of both as zero. The constant bit is bit 56, and the selector bits follow it. BLAKE3's initial constants enter multiplied by the constant bit, so the relation is homogeneous. Glue must set that bit to 1 in every block whose hash it uses, and it wires the rest of the word by duties B1, B2 and B8 in Section 4.9 of the base protocol. Unlike the narrow block, this one has no 64-bit adder.

### The protocol

Let $`\mathbf z_{(e,i,d)}(y)`$ be bit $y$ of a block, and write $x=(e,g)$. The packed polynomials are

```math
U_{e,y}(Z)=\sum_d\mathcal L_d(Z)\,\phi\big(\mathbf z_{(e,\cdot,d)}(y)\big),\qquad a_x=\sum_yA'(g,y)\,U_{e,y},
```

and likewise $b_x$ and $c_x$. Then $P_x=a_xb_x+c_x$ has degree at most 510. Below, an arrow marks a uniform challenge, in $F$ unless we say otherwise.

**Step W0 (commitment and weights).** The prover sends the level-0 oracle, as in step 0 of the base protocol without hiding. $\to(\theta,\rho)$ and keys $\kappa_0,\dots,\kappa_7\in K$. After Fiat–Shamir, these are four output blocks on one hash input. The glue's weights $r_b$ and $\mu$ come from $\rho$ as before. From $\theta$ come weights for the keys $`B<8`$, the places $i$ and the bytes $d$:

```math
u_B=\mathrm{eq}\big((\theta^{2^s})_{s<3},B\big),\qquad\tau_i=\mathrm{eq}\big((\theta^{2^s})_{3\le s<5},i\big),\qquad\omega_d=\mathrm{eq}\big((\theta^{2^s})_{5\le s<13},d\big).
```

To group the errors into sixes of words, split $x$ into $\iota$, a bit index $\beta=32(\mathrm{col}\bmod2)+\mathrm{bit}$, and $\mathrm{pos}=(\lfloor\mathrm{col}/2\rfloor,n,\mathrm{grp},\mathrm{tile})$, which has $m=\mathrm{nb}-5$ bits. With $`\mathsf k_B(\mathrm{pos})=\mathrm{eq}((\kappa_B^{2^s})_{s<m},\mathrm{pos})`$, the weight of $x$ is

```math
W_x=X^\beta\,\big(u_\iota\mathsf k_\iota+u_6\mathsf k_6+X^{5-\iota}u_7\mathsf k_7\big)(\mathrm{pos})
```

for $`\iota<6`$, and zero otherwise. Let $\mathrm{err}(i,d,x)$ be the error of gate $g$ in block $(e,i,d)$. Steps W2 to W4 will test that this sum is zero:

```math
\Theta=\sum_{i,d,x}\tau_i\,\omega_d\,W_x\,\mathrm{err}(i,d,x).
```

**Step W1 (glue).** Starting from the claim $`c_{\mathrm g}=0`$, run rounds $b=3,\dots,\mathrm{nb}+7$ of the base protocol's step 2 on $\sum_l\mu^l(\widetilde a_l\widetilde b_l+\widetilde c_l)$. The sum covers the ordinary lanes and the dot-product lane, and has no term for the bits. Call the challenges $\xi_b$.

**Step W2 (eight sums).** For $`j<8`$, put

```math
\pi_j(Z)=\sum_{i,d}(\tau_i\omega_d)^{2^j}\lambda_i\,\mathcal L_d(Z),\qquad H_j=\pi_j\sum_xW_x^{2^j}P_x,\qquad\mathsf y_j=\sum_dH_j(w_d).
```

The prover sends $\mathsf y_0,\dots,\mathsf y_6$. The verifier sets $`\mathsf y_7=\sum_{j<7}\mathsf y_j^{2^{7-j}}`$, which is the value that $\Theta=0$ requires. $\to\gamma$.

**Step W3 (one polynomial).** The prover sends the coefficients $h_p$, $`p<766`$, of $H=\sum_j\gamma^jH_j$ in the basis $\mathrm{ten}$, except for $`h_{255}`$. That coefficient is the sum of $H$ over $D$, so the verifier sets it to $\sum_j\gamma^j\mathsf y_j$. $\to z$. The verifier rejects if $z\in D$, and sets $t=H(z)$.

**Step W4 (sumcheck).** The claim is now $t=\sum_x\Omega(x)P_x(z)$, where $\Omega(x)=\sum_j\gamma^j\pi_j(z)W_x^{2^j}$. Run $\mathrm{nb}+4$ sumcheck rounds on $`\widetilde\Omega\,(\widetilde a\widetilde b+\widetilde c)`$ at $Z=z$, over the tile bits upward, then $n$, then the gate bits downward. In each, the prover sends the coefficients $(m_0,m_2,m_3)$ of a cubic. $\to r$. The verifier sets $t$ to $m_0+r(t+m_2+m_3)+r^2m_2+r^3m_3$. These challenges form a point $(r_e,r_g)$.

**Step W5 (one linear claim).** The prover sends the values $a,b,c$ of the three extensions at $(r_e,r_g)$, and each lane's values $a_l,b_l$ at $\xi$. The verifier checks that $\widetilde\Omega(r_e,r_g)(ab+c)=t$. $\to\alpha$. It adds up these equations:

| Coefficients | Equations |
|-|-|
| $1,\alpha,\alpha^2$ | The definitions of $c$, $a$ and $b$ |
| $\alpha^3$ to $\alpha^{3\mathrm{Ln}+4}$ | The definitions of the $a_l$ and $b_l$, and (lin) at $\xi$, as in the base protocol |
| $\alpha^{3\mathrm{Ln}+5}$ | (pub) at the point $(\xi_3,\xi_4,\xi_5)$ |
| $\alpha^{3\mathrm{Ln}+6}$ | $`c_{\mathrm g}+\sum_l\mu^l\,\widetilde c_l(\xi)=\sum_l\mu^la_lb_l`$ |

With the bit terms kept on one side, the result is a claim about $\sum_yM(y)\bar{\mathbf z}(y)$, where

```math
M=\mathrm{eq}(r_g,\cdot)^\top(\alpha A'+\alpha^2B'+C'),\qquad\bar{\mathbf z}=\sum_{\mathrm{blk}}\mathrm{wb}(\mathrm{blk})\,\mathbf z_{\mathrm{blk}},\qquad\mathrm{wb}(e,i,d)=\mathrm{eq}(r_e,e)\,v_i\,\mathcal L_d(z).
```

This is the form that the base protocol reaches after its step 4, with different weights on the blocks.

**Step W6 (opening).** Run steps 5, 7, 8, 10 and 11 of the base protocol. The ring switch uses the weight $`\mathrm{wt}(\mathrm{word},\mathrm{blk})=\mathrm{eq}(r'_{<8},\mathrm{word})\,\mathrm{wb}(\mathrm{blk})`$, where $r'$ holds the challenges of step 5.

### The verifier as a circuit

The verifier must evaluate two new extensions, and both are short. Split $(r_e,r_g)$ into $`r_\iota`$, $`r_\beta`$ and $`r_{\mathrm{pos}}`$, and put $`f_{B,j}=u_B^{2^j}\prod_{s<m}(1+\kappa_B^{2^{s+j}}+r_{\mathrm{pos},s})`$. Then

```math
\widetilde\Omega(r_e,r_g)=\sum_{j<8}\gamma^j\pi_j(z)\prod_{s<6}\Big(1+r_{\beta,s}\big(1+X^{2^{s+j}}\big)\Big)\sum_{B<6}\mathrm{eq}(r_\iota,B)\big(f_{B,j}+f_{6,j}+X^{(5-B)2^j}f_{7,j}\big).
```

Here $\pi_j(z)$ is $\sum_i\tau_i^{2^j}\lambda_i$ times the extension of $d\mapsto\mathcal L_d(z)$ at $(\theta^{2^{j+5}},\dots,\theta^{2^{j+12}})$. The other extension is that of the ring switch's weights, at the opening's final point $`r^*`$. With that step's challenges $\sigma_j$, Lemma W4(c) gives

```math
\widetilde{\mathbf A}_{\mathrm{rs}}(r^*)=\sum_{j<64}\Big(\sigma_j\,\widetilde{\mathrm{wt}}\big((r^*)^{2^{-j}}\big)\Big)^{2^j}.
```

A circuit takes $`(r^*)^{2^{-63}}`$ as a hint and squares it up to $`r^*`$, summing by Horner's rule on the way. It also takes each $\mathcal L_d(z)$ as a hint, and checks that $(z+w_d)\mathcal L_d(z)=s_8(z)$. These hints are unique, because squaring is a bijection and $s_8(z)\ne0$. The whole verifier needs 7.7 words of glue per hash call, within the ten that a block leaves free.

As in the base protocol, a circuit does not evaluate the constraint matrices. It takes their two values as hints and *accumulates* them into one claim about the *registry*, the public list of all circuits (Section 4.8 there). The registry gains $A'$, $B'$ and $C'$, with row point $`(r_{g,6..13},r_{g,0..5})`$, and its digest covers them written out in full. The last accumulated claim must be checked outside the circuit, since nothing else rejects a proof made against the wrong matrices.

### From wallet proofs to the block

We put wide proofs into the tree of merges of [the registry design](../systems/registry-specification.md) (Sections 7 and 9), a shielded pool with a fixed table of circuits. It merges at heights 1 to 8, which that page calls levels. At height 9 it shrinks the result with a *wrap*, a proof that verifies just one other, and then it makes the final proof.

A first merge verifies 64 wallet proofs. An upper merge, in the same shape, verifies eight wide proofs. Before the wrap, a *down* proof verifies one wide proof in a wide shape of only 10,240 blocks, which brings the verifier from 9,197 hash calls to 3,025. It uses up one of the eight heights. Wide circuits compare heights as four-bit numbers.

The design's proofs over past blocks (its rule C7) stay narrow, and a wide proof reaches them through a down proof and a wrap. The caps of rule C3, on the proofs that a block may carry, still let a full range of blocks be covered. The count that follows rule C7 there leaves at most six wide proofs at height 7, whose wraps share one merge at height 11. With up to six cuts for a merge of 64, spare places take at most 63 cuts in all, where rule C7 allows 64. This needs one addition to rule C3. A down proof has no parent besides the wrap, so it is not among the proofs that a block may carry.

[A tower of hidden Keccak layers](../recursion/keccak-layer-tower.md) can replace the final proof with a shorter one. Its lowest circuit verifies the wrap, in place of the final proof, and moves the accumulated claim to a point with a short description (Section K there). The result does not hide and cannot be merged again. Its soundness rests on the random-oracle heuristic and on Assumption 1 of that page: that this circuit is correct and the layers are as specified.

## 3. Soundness

Four lemmas justify the new steps. A star on a prover's message marks its true value for a given witness, valid or not.

**Lemma W1 (embedding).** There are $v_0,\dots,v_3,\lambda_0,\dots,\lambda_3\in D$ with $\sum_iv_i=1$ and $\mathrm{Tr}(\lambda_i\phi(a)\phi(b))=a_ib_i$ for all $a,b\in\mathbb F_2^4$. With any such constants, $\mathrm{Tr}(\lambda_iP_x(w_d))=\mathrm{err}(i,d,x)$.

*Proof.* Lemma 1 of [the batch prover](../recursion/verifier-trace-batch-prover.md) exhibits such constants in the field of AES, and all fields of 256 elements are isomorphic by maps that keep the trace. The matrices are binary and $\phi$ is linear over $\mathbb F_2$, so $a_x(w_d)$ packs the $a$-bits of the four blocks $(e,\cdot,d)$, and likewise for $b$ and $c$. Finally, $\phi(c)=\phi(c)\phi(1,1,1,1)$, so its readout is $c_i$. ∎

**Lemma W2 (carry block).** A block satisfies the carry gates if and only if each $o$ is the carry-out word of its addition. If so, and the constant bit is 1, the output gates hold exactly when $\mathrm{out}$ is the first 32 bytes of the BLAKE3 compression of the block's inputs. Under the same conditions, the further gates of the pinned form below hold exactly when words 190 to 193 are the other 32 bytes. The zero block satisfies every gate.

*Proof.* Bit $k$ of a carry gate reads $`o_k=o_{k-1}+(\mathsf x_k+o_{k-1})(\mathsf x'_k+o_{k-1})`$, with $`o_{-1}=0`$. The right side is the majority of the three bits, so by induction on $k$ the gates hold exactly when $o$ is the carry-out word, and then $\mathsf x+\mathsf x'+o^\uparrow$ is the sum modulo $2^{32}$. By induction on the additions, $\mathrm{st}$ is BLAKE3's final state when the constant bit is 1. BLAKE3 defines the two halves of its output as $`\mathrm{st}_w+\mathrm{st}_{w+8}`$ and $`\mathrm{key}_w+\mathrm{st}_{w+8}`$, for $`w<8`$. The zero block passes because the relation is homogeneous. ∎

**Lemma W3 (keyed weights).** If some error is nonzero, then over the keys and $\theta$,

```math
\Pr[\Theta=0]\le\Big(\frac{2^m-1}{2^{64}}\Big)^3+\frac{2^{13}-1}q.
```

*Proof.* For each $(i,d)$ and $\mathrm{pos}$, pack the errors into six words $`\epsilon_\iota=\sum_\beta X^\beta\,\mathrm{err}`$, and add the parities $`\epsilon_6=\sum_{\iota<6}\epsilon_\iota`$ and $`\epsilon_7=\sum_{\iota<6}X^{5-\iota}\epsilon_\iota`$. Fix $(i,d)$ and $\mathrm{pos}$ with an error. If just one of the six words is nonzero, so are both parities. If just two are, both parities could vanish only if $X^{5-\iota}=X^{5-\iota'}$. So at least three of the eight tables $\epsilon_B(\cdot)$ are nonzero.

For each of those, $S_B(i,d)=\langle\mathsf k_B,\epsilon_B\rangle$ is a nonzero polynomial of degree below $2^m$ in its own key, which gives the first term. Now $\Theta=\sum u_B\tau_i\omega_dS_B(i,d)$ is the extension of the table $S$ at $`(\theta^{2^s})_{s<13}`$. If $S\ne0$, that is a nonzero polynomial of degree below $2^{13}$ in $\theta$. ∎

**Lemma W4 (conjugates).**

- (a) $`\sum_{j<8}(\mathsf y_j^*)^{2^{7-j}}=\Theta^{2^7}`$.
- (b) For $`p<1024`$, the sum $\sum_d\mathrm{ten}(w_d)[p]$ is 1 if $p=255$, and 0 otherwise.
- (c) For any table $\mathrm{wt}$ on a cube, the extension of $\mathrm{wt}^{2^j}$ at $r$ is $\widetilde{\mathrm{wt}}(r^{2^{-j}})^{2^j}$.

*Proof.* (a) We have $`(\mathsf y_j^*)^{2^{7-j}}=\sum_{i,d,x}(\tau_i\omega_dW_x)^{2^7}(\lambda_iP_x(w_d))^{2^{7-j}}`$. Summing the last factor over $j$ gives its trace, which is the error bit by Lemma W1. (b) From $p=256$ on, the basis polynomial has a factor $s_8$ or $s_9$, and both vanish on $D$. A polynomial of degree below 256 sums over $D$ to its coefficient of $Z^{255}$, and basis polynomial $p$ is monic of degree $p$. (c) On bits $x$, $\mathrm{eq}(r,x)=\mathrm{eq}(r^{2^{-j}},x)^{2^j}$. ∎

A *round-by-round knowledge error* bounds the probability that one challenge rescues a prover who has no valid witness. The first oracle may be close to several codewords, which we call *candidates*, and Lemma 1 of the base protocol bounds their number by $L_0$. That protocol's later rounds rest on mutual correlated agreement, in the form proved by [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056): a random combination of two rows rarely agrees with a codeword on a large set unless both rows do.

**Theorem W (round errors).** Take a wide shape whose levels meet the conditions of Section 4.1 of the base protocol. Steps W0 to W6 are round-by-round knowledge sound for the relation of Section 2, with the extractor of Theorem 1 there. Step W0 has error

```math
L_0\max\left(\Big(\frac{2^m-1}{2^{64}}\Big)^3+\frac{2^{13}}q,\ \frac{(\mathrm{Ln}+2)\,2^{\mathrm{nb}+2}}q\right).
```

The rounds of W6 have the errors of that theorem, and the others have these multiples of $L_0/q$:

| Each round of W1 | $\gamma$ | $z$ | Each round of W4 | $\alpha$ |
|-|-|-|-|-|
| 2 | 7 | 765 | 3 | $3\mathrm{Ln}+6$ |

*Proof.* We follow the proof of Theorem 1. Up to the ring switch, the candidates are those of the first oracle, so they are fixed before any challenge. Their rows lie in $K$, so the $\mathbf z$ are bits. A candidate is *live* at a stage if it satisfies all the claims then outstanding. We bound the challenges that make one candidate live if it was not before, and multiply by $L_0$. It suffices to follow one false claim.

*W0.* The claims are $\Theta=0$, that the weighted sum of the glue's errors is zero, (lin) and (pub). If (bits) fails, Lemma W3 applies. If (mul) fails, in any lane, the base protocol's analysis of $\rho$ applies.

*W1.* As in step 2 of the base protocol, a false $`c_{\mathrm g}`$ becomes true for at most two challenges in a round. The table of differences from the statement is bound by $\xi_3,\xi_4,\xi_5$, and the tables of (lin) by $\xi_6$ onward. A nonzero table becomes zero for at most one challenge.

*W2.* The claim about bits becomes $`\sum_j\gamma^j(\mathsf y_j+\mathsf y_j^*)=0`$. If $\Theta\ne0$, then Lemma W4(a) and the definition of $\mathsf y_7$ force $`\mathsf y\ne\mathsf y^*`$, which leaves at most seven roots $\gamma$.

*W3.* The claim becomes $`t=H^*(z)`$. If the previous one was false, then $`h_{255}\ne h_{255}^*`$ by Lemma W4(b). So $`H\ne H^*`$, and the two agree on at most 765 points.

*W4.* By definition, $`H^*(z)=\sum_x\Omega(x)P_x(z)`$. The values of each sent cubic at 0 and 1 add up to $t$. If $t$ is false, the cubic differs from the true one, and they agree on at most three points.

*W5.* A transcript that fails the verifier's check is never accepted. If it passes while $t$ is false, then $`(a,b,c)\ne(a^*,b^*,c^*)`$. If $`c_{\mathrm g}`$ is false and all the $a_l,b_l$ are true, the last equation fails. A false claim for (lin) or (pub) is itself an equation. In every case some power of $\alpha$ has a nonzero coefficient. The sum has the stated form because $A'$, $B'$ and $C'$ act on $y$ alone, so that $`a^*=\sum_y(\mathrm{eq}(r_g,\cdot)^\top A')(y)\,\bar{\mathbf z}(y)`$, and likewise $`b^*`$ and $`c^*`$.

*W6.* The base proof uses parts (a) and (b) of its Lemma 4, which hold for any weights. Lemma W4(c) takes the place of part (c). ∎

### Fiat–Shamir, recursion and privacy

Theorem 2 of the base protocol turns these errors into bounds for one non-interactive proof, against classical or quantum queries. It applies unchanged, because its Rule T, on how hash calls feed one another, still holds: a wide shape has its own identifier and fixed lengths, and each challenge is read from one hash input. Every tweak also carries the proof's height, and the whole trace is committed before the first challenge. We assume that [keyed BLAKE3 calls act as a random oracle](../systems/hash-modes.md) on the proof's tweaks. With every shape in the registry at round error $2^{-132}$, the two bounds [reach 1](../../code/short-proofs/wide-aggregation-level/round_budget.out) at $2^{128.4}$ classical queries and $2^{64.3}$ quantum ones, which meets the aims of [profile P1](../../conventions.md#profiles-p1-and-p2).

For a tree of merges, Lemma 10 and Theorem 7 of the base protocol carry over. That theorem is for classical attackers and correct circuits, and assumes that extraction and accumulation still work when a circuit computes the challenge hash. Its error grows with the number of proofs in the tree. With 64 wallet proofs to a merge in place of its 16, that number is at most $64\cdot8^{d-1}(1+1/56)$ at height $d$.

To price this factor, take the classical bound above as the error of each extraction. In the tree of Section 2, wide merges stop at height 7, so a final proof covers at most $2^{24}$ wallet proofs, and the sum over that tree [reaches 1](../../code/short-proofs/wide-aggregation-level/round_budget.out) at $2^{108}$ queries. If the registry stops wide merges at height 2, the tree holds at most 512 wallet proofs and 524 proofs in all, and the figure is $2^{122.7}$. [The tower theorem](../recursion/tower-theorem.md) avoids this factor for the registry design's own tower, by assuming the random-oracle heuristic once for each level.

A wide proof needs no hiding, because its inputs are public. The wallet proofs hide their own witnesses (Section 4.5 of the base protocol), and nothing computed from them reveals more. A wallet that verifies a wide proof inside its own must hide the accumulated claim, by Rule Z of that page.

### Parameters

[We compute](../../code/short-proofs/wide-aggregation-level/round_budget.py) these errors for one proof, as $-\log_2$ of the bound, with $\mathrm{Ln}=1$. A level $(k,d,t,g)$ folds $k$ variables and opens $t$ of its $t2^d$ leaves after $g$ bits of proof of work. The final message has $`n_{\mathrm{fin}}`$ entries.

| | Merge | Down |
|-|-|-|
| $\mathrm{nb}$; $`n_{\mathrm{fin}}`$; blocks | 17; 784; 100,352 | 14; 160; 10,240 |
| Levels | (7, 10, 323, 16), (4, 9, 109, 15), (4, 7, 69, 13) | (7, 11, 78, 17), (4, 10, 45, 16), (3, 9, 35, 13) |
| Step W0 | 145.9 | 152.3 |
| Weakest round of W1 to W5 | 172.3 | 169.8 |
| Weakest round of W6 | 132.33 | 132.29 |

The thresholds of Section 4.1 of the base protocol depend on an integer, there called $M$. We take $4096,4096,2048$ at the merge shape's three levels and $4096,4096,1024$ at the down shape's, which gives $L_0=1{,}136$ and $6{,}516$. The weakest rounds are those that open leaves, and more openings would strengthen them. The folds come next, at 135.5 and 133.9 bits. Halving these integers [gains](../../code/short-proofs/wide-aggregation-level/round_budget.out) a fold three bits, and costs the openings less than 0.1 bit.

The limit peculiar to wide shapes is step W0, with its 64-bit keys. It loses three bits each time the circuit doubles. It caps the merge shape near 145 bits at our $L_0$, and at 156 bits even with a single candidate. A larger field $F$ does not lift this cap. Every wide shape has $m\ge6$, so none passes 175 bits, short of the 193 and 256 bits that [profiles PD and P2](../../conventions.md#profiles-p1-and-p2) ask of a round.

### The pinned form

Wide shapes combine with variant F of [the pinned last level](../recursion/pinned-folding-level.md), which shortens a proof by a *pin*: an early answer that singles out one candidate from a list. That variant changes step 5, the openings and the last level, so steps W0 to W5 stay as they are. For W6, Theorem W then rests on Theorem A of that page in place of Theorem 1. Lemma (new hashing) there carries Fiat–Shamir over to its changes D1, D2 and D4.

D1 reads all 64 bytes of a compression, so every block now holds the second half of the output, in words 190 to 193. The gates with $\mathrm{grp}=15$ and $\iota=2,3$ equate its eight 32-bit words with $`\mathrm{key}_w+\mathrm{st}_{w+8}`$, where now $w=4(\iota-2)+\mathrm{col}$. A pinned proof's verifier also needs more glue. In all, the block grows to $R=106$ rows, with words 194 to 211 free.

## 4. The prover

The matrices act within a block, while packing and interpolation act across blocks, so the two commute. In steps W2 and W3, the prover therefore extends each committed bit just once, and then runs BLAKE3's XORs and rotations on the results, one byte for each gate and point. Lemma 13 of [the batch prover](../recursion/verifier-trace-batch-prover.md) gives the details. The rounds of step W4 over the tiles work in the same way: the prover folds the committed table and reruns the XORs and rotations.

The encoder also works on bytes. It moves words to a basis over $`\mathbb F_{256}`$ in which a twiddle factor costs one, two or four byte products. None of these choices changes the proof.

A first merge takes about half a second. At their [fastest](../../code/short-proofs/wide-aggregation-level/estimates.out), the level-0 commitment takes 140 ms, steps W2 and W3 take 71 ms, and computing the witness takes 107 ms.

## 5. Measurements

We [timed](../../code/short-proofs/wide-aggregation-level/bench.out) the prover on one core of a Xeon 8375C. It merged wallet proofs of the registry design, each with two inputs, two outputs and two signature checks, for a scheme good for $2^{64}$ uses. The tuned narrow prover shares the wide one's faster encoder and witness computation, and the last column runs the design's own merges of 16 on the faster code. All upper merges take eight proofs. Each column has six runs, and a run's mean is over warm repetitions.

| | Wide | Narrow, tuned | Narrow, smaller merges |
|-|-|-|-|
| Wallet proofs in a first merge | 64 | 32 | 16 |
| Transactions in a run | 512 | 256 | 128 |
| Mean time per transaction, by run | 8.6–11.6 ms | 57–69 ms | 69–74 ms |
| Fastest first merge; fastest upper merge | 0.47 s; 0.54 s | 1.53 s; 1.55 s | 0.92 s; 1.02 s |
| Merge proof | 556 kB | 303 kB | 177 kB |
| Verifying it outside a circuit | 15–22 ms | 13–15 ms | 11 ms |

These times include the witness and every merge in the tree. About 10 ms of each verification goes to the accumulated claim: the wrap takes 11 to 18 ms to verify, and a wallet proof of the same size, which has no such claim, 1 ms. The claim's cost grows with the registry, which here has 24 circuits (23 in the last column), at the design's scale S and without its proofs over past blocks.

The wide prover is about six times faster than the tuned narrow one. Some of the gain comes from the instructions: between the level-0 commitment and the later levels, the narrow prover multiplies 192-bit elements one at a time, while the wide one mostly uses GFNI and vector carry-less multiplication. Larger narrow merges do not close the gap: a first merge of 64 takes 52 ms per wallet proof against 8.2 ms, and 3.7 GB of memory against 0.7 GB.

The steps from the last merge to the final proof take 0.75 to 1.1 s more. Shared among 512 transactions, that brings the total to 10 to 14 ms each. The final proof has 67,412 bytes, against 67,364 over the tuned narrow tree.

## 6. Code and Lean

[The prover](../../code/short-proofs/wide-aggregation-level/) timed in Section 5 uses the base protocol's keyed hash calls and three-child Merkle trees. Its tests check every case of Lemma W1 for its constants, compare the carry block with BLAKE3, and compare proofs byte for byte with those of a slow prover written from the verifier. On small shapes, altered children, heights and accumulated claims are refused. For the check of W5, the last check, the roots, the grinding, the hints, and a merge's checks on the order of heights, the key, the choice of one circuit and the fold, a forgery passes once that check is deleted. A mechanical check of the full-size circuits counts the words that it cannot derive from the constraints, and finds only proof words and the intended hints.

The pinned form is in [the prototype of the cell design](../../code/shared/cell-prototype), which uses binary trees and BLAKE3's standard interface. There a merge proof has [371 kB](../../code/shared/cell-prototype/counts.out) and the final proof 60 kB. The shape differs too: its level 0 has rate 0.46 and opens 209 leaves, against 0.61 and 323 above, so the pin accounts for only part of the gap to 556 kB. With keyed calls, three-child trees and a level 0 that opens 282 leaves, [the same prover gives](../../code/short-proofs/wide-aggregation-level/pinned.out) a merge proof of 484 kB and a final proof of 53 kB, at 7.4 ms per transaction for the merges, on stand-in wallet proofs of variant F's shape. Over a pinned child, the hints include one inverse, and three words for each opening of the last level. Step P2 of [the pinned last level](../recursion/pinned-folding-level.md) shows that the three are unique.

Lemmas W1 to W4 and Theorem W are argued on paper, and Lean has three pieces of them. The existence of the constants in Lemma W1 is [`byte_field`](../../lean/short-proofs/batch-keccak-prover). One direction of Lemma W2 is proved for [a handwritten model of the carry block](../../lean/systems/cell-design): by `wide_sound` and `wide_high`, when the constant bit is 1, its gates force both halves of the output and the selected value. The model has a solution whose output is the BLAKE3 digest of the empty string (`wide_solution`). Steps W0 to W5, with one ordinary lane, are part of [a model of the verifier](../../lean/shared/recursive-ledger/RecursiveVerifier) of [the recursive design](../systems/recursive-design-specification.md), whose last level differs from ours. There, for any matrices whose gates with $\iota\ge6$ are zero, every round has knowledge error at most $2^{-132}$ in a wide shape that meets an integer certificate (`Shw.sound_rows`), as that design's two wide shapes do (`RecursiveVerifier.wide_ok`).

## 7. Limits

**Small batches pay for 64.** A merge is padded by repeating a child, so two transactions cost the same half second as 64. The registry design's narrow merges of two remain for those. A first merge also takes wallet proofs of one format only, and that design has three, so a mixed batch can leave three merges partly empty.

**The prover needs particular hardware.** Ours uses AVX-512 with GFNI, byte permutations and vector carry-less multiplication, and has no portable path. Its level-0 commitment is bound by memory. [We count](../../code/short-proofs/wide-aggregation-level/estimates.py) 1.0 GB of traffic for it, and 1.7 GB for the whole merge.

**A bad wallet proof wastes work.** Computing the witness verifies every child, but one bad child spoils the whole computation. Checking wallet proofs on arrival avoids that, and our times do not include it.
