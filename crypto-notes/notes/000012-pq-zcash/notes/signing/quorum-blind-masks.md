# Masking Shamir shares without naming a quorum

Suppose that $N$ members hold Shamir shares, with threshold $t$, of a secret whose release authorizes a payment. Each hands over its share when it approves. But a share does not say what was approved, so $t$ members who approve $t$ different payments also give the secret away. We want shares to combine only if they were released for the same *context*, here the payment. This governs only whether the secret opens. It is the same secret in every context, so tying its use to the approved payment is a separate job.

[Boneh et al.](https://eprint.iacr.org/2026/2142) (Section 5.1) achieve this with pseudorandom masks that cancel over a named quorum, so each member is told who else will answer. Can the masks be *quorum-blind* instead? They can. If every pair shares a seed, an answer is $N-t+1$ times as long as the secret. If every set of $g\le N-t+2$ members shares one, this ratio, the *rate*, falls to $(N-t+1)/(g-1)$ for long secrets, and no linear scheme does better with such seeds, if it reveals only the secret on opening or uses the same coefficients in every context.

## 1. The problem

The members are distinct nonzero points of a finite field $K$. Let $t\ge2$, and let $e=N-t$ be the number who may be absent. Member $i$ holds seeds and shares $f(i)$ of $L$ secrets, where $f$ is a vector of polynomials of degree below $t$, uniform given the secrets $f(0)\in K^L$. Asked about a context $m$, it sends one answer, computed from these and $m$ alone. It remembers no requests and talks to no other member.

The adversary corrupts a set $C$ of fewer than $t$ members and asks anyone about any contexts. A context *has a quorum* once $t-|C|$ honest members have answered it. We want three properties.

- **Open.** Any $t$ answers on one context give the secrets.
- **Hide.** If no context has a quorum, the adversary learns nothing about the secrets.
- **Only.** Otherwise it learns nothing about $f$ beyond $f(0)$ and the shares of $C$.

## 2. The construction

Start with one secret. Let $\ell_i$ be the Lagrange weights of all $N$ points, so that $`\sum_i\ell_i\,p(i)=p(0)`$ whenever $`\deg p<N`$. Each pair derives a mask from its seed and the context, and uses it with opposite signs: $`W_{ij}=-W_{ji}`$, with $`W_{ii}=0`$. If nobody may be absent, member $i$ sends $`\sum_jW_{ij}+\ell_if(i)`$, and the masks cancel in the sum.

If one member may be absent, member $i$ sends two elements:

```math
y_{i,0}=\sum_jW_{ij},\qquad y_{i,1}=\sum_jW_{ij}\,j+\ell_if(i).
```

Whoever collects the answers sees that $k$ is missing and forms $`y_{i,1}-k\,y_{i,0}`$. There $`W_{ij}`$ has weight $j-k$, so the mask shared with $k$ drops out. Multiplying by $i-k$ makes the weights symmetric in $i$ and $j$, and the other masks cancel in pairs:

```math
\sum_i(i-k)(y_{i,1}-k\,y_{i,0})=\sum_i\ell_i\,(i-k)f(i)=-k\,f(0).
```

For any $e$, member $i$ sends $`y_{i,d}=\sum_jW_{ij}\,j^d`$ for $d=0,\dots,e$, adding $\ell_if(i)$ to the last. The collector weights the masks by the polynomial that vanishes at the absent members.

The masks cancel because $`\sum_{i,j}W_{ij}\,u(i)v(j)`$ is an *alternating form*: linear in each of $u$ and $v$, and zero when they are equal. Forms with more arguments leave more of the answer for shares. Fix $2\le g\le e+2$, and take the secrets in blocks of $L=\binom{e}{g-2}$. Each set $G$ of $g$ members shares a seed and derives the mask $`w_G=\mathrm{PRF}_{\mathrm{seed}_G}(G,g,b,m)`$, where $b$ numbers the block and $m$ includes a public identifier of the sharing. List each $G$ in one public order, which fixes the sign below. For functions $u_1,\dots,u_g$ on the points, put

```math
W(u_1,\dots,u_g)=\sum_Gw_G\det\big[u_k(j)\big]_{k\le g,\ j\in G}.
```

Let $\delta_i$ be the indicator of point $i$. Member $i$ sends $`W(\delta_i,X^{d_1},\dots,X^{d_{g-1}})`$ for each $`e\ge d_1>\dots>d_{g-1}\ge0`$, and adds $\ell_i$ times one of its shares to each of the $L$ entries with $d_1=e$. That makes $o=\binom{e+1}{g-1}$ elements, from $\binom{N-1}{g-1}$ seeds.

For the proof, let $P$ be the polynomials of degree at most $e$, and let $\mathrm{top}$ take the coefficient of $X^e$. Read the $L$ shares $f(i)$ as an alternating $(g-2)$-form on the polynomials of degree below $e$. The answer is then a $(g-1)$-form on $P$:

```math
y_i=W(\delta_i,\cdot,\dots,\cdot)+\ell_i\,\mathrm{top}\wedge f(i).
```

**Theorem 1 (ideal masks).** Suppose that the masks $w_G$ are uniform and independent across sets, blocks and contexts, that the members hold correct shares of one $f$, and that no member masks two values under one $(b,m)$. Then Open, Hide and Only hold perfectly, under adaptive corruptions and requests. The rate is $o/L=(e+1)/(g-1)$.

*Proof.* *Opening.* For a quorum $S$, the polynomial $`\pi=\prod_{k\notin S}(X-k)`$ is monic of degree $e$ and vanishes outside $S$, and $\pi(0)\ne0$. For any list $u$ of $g-2$ polynomials of degree below $e$,

```math
\sum_{i\in S}\pi(i)\,y_i(\pi,u)=W(\pi,\pi,u)+\sum_i\ell_i\,\pi(i)\,f(i)(u)=\pi(0)\,f(0)(u).
```

*A context without a quorum.* Some set $U$ of $e+1$ honest members is silent, and evaluation at their points gives a basis of the dual of $P$. For an honest $i$ that answered, take the sets made of $i$ and $g-1$ members of $U$. Their masks enter no other answer, and in $y_i$ they multiply a basis of the $(g-1)$-forms. So the honest answers are jointly uniform.

*A context with a quorum.* A change to $f$ that keeps the secrets and the shares of $C$ is a sum of terms $h\omega$, where $\omega$ is a $(g-2)$-form and $h$ has degree below $t$ and vanishes at $0$ and on $C$. The functional $`a(p)=\sum_i\ell_i\,h(i)\,p(i)`$ reads only honest points. It is zero on $P$, since there $hp$ has degree below $N$ and a root at $0$. Extend $\mathrm{top}\wedge\omega$ from $P$ to a form $\nu$ that reads only $e+1$ honest points. Then $a\wedge\nu$ involves only sets that miss $C$, and with $\delta_i$ as its first argument it equals $`\ell_i\,h(i)\,\mathrm{top}\wedge\omega`$ on $P$. Subtracting it from $W$ undoes the change in every answer.

*Adaptivity.* Fix a final transcript and its $C$. Change $f$, keeping the shares of $C$, and keeping $f(0)$ too if some context has a quorum. In each context, a shift of the masks of sets that miss $C$ restores the answers. Shifts are bijections, so the transcript is as likely as before. ∎

[Lean](../../lean/signing/quorum-blind-masks/) proves Theorem 1 for one block and finitely many contexts (`ideal_masks`, `rate`), against classical adversaries. Being perfect, the theorem also holds against quantum adversaries that exchange classical messages with the members, a step that is not in Lean.

One set of seeds may serve many sharings, drawn uniformly and independently given their secrets. Distinct identifiers give them separate masks, and the proof shifts only the masks of the sharing that changes. So the theorem holds for each sharing while others are opened. We argue this on paper too. The bounds below do not grow with their number, except through the queries at which $\varepsilon$ is taken.

**Proposition (real masks).** Let the shares be as in Theorem 1, let the seeds be independent and uniform in $`\{0,1\}^\lambda`$, and let members be asked classically. Open is exact. The adversary's view, taken with $f$, can be told from one in which Hide and Only hold perfectly with advantage at most:

- (a) $\binom{N-|C|}{g}\varepsilon$, if $C$ is fixed in advance and the PRF into $K$ has advantage $\varepsilon$ under classical queries, against the same kind of adversary, classical or quantum;
- (b) $q/2^\lambda$ for $q$ classical queries, or $2q/2^{\lambda/2}$ for $q$ quantum queries, if $C$ is adaptive and $`w_G=H(\mathrm{seed}_G,G,g,b,m)`$ for a random oracle $H$ into $K$. The distinguisher's queries count in $q$.

*Proof.* Open uses only that $W$ is alternating. The proof of Theorem 1 shifts only the masks of sets that miss the final $C$. The other masks may be anything independent of these and of $f$, and their whole tables may be shown.

(a) For each set that misses $C$ in turn, replace the PRF by a random function. Only members evaluate these functions, so the reduction queries classically and samples the replaced ones lazily.

(b) Draw independent random functions $R_G$ and $H'$, and let members use $w_G=R_G(b,m)$. In the real game, $H$ is $R_G$ on inputs that begin with $`(\mathrm{seed}_G,G,g)`$ and $H'$ elsewhere. In a second game, $H$ answers those inputs by $H'$ too, as long as $G$ misses $C$. There Theorem 1 applies, with $R_G$ shown once $G$ meets $C$, and until then the adversary's state is independent of $`\mathrm{seed}_G`$.

An input names one $G$. So however many seeds there are, a query of the second game, if measured, falls where the two oracles differ with probability at most $2^{-\lambda}$. A union bound covers classical queries. For quantum queries, fix all randomness, keep the classical transcript in a register, and let $\Pi$ project on the inputs where the oracles differ, given the $C$ recorded there. The distance between the final states bounds the advantage, and is at most $\sum_j2\Vert\Pi\psi_j\Vert$, where $\psi_j$ is the second game's state at query $j$. By Jensen's inequality, $\Vert\Pi\psi_j\Vert$ has mean at most $2^{-\lambda/2}$. ∎

With 32-byte seeds, the key length of [profile P1](../../conventions.md#profiles-p1-and-p2), [we compute](../../code/signing/quorum-blind-masks/) that the quantum bound of (b) is $2^{-63}$ at $2^{64}$ queries and reaches 1/2 at $2^{126}$. It is void at the $2^{128}$ queries of P2, where 48-byte seeds give $2^{-63}$ again.

Suppose that the adversary chooses two secrets and must tell, without a quorum, which was shared. The gap between its two output probabilities is at most twice the bound of (a) or (b), once for each secret. In this game a PRF also covers adaptive $C$, at the price of a guess, much as in [Boneh et al.](https://eprint.iacr.org/2026/2142) (Lemma 5.2). Split the game by the final $C$. For each $C$, stop at a corruption outside it, count the output only if all of $C$ was corrupted, and apply (a) to both secrets. The gap is at most $`2\varepsilon\sum_{c<t}\binom Nc\binom{N-c}g\le2\varepsilon\binom Ng2^{N-g}`$, which at 14 of 20 is below $2^{27}\varepsilon$ for $g=2$ and $2^{30}\varepsilon$ for $g=8$.

If $|K|$ is a power of two, as in Section 4, the bits of a hash give exactly uniform masks. Otherwise, reducing a string with $s$ more bits than $K$ needs adds $2^{-s}$ to (b) for each mask that a member computes. This holds for quantum queries too, since in the second game only members read the masks of sets that miss $C$.

## 3. The rate is optimal for linear schemes

With $t-2$ members corrupt, any two honest answers open the secrets. So an answer must carry masks that cancel against each of $e+1$ possible partners, and one seed serves at most $g-1$ of them.

**Theorem 2 (lower bound).** Suppose that an answer is $o$ field elements, linear in the member's shares and in values drawn from its seeds, with public coefficients, and that each quorum opens by a linear map. Suppose that the seeds' values are uniform and independent, of each other and of $f$, and that no seed has more than $g$ holders. Let Open hold for $L$ secrets. Then $`L(e+1)\le(g-1)\,o`$ if

- (a) Only holds with $t-2$ corruptions, whatever the coefficients in each context, or
- (b) Hide holds with $t-2$ corruptions, and the coefficients are the same in every context.

*Proof.* Fix a context, a set $C$ of size $t-2$ and an honest $j$. Regard the seed values that $C$ lacks as variables. Let $\Phi$ be the span of the linear forms in these variables that mask the elements of $j$'s answer. Choose a set $B$ of $\dim\Phi\le o$ variables whose coefficients determine a form in $\Phi$.

Let $i$ be one of the other $e+1$ honest members. Opening a combination $c\cdot f(0)$ of the secrets with $C$, $i$ and $j$ cancels a form in $\Phi$ against $i$'s masks, so that form uses only variables that $i$ holds. Suppose that this linear map from $K^L$ to $\Phi$ is injective for every $i$. Then each $i$ holds at least $L$ variables of $B$, while each variable has at most $g-1$ holders besides $j$, and the bound follows.

Otherwise some $c\ne0$ needs no cancellation, and the parts of the opening that come from $i$ and $j$ carry only masks that $C$ knows. The opening is right for every $f$, so it weights the shares by $c$ times the Lagrange weights of this quorum, which are not zero. The answers of $i$ and $j$ therefore show $c\cdot f(i)$ and $c\cdot f(j)$ to the adversary. In case (a) it asks both about this context. Then Only fails, since $c\cdot f(j)$ is uniform given the $t-1$ values $f(0)$ and $f(k)$ for $k\in C$. In case (b) it asks them about different contexts and learns $c\cdot f(0)$, so Hide fails. ∎

[Lean](../../lean/signing/quorum-blind-masks/) proves both cases (`lower_bound_only`, `lower_bound_hide`). Case (b) needs only two contexts with the same coefficients.

Under Hide alone, coefficients that vary with the context can beat the bound. With one secret, a single context may leave the shares unmasked. But this happens in at most $L(e+1)$ contexts. Keep one $C$ and $j$ for all of them. Each has an $i$ and a $c\ne0$ as above, and for one $i$ these vectors $c$ are linearly independent, so they number at most $L$. If one were a combination of the others, the adversary would ask $j$ about its context and $i$ about theirs, and learn $c\cdot f(0)$.

For $2\le g\le e+2$, Theorem 1 meets the bound whenever the secrets fill whole blocks. A single secret can have its share added to the entry $(X^e,X^{g-3},\dots,1)$. Opening it then uses only the $e+3-g$ entries that end in $X^{g-3},\dots,1$, so a member need send no others. When is this the fewest possible?

## 4. Bytes for a 32-byte secret

We [compute](../../code/signing/quorum-blind-masks/) the bytes of one answer, with one-byte field elements and whole blocks. In parentheses are the seeds that a member holds.

| $t$ of $N$ | $g=2$ | $g=3$ | $g=e+2$ | A named mask for every quorum |
|-|-|-|-|-|
| 3 of 5 | 96 (4) | 48 (6) | 32 (4) | 192 |
| 7 of 10 | 128 (9) | 66 (36) | 32 (126) | 2,688 |
| 14 of 20 | 224 (19) | 126 (171) | 32 (50,388) | 868,224 |

The last column makes the masks of Boneh et al. quorum-blind by answering for all $\binom{N-1}{t-1}$ quorums that contain the member. It ties with $g=2$ when $t=2$ or $t=N$. So our pairwise masks gain nothing for groups of two or three members. If the quorum is named, pairwise seeds give an answer of 32 bytes.

At $g=3$ the two larger groups pay for a last block that is not full. One block over a field of $2^{86}$ or $2^{43}$ elements gives 65 or 113 bytes, where the rate alone gives 64 or 112.

Shorter answers cost seeds. At 14 of 20, for the three values of $g$, a member keeps 608 bytes, 5.5 kB or 1.6 MB of 32-byte seeds. Each answer takes one hash call for each seed, if one call gives the masks of all blocks. For $g=e+2$ the setup deals 125,970 seeds.

## 5. Using the masks

The masks hide a share only for a fixed list of members and a fixed threshold. At $g=2$, for example, answers on one context for thresholds $t$ and $t+1$ show the same mask with and without the share. So a member must read its shares, its seeds, the members and their points, $t$ and the setup's identifier only from one record, which is encrypted and authenticated as a whole and bound to the sharing's identifier. A refreshed sharing $f'$ needs a new identifier, since the same masks would reveal $f(i)-f'(i)$.

A refresh that recovers from corruptions needs new seeds too, since a member's old seeds strip the masks from its new answers. It also needs new keys for the records, and the old records must be erased, since old shares that leak after the refresh combine with those lost before it. A record kept on chain cannot be erased, so its key must be, and a key derived from a wallet's seed cannot be.

We would like [a wallet's files to be only a cache](../../goals.md#r39). But this record cannot be derived from a wallet's seed, so a member must keep it safe or store it, encrypted, on chain. Setup needs direct channels between members, and for $g\ge3$ a check that the holders of a seed all received the same one.

The proposition takes the record and the setup as ideal. For fixed $C$, published records add the advantage against their authenticated encryption once for each honest member's key. For adaptive $C$, the proof must be able to open a ciphertext later. The argument of (b) allows this if the pad and the tag come from the random oracle and no nonce repeats. The oracle's inputs must begin with the member's name and a uniform $\lambda$-bit key that serves nothing else. The bound stays the same, plus the chance of guessing a tag at each read.

The masks give secrecy, which is only part of [threshold custody](../../goals.md#r12), and they save no bytes on chain. They do not identify a member who lies, and two contexts that each have a quorum both open. Publishing a lock on $f(0)$, such as its hash, takes a dealer or multiparty computation.

## 6. Related work

[Beimel, Ishai and Kushilevitz](https://eprint.iacr.org/2017/147) study this model, in which parties send one message each without knowing who else will. They credit the model to Beimel, Gabizon, Ishai and Kushilevitz (2016). Their Section 1.1 gives a quorum-blind mask that is dealt in advance and used once. A message there has $N$ elements, and one message more than the threshold shows every input. Contexts come from earlier work of [Boneh et al.](https://eprint.iacr.org/2025/279) on threshold decryption, and [del Pino et al.](https://eprint.iacr.org/2024/184) use seeded masks over a named quorum in Threshold Raccoon.

The main construction of [the paper in our introduction](https://eprint.iacr.org/2026/2142) (its Section 4) takes its masks from a lattice PRF under a Shamir sharing of zero. A member then holds one mask key, whose size grows as $N\log N$. That scheme also names the quorum, which its authors call an efficiency measure. It opens up to a small error, and its security rests on LWE with random oracles, for corruptions fixed in advance. Its keys are correlated across members and its masks are rounded, so Theorem 2 does not cover it.

Our case $g=e+2$ is the pseudorandom zero-sharing of [Cramer, Damgård and Ishai](https://doi.org/10.1007/978-3-540-30576-7_19) (2005), drawn afresh for each context. [Benhamouda et al.](https://eprint.iacr.org/2021/1223) generalize such seeded sharing with covering designs. They credit the framework to Gilboa and Ishai (1999): uniform values are given to sets of parties, and each party outputs linear forms in those it holds. Theorems 1 and 2 model seeds in that way. That line of work counts seeds and the values drawn from them, where we count the length of an answer.

Our algebra also appears in regenerating codes for distributed storage, notably in the product-matrix codes of [Rashmi, Shah and Kumar](https://arxiv.org/abs/1005.4178) (2011) and in the determinant codes of [Elyasi and Mohajer](https://doi.org/10.1109/tit.2016.2616137) (2016).

Five other notes use masks that cancel over a named set. The closest use is the first online round of Potluck, in notes [000006](../../../000006-faest/README.md#potluck) and [000008](../../../000008-threshold-mpc-in-the-head/README.md#the-two-online-rounds), where Shamir shares open only if all members of a named quorum answered the same request. [The preprocessing engine of note 000001](../../../000001-threshold-ml-dsa/ideas/across/seed-engine.md) derives them from a digest of a party's view, which plays the part of the context. [The one-round protocol of note 000009](../../../000009-hash-based-ppss/README.md) derives them from pairwise keys and a label that names the set of servers. [Note 000010](../../../000010-single-framework/README.md#mpc-layers-and-online-variants) treats such pads as an ideal resource, in its *sums*.
