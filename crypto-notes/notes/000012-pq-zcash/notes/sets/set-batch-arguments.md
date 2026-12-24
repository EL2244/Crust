# Batch arguments for sets that merge and shrink

A batch argument proves many NP statements at once, in a proof much shorter than their witnesses together. Suppose that such proofs pass among parties who share no secret or session, as in [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol. We let anyone merge two proofs, delete some of the statements and pass the result on. The verifier sees only the last proof and the set that it covers. What can a security reduction recover from that, under LWE and with no random oracle?

We aim for the witness of one statement, which the attacker names at the very end. A reduction for aggregate signatures needs just this: the signature on the one message that was never signed. For sets of at most $n$ statements and merges at most $D$ deep, we sketch a scheme whose extractor loses a factor of about $32nD$ against the attacker's success, with proofs whose size depends on neither $n$ nor $D$ (Theorem S). Two further sketches fix the depth at setup. Theorem R shrinks the proof to one witness plus an additive term, and Theorem T makes room for a few witnesses and loses less. At large depth, and with room for at most $n/2$ witnesses, the losses of these two are within a factor $O(\log_2n)$ of the best possible for schemes that simply keep that many witnesses at each merge (Proposition Lo).

The interest is asymptotic. One component, an ordinary batch argument from LWE, already has proofs of about $2^{199}$ bits for $2^{12}$ statements of $2^{17}$ gates, by the estimate in Section J of [its page](../short-proofs/coinless-lwe-batching.md).

## The idea

Suppose that a proof has room for one witness, which it holds under encryption for the extractor. Then each merge must choose which of its two inputs' witnesses to keep, long before anything is named. If a hidden coin decides at each level, the named witness survives $D$ merges with probability $2^{-D}$.

It is much better for all merges to favor the same statements. So a hash function, hidden in the reference string, *marks* a small fraction $\theta$ of all statements, and each merge tries to keep the witness of a marked one. The merger does not know which these are. But for any set it can compute an encrypted count of the marked members, which we call the set's *tally*.

Say that it merges proofs for $`\{a,b\}`$ and $`\{b,c\}`$ into one for $`\{a,c\}`$. The part that comes from the first input is $`\{a\}`$, so it computes the tally of $`\{a\}`$. Under encryption, it keeps the first input's witness if that tally is 1, and the second's if it is 0. If $a$ or $c$ is the only marked statement of the three, the merge has chosen the right input.

The named statement is marked with probability $\theta$. On its way up it meets fewer than $2n$ others per merge, and it gets through if none of them is marked. That is likely once $\theta$ is well below $1/(nD)$. The depth enters because deletion lets the attacker bring in a fresh set of competitors at every level.

There is a catch. This count assumes that the sets along the way are independent of the hidden hash. The reduction learns about those sets only by decrypting, and the key that decrypts would also reveal the hash, so it cannot appeal to the hash's secrecy. We therefore do everything twice, with independent keys and hashes, and show that the two copies decrypt alike. The reduction reads from either copy, and argues that what it reads is independent of the other's hash. This is [Naor and Yung](https://doi.org/10.1145/100216.100273)'s two-key technique, which [Nassar, Waters and Wu](https://eprint.iacr.org/2023/1967) apply to encrypted counts for a single batch (their Section 5.1.5).

## 1. Definitions and results

Fix an NP language before the setup, with verifier $`V_{\mathcal{L}}`$ and witnesses of $M$ bits. A set holds a statement $x$ by its *label* $w=H(x)$, a collision-resistant hash of $\kappa$ bits whose key is in the reference string. A scheme has four algorithms, with a syntax like that of [Campanelli et al.](https://eprint.iacr.org/2020/149) for merging and splitting the openings of vector commitments.

- $\mathsf{Gen}$ outputs a uniform reference string.
- $\mathsf{Prove}$ takes $x$ and a witness, and outputs a proof for $`\{H(x)\}`$.
- $\mathsf{Merge}$ takes proofs for $W_1$ and $W_2$, and outputs one for any chosen $W\subseteq W_1\cup W_2$. The set $W$ may be empty, except in Theorem T.
- $\mathsf{Verify}$ takes $W$, a proof, and the caps $D$ and $n$. Every proof shows a level $l$ and a size bound $\mu$, where $\mu$ and $n$ are powers of 2. Among its tests, $\mathsf{Verify}$ requires that $W$ is strictly sorted, $|W|\le\mu\le n$ and $l\le D$.

Completeness holds below the caps. Merging any two accepted proofs gives $l=1+\max(l_1,l_2)$, and $\mu$ is the least power of 2 that is at least $\mu_1$, $\mu_2$ and $|W|$. The result is accepted if $l\le D$ and $\mu\le n$. A malicious merger can declare level $D$, and then nobody can merge its proof or delete from it.

**Named extraction.** We extend the adaptive subset extraction of [Farber Brodsky, Choudhuri, Jain and Paneth](https://eprint.iacr.org/2024/899) (their Definition 5.2) to repeated merges. Their notion also covers monotone policies and a relation chosen after the string, and their Theorem 7.2 loses a factor $O(k)$ on one batch of $k$ statements. A trapdoor setup $\mathsf{TGen}(D,n)$ outputs a string indistinguishable from uniform. An experiment of polynomial size, which may have oracles, gets the string and nothing else that depends on the setup's randomness. Its output $\mathsf{out}$ includes a set $W$, a proof, and a statement $`x^*`$ whose label $`w^*`$ is in $W$. Let $\mathsf{Um}(\mathsf{out})$ be any test of polynomial size, such as "$`x^*`$ is a forgery".

Let $`p_{\mathrm{acc}}`$ be the probability, under $\mathsf{Gen}$, that $\mathsf{Um}$ holds and the proof is accepted. Let $`p_{\mathrm{ext}}`$ be the probability, under $\mathsf{TGen}$, that $\mathsf{Um}$ holds and $\mathsf{Extract}$, given the trapdoor and the output, returns a witness of $`x^*`$. We want

```math
p_{\mathrm{ext}}\ge p_{\mathrm{acc}}/L_x-L_y\cdot\mathsf{err},
```

with $\mathsf{err}$ negligible, and we call $L_x$ the *loss*. Running $k$ copies, with $\mathsf{Um}$ holding the other copies' trapdoors, extracts $k$ named witnesses at loss $L_x^k$.

Carrying all $n$ witnesses gives loss 1. Our schemes trade loss for size as follows, where $D'=D+1$ and $n_s\le n$ counts *slots*, each of which holds one witness.

| Theorem | Proof, in bits | Fixed at setup | Reference string, in bits | $L_x$ | $L_y$ |
|-|-|-|-|-|-|
| S | $\mathrm{poly}(\lambda)(\vert x\vert+M)$ | $\vert x\vert$, $M$ | $\mathrm{poly}(\lambda,\vert x\vert,M)$ | $32nD'$ | $16nD'$ |
| R | $M+\mathrm{poly}(\lambda,\vert x\vert)$ | also $D$ | $`(DM+D^2)\,\mathrm{poly}(\lambda,\vert x\vert)`$ | $32nD'$ | $16nD'$ |
| T | $n_sM+\mathrm{poly}(\lambda,n,\vert x\vert)$ | also $D$, $n$, $n_s$ | polynomial | $2en(2D')^{1/n_s}/n_s$ | 1 |

**Assumptions.** We build on the proof of Theorem 4 of [merged sentinels](../recursion/merged-sentinels.md), which we call the *base proof*, and assume the tools of Section I there. These are an ordinary batch argument, a hash from which a trapdoor extracts one block, a hash tree and, for Theorem T, leveled homomorphic encryption. Section C of [batching from LWE](../short-proofs/coinless-lwe-batching.md) supplies the first (Theorem 1 there) and the second. We assume decision LWE at every polynomial ratio of modulus to noise, and hence at some slightly superpolynomial one; at a fixed ratio the sizes would grow with the caps.

Attackers are non-uniform. Every reduction to these assumptions runs the experiment once, without rewinding, and answers its oracles itself (a signing oracle with its key), so the oracles count toward the experiment's size. Advantages are taken at the size of the experiment and $\mathsf{Um}$, plus $\mathrm{poly}(\lambda,n,D,|x|,M)$. The reductions' advice is classical, so Theorems S, R and T hold for quantum attackers if LWE, the tools and $H$ do.

LWE has dimension $n_L$, a prime modulus $q>2^\lambda$ and advantage $\varepsilon_L$. The collision error is $\varepsilon_H$, and $\varepsilon_F$ is the advantage against the homomorphic encryption. With $L$, $\delta$ and $\varepsilon_c$ from the next section, Theorem S has

```math
\mathsf{err}=D'\big(2\delta+O(n+L)\varepsilon_c+O(n+\mathrm{poly}(\lambda))\varepsilon_L\big)+\varepsilon_H.
```

## 2. Lemma K: several carriers

**The base scheme.** In [merged sentinels](../recursion/merged-sentinels.md), a proof is a *payload* $\pi$ of $L$ bits and a *carrier*, a matrix with one column per bit, from which a reduction can decrypt one payload further down a hidden path of the merge tree. A merge chooses between its children with a *selector*, an encrypted bit, which it computes from public matrices $C_k$ that hide the bits of a secret key. The payload holds its level and a hash $F$ of the carrier, the *fingerprint*. A leaf's payload also holds a witness. An *inner* payload instead lists some fields of its children, and holds a proof $\Pi$ that the children have those fields, pass their checks, and were combined properly. We write $\mathsf{Chk}(\pi)$ for the check of a payload alone.

The proof $\Pi$ is a *chain proof*: a batch argument for the $T$ consecutive steps of a computation. In *mode $j$* the reduction can extract step $j$. Lemma 11 of that page slides an invariant along the chain, and each *move* to the next mode costs $\varepsilon_c$, a sum of the tools' errors.

The reduction *plants* LWE secrets, called *duals*, that decrypt the string's matrices to messages of its choice. If no test or other message reads a dual, it can be *freed* (removed again) at cost $\varepsilon_L$. In *world $i$* one dual, the *reader*, decrypts the attacker's carrier to a *view*, which should be the first payload below level $i$ on the path. Other duals, among them the *sentinels*, measure a discrepancy $`\mathsf{e}_i`$ between the carrier and the view's fingerprint. A potential $`g_{r_i}(\mathsf{e}_i)`$ is 1 if the discrepancy is small, and negligible if it is large.

In the top world the view is the attacker's payload, and in world 1 a valid view is a leaf. The base proof passes from each world to the one below, in steps H1 to H4, and loses at most $\delta$ in mean potential. This $\delta$ (there $\delta_4$) is the sum of $L+4$ *units*, $(3L^2+T)\varepsilon_c$ and a statistical term. A unit is $(u'+1)(u+t'+2)\varepsilon_L$, where $u$, $u'$ and $t'$ are polynomial in $\lambda$.

**Two carriers.** Now give each proof two carriers $b=1,2$, each with its own matrices, selector and duals. Both carry the same payloads, which hold both fingerprints $F^1,F^2$. Step $j\le L$ of the chain feeds the same pair of children's bits to column $j$ of both, and step $L+1$ tests both fingerprints. $\mathsf{Chk}$ forces children to have lower levels, and a leaf's fingerprints to be zero. The keys in the $C_k$, and the rest of the string, are sampled without the carriers' duals or the trapdoors of $\Pi$. An application supplies three efficient tests. They may not read the duals planted on the carriers' matrices, the ternary coefficients in their messages, or the trapdoors of $\Pi$. They may read any other secret of the setup, including the keys that the $C_k$ hide.

- $\mathsf{As}(\mathsf{out})$ is the event that we are following.
- $\mathsf{Val}(\mathsf{out},\pi)$ is the property that we want to pass down the path.
- $\mathsf{Ok}(\mathsf{out},\pi')$ says that an inner payload $\pi'$ passes it on.

Let $`\mathsf{valid}_i`$ say that the two views are one payload, which passes $\mathsf{Chk}$, has level below $i$ and satisfies $\mathsf{Val}$. With brackets for an indicator, put $`\Phi_i=[\mathsf{As},\mathsf{valid}_i]\min_b g_{r_i}(\mathsf{e}_i^b)`$, and let $p_i$ be its mean in world $i$. Set $\delta$, $q$ and the bounds $B,R,r_i$ as in the base proof, for this payload, this chain and these selectors.

**Lemma K (several carriers).** Let $i$ be a level at which every payload that passes $\mathsf{Chk}$ is inner. Let $\pi'$ be the view on carrier 1 in world $i+1$, and $l'$ its level. Suppose that $\mathsf{Ok}$, $`\mathsf{valid}_{i+1}`$ and $l'=i$ together imply that both selectors choose the same child $`c^*`$, and that $\mathsf{Val}$ holds for every payload with the fields that $\pi'$ lists for $`c^*`$. Then, with the last term taken in world $i+1$,

```math
p_{i+1}\le p_i+2\delta+\Pr[\mathsf{As},\ \mathsf{valid}_{i+1},\ l'=i,\ \text{not }\mathsf{Ok}].
```

*Proof.* We follow the base proof (Section K of its page), with an upper index $b$ for the carrier. Put $`\Phi'=\Phi_{i+1}[l'<i\text{ or }\mathsf{Ok}]`$. Then $`p_{i+1}`$ is at most $\mathbb{E}\Phi'$ plus the last term of the bound.

The carriers share no column, and no message of one reads a dual of the other, so an LWE reduction on one can sample the other itself, given the non-uniform advice for both. Of the carriers' duals, $\Phi'$ reads only those that $`\Phi_{i+1}`$ reads. Hence H1, H3 and H4, at three units per carrier, take $\mathbb{E}\Phi_i$ and $\mathbb{E}\Phi'$ to a joint world with the readers of both worlds. There H2 draws matrices $\hat\rho^b$ independently of all else, and $`\mathsf{e}^b_{i+1}=y^b+\hat\rho^b\eta^b`$ is one step of a random walk from $y^b$. The first row $\eta_x^b$ of $\eta^b$ is the discrepancy that world $i$'s reader sees against the fingerprint in $\pi'$. Let $`\pi^{*b}`$ be that reader's view.

Let $\mathsf{Fl}$ be the failure event: $\mathsf{As}$ and $`\mathsf{valid}_{i+1}`$ hold, as does $`l'<i`$ or $\mathsf{Ok}$, and $|\eta_x^b|\le R$ for both $b$, yet $`\mathsf{valid}_i`$ fails or $`|y^b-\mathsf{e}_i^b|>B`$ for some $b$. Fix all but the $\hat\rho^b$, and apply Lemma 1 of that page: its part (W2) if some $|\eta_x^b|>R$, and otherwise (W4) for each $b$. The mean of a minimum is at most the least mean, so

```math
\mathbb{E}\Phi'\le\mathbb{E}\Phi_i+2^{1-\lambda}+\Pr\mathsf{Fl}.
```

If $\pi'$ is inner, we bound $\Pr\mathsf{Fl}$ by sliding along its chain proof. Lemma 11 allows this, since nothing that $\mathsf{Fl}$ reads is a trapdoor of $\Pi$.

*Case $`l'<i`$.* If $`\pi^{*1}=\pi^{*2}=\pi'`$, then $`\mathsf{valid}_i`$ holds and $`\mathsf{e}_i^b=y^b`$, against $\mathsf{Fl}$. So some $`\pi^{*b}\ne\pi'`$, and the base proof bounds this on carrier $b$ alone, by $L+1$ moves, one unit and $2^{-u'}$. The moves serve only to bound what the fingerprint duals of world $i$'s reader see on $F^b$. A leaf needs none, since its fingerprints are zero.

*Case $l'=i$.* Here $\mathsf{Ok}$ holds, so in a passing step $j$ both carriers take the same bit, from the same child $`c^*`$. Let $Z_j^b$ be the event, within this case and in mode $j$, that this bit differs from bit $j$ of $`\pi^{*b}`$. Part (a) of the base proof bounds it by $2L+4$ moves, one unit and $2^{-u'}$. That part uses carrier $b$ alone, and $\mathsf{Fl}$ reads none of the duals that it plants.

Now slide once along the whole chain, as in part (b). The invariant at $j\le L$ says that the two views agree on their first $j$ bits, that the chain has recorded those bits for child $`c^*`$, and that the base proof's bound on the partial fingerprints holds for both carriers. Outside $Z_j^1$ and $Z_j^2$, step $j$ keeps it. After step $T$ the views are one payload, which passes $\mathsf{Chk}$ and has the fields listed for $`c^*`$ and both fingerprints computed for it. Then $\mathsf{Ok}$ gives $`\mathsf{valid}_i`$, and $`|y^b-\mathsf{e}_i^b|\le B`$ for both $b$ as in the base proof, against $\mathsf{Fl}$. So this case costs $T$ moves and the $2L$ events $Z_j^b$.

The moves total $2(L+1)+2L(2L+4)+T$, which is at most $2(3L^2+T)$ for $L\ge 6$. The units total $2(3+1+L)$, and the rest is a statistical term. ∎

The lemma and its proof hold for a single carrier too.

**Blocks.** Theorem T uses one carrier that follows many paths at once. It consists of $n$ *blocks* $E^1,\ldots,E^n$, each shaped like a carrier of the base scheme and processed with the same level keys and the same fingerprint matrices $J_j$. The payload holds the fingerprints $F^1,\ldots,F^n$, which are all zero in a leaf, and $\mathsf{Verify}$ recomputes them all. There is no selector. An inner payload determines, by a public rule, a *source* for each block $k$: a child $c$ and one of its blocks $s$. A merge copies what block $s$ of child $c$ passes to its parent into block $k$. Step $j\le L$ of the chain takes the children's bits $j$ and column $j$ of all their $2n$ blocks, computes column $j$ of the $n$ new blocks, and adds a term to each of $3n$ fingerprint registers. Step $L+1$ tests the $n$ fingerprints of the parent, and the later steps test that each child's payload names its $n$ registers. A step has size $\mathrm{poly}(\lambda,n)$, independent of $L$, so one payload length again serves all levels.

The application supplies two more efficient functions with values in $[n]$, which may read only what $\mathsf{Val}$ may. The reader decrypts block $\mathsf{bl}(\mathsf{out})$ of the attacker's carrier to the view $\pi$, and $`\mathsf{e}_i`$ compares that block with the view's fingerprint number $\mathsf{ix}(\mathsf{out},\pi)$. The definitions of $`\mathsf{valid}_i`$, $\Phi_i$, $p_i$ and $\delta$ are those above for a single carrier.

**Lemma K′ (blocks).** Let $i$, $\pi'$ and $l'$ be as in Lemma K. When $l'=i$, let block $`s^*`$ of child $`c^*`$ be the source that $\pi'$ gives to block $\mathsf{ix}(\mathsf{out},\pi')$. Suppose that $\mathsf{Ok}$, $`\mathsf{valid}_{i+1}`$ and $l'=i$ together imply that every payload $\pi$ with the fields that $\pi'$ lists for $`c^*`$ satisfies $\mathsf{Val}$ and has $`\mathsf{ix}(\mathsf{out},\pi)=s^*`$. Then the bound of Lemma K holds with $\delta$ in place of $2\delta$.

*Proof.* Repeat the proof of Lemma K for one carrier, with block $\mathsf{bl}(\mathsf{out})$ as the attacker's carrier. Put $k'=\mathsf{ix}(\mathsf{out},\pi')$, and let $F'$ be fingerprint $k'$ of $\pi'$. The blocks add no matrix to the string, and the two index functions read none of the carrier's duals. So H1, H3 and H4 are unchanged. The index $k'$ depends on the duals only through $\pi'$, so $y$ and $\eta$ are still independent of $\hat\rho$ in H2.

The indices $k'$, $`c^*`$ and $`s^*`$ are efficient functions of the side information in Lemma 11, fixed before the slide starts. So the invariants may name the parent's register $k'$ and register $`s^*`$ of child $`c^*`$, and we use these two wherever the base proof uses the parent's register and that of the chosen child. In a passing step $j$, column $j$ of block $k'$ equals what column $j$ of block $`s^*`$ of child $`c^*`$ passes up, with no noise from a selector. The base proof's bounds for one step therefore hold.

In the case $`l'<i`$, the register $k'$ ends at $F'$, which is all that the base proof uses. If $`\pi^*=\pi'`$, both worlds use the same index, so $`\mathsf{e}_i=y`$. In the case $l'=i$, part (a) concerns only $F'$, its register and the attacker's block. The tests that remain when fingerprint duals are freed compute $k'$ without reading those duals or the ternary coefficients that they carry. Once the duals are free, the string, and with it $k'$, is independent of those coefficients. After step $T$ of part (b), the view $`\pi^*`$ passes $\mathsf{Chk}$, has the fields listed for $`c^*`$, and holds all $n$ registers of that child. By $\mathsf{Ok}$, it satisfies $\mathsf{Val}$ and its index is $`s^*`$, so $`\mathsf{e}_i`$ reads the register that the invariant bounds, and $`|y-\mathsf{e}_i|\le B`$. The moves and units are those of the base proof. ∎

In the top world the discrepancy is small, as in the base proof, if $\mathsf{As}$ implies that $\mathsf{bl}(\mathsf{out})=\mathsf{ix}(\mathsf{out},\pi)$ for the attacker's payload $\pi$.

## 3. Theorem S: one witness, chosen by tallies

**Theorem S (size independent of the caps; sketch).** Under the assumptions of Section 1, there is a scheme with the sizes in row S of the table such that, for all polynomial $n$ and $D$,

```math
p_{\mathrm{ext}}\ge\frac{p_{\mathrm{acc}}}{32nD'}-16nD'\,\mathsf{err}.
```

**Tallies.** The hidden hash of copy $b$ is a matrix $`\mathsf{aim}_b\in\mathbb{F}_2^{\lambda\times(\kappa+1)}`$. It marks the labels in $`\mathsf{Hi}_b=\{w:\mathsf{aim}_b\,(1,w)=0\}`$. For each of its bits the string has a uniform matrix with $n_L+1$ rows. The reduction replaces this by an encryption $A+\mathrm{bit}\cdot\mathsf{G}$ under a key $`\mathsf{ky}_b=(-s,1)`$ with $`\mathsf{ky}_b^\top A\approx 0`$. Here $\mathsf{G}$ is the gadget matrix of powers of two, $m$ is its width, and $\mathsf{G}^{-1}$ is binary decomposition.

Membership in $`\mathsf{Hi}_b`$ is a branching program of width 3 in the bits of $`\mathsf{aim}_b`$. Evaluating it homomorphically gives an encryption $C^b(w)$ of $`[w\in\mathsf{Hi}_b]`$, with noise at most some $B_F$. The tally of $W$ is the pair of sums $`\mathsf{Ta}^b(W)=\sum_{w\in W}C^b(w)`$. A pair $\mathsf{Ta}$ *shows* $`f\in\{0,1\}`$ if $`\mathsf{ky}_b^\top\mathsf{Ta}^b`$ is within $2nB_F$ of $`f\,\mathsf{ky}_b^\top\mathsf{G}`$ for both $b$. The trapdoor setup chooses the noise so that $`2nB_F<q/(8m)`$.

**Payloads.** A payload is $(l,\mu,\mathsf{Ta},F^1,F^2,\mathsf{body})$. In a leaf, $l=0$, both fingerprints are zero, the body is a statement $x$ with a valid witness, and $\mathsf{Ta}$ is the tally of $`\{H(x)\}`$. An inner body lists each child's $`(l_c,\mu_c,\mathsf{Ta}_c)`$, with $`l_c<l`$ and $\mu_c\le\mu$. It also holds the tally $\mathsf{Lf}$ of the labels taken from child 1, and two accepted chain proofs, $\Pi$ and $\Pi_L$. $\mathsf{Chk}$ tests all this. $\mathsf{Verify}$ also recomputes the fingerprints from the carriers, and $\mathsf{Ta}$ from $W$.

The matrices $C_k$ of carrier $b$ hide $`\mathsf{ky}_b`$. Its selector decrypts $\mathsf{Lf}^b$ homomorphically, by rounding $`\mathsf{ky}_b^\top\mathsf{Lf}^b\,\mathsf{G}^{-1}((q/2)\mathbf{e})`$, where $\mathbf{e}$ is the last unit vector. It chooses child 1 if the result is 1. The proof $\Pi$ is that of Section 2, and ties each child's payload to its level, size bound, tally and fingerprints.

**The list proof.** The proof $\Pi_L$ shows that the four tallies come from sets that fit together. Its chain runs through $W_1\cup W_2$ in increasing order, in $2\mu$ steps, and keeps the last label and four sums that start at zero. A step either changes nothing, or takes a strictly larger label $w$, bits $f_1,f_2$ that say which children hold it, and a side. Side 0 deletes the label. Side $`c\in\{1,2\}`$ takes it from child $c$, and requires $f_c=1$. The step adds the pair $C^b(w)$ to the first sum if the label is kept, to child $c$'s sum if $f_c=1$, and to the last sum if the side is 1. The four sums must end at $\mathsf{Ta}$, $`\mathsf{Ta}_1`$, $`\mathsf{Ta}_2`$ and $\mathsf{Lf}$.

The string has keys for a chain of each length $2\mu\le 2^\lambda$. Every map is defined on every string, which gives completeness. The size of a step depends on neither $\mu$ nor $L$, so one payload length serves all levels, as in the base scheme.

**Extraction.** Take $\theta=2^{-r}$ with $`8nD'\le 2^r<16nD'`$; we need $r\le\lambda$. $\mathsf{TGen}$ draws $`\mathsf{aim}_1`$ uniform on $r$ rows and zero on the rest, and plants $`\mathsf{ky}_1`$ and the reader of world 1 on carrier 1. $\mathsf{Extract}$ returns the witness in that reader's view. The second copy is used only in the analysis.

*Proof sketch of Theorem S.* Draw $`\mathsf{aim}_2`$ in the same way, independently. Let $\mathsf{As}$ say that the proof is accepted, $\mathsf{Um}$ holds and $`w^*\in\mathsf{Hi}_1\cap\mathsf{Hi}_2`$. Under the uniform string both hashes are independent of the run, so $\mathsf{As}$ has probability $`p_{\mathrm{acc}}\theta^2`$. After we plant the two keys $`\mathsf{ky}_b`$, while the $C_k$ are still uniform, it has probability $`\alpha\ge p_{\mathrm{acc}}\theta^2-2\varepsilon_L`$.

Let $\mathsf{Val}$ say that a payload has $\mu\le n$ and a tally that shows 1. Let $\mathsf{Ok}$ say that $\mathsf{Lf}$ shows some bit $f_L$, and that $`\mathsf{Ta}_{c^*}`$ shows 1 for $`c^*=2-f_L`$. A *rival* is a label other than $`w^*`$ in $`\mathsf{Hi}_1\cup\mathsf{Hi}_2`$.

*Without rivals, $\mathsf{Ok}$ holds.* Slide along $\Pi_L$ with the following invariant. After $t$ steps the noise is at most $tB_F$. Either all four sums show 0, or the last label is at least $`w^*`$ and the sums show bits $f,f_1,f_2,f_L$, where $f=1$ implies that $f_L=f_1=1$, or that $f_L=0$ and $f_2=1$. An unmarked label adds 0, and the ordering bars a second $`w^*`$, so only a rival can break the invariant. At the end, if $\mathsf{Ta}$ shows 1, the invariant gives $\mathsf{Ok}$.

*Rivals are rare.* The last term of Lemma K reads none of the carriers' duals but the two readers. So we free all the others before the slide along $\Pi_L$ starts, once per level, at cost $\mathrm{poly}(\lambda)\varepsilon_L$. Now take a step $j$ of that chain, in its mode. The two views agree, so a rival in $`\mathsf{Hi}_1`$ can be extracted from the list proof in view 2. So it suffices to bound the event that $\mathsf{As}$ holds, view 2 is inner and step $j$ of its list proof takes such a rival. This test uses neither reader 1 nor $`\mathsf{ky}_1`$. Free reader 1. The $C_k$ of carrier 1 become uniform, so nothing reads $`\mathsf{ky}_1`$, and we free that too. These two steps, and their reversal, cost $O(\varepsilon_L)$. Now $`\mathsf{aim}_1`$ is independent of the whole run. For $`w\ne w^*`$ the vectors $(1,w)$ and $`(1,w^*)`$ are linearly independent, so given that $`w^*\in\mathsf{Hi}_1`$, the extracted label is a rival in $`\mathsf{Hi}_1`$ with probability at most $\theta$. Rivals in $`\mathsf{Hi}_2`$ are read from view 1 in the same way.

*The sum.* Split by the view's size bound $\mu\le n$, which takes $O(n)$ moves in all. Each of the $2\mu$ steps, for each copy, costs $\theta\Pr[\mathsf{As},\text{ that view is inner with bound }\mu]+O(\varepsilon_L+\varepsilon_c)$. So rivals cost at most $4n\theta\alpha$ per level. The top tally shows 1 unless $W$ itself holds a rival, which costs $2n\theta\alpha$. A leaf whose tally shows 1 has the label $`w^*`$ or a rival marked by both hashes, which costs $\theta\alpha$. By Lemma K, in world 1,

```math
\Pr[\mathsf{As},\text{ view 1 is a valid leaf with label }w^*]\ge\alpha(1-4nD'\theta)-\mathsf{err}\ge\alpha/2-\mathsf{err}.
```

That leaf's statement is $`x^*`$, or we have a collision. Finally free all but reader 1 and $`\mathsf{ky}_1`$, which leaves $\mathsf{TGen}$. There $`\mathsf{aim}_2`$ is independent of the run, and marks $`w^*`$ with probability $\theta$. So $`\theta p_{\mathrm{ext}}\ge p_{\mathrm{acc}}\theta^2/2-\mathsf{err}`$: the second copy costs no second factor $\theta$ in the loss. ∎

## 4. Corollaries

We sketch three consequences of Theorem S.

**(1) Soundness for a named member.** If $\mathsf{Um}$ implies that $`x^*`$ is false, there is no witness to extract, so $`p_{\mathrm{acc}}\le 512n^2D'^2\,\mathsf{err}`$. The evidence of falsity need not be built into the string. This resembles culpable soundness (see Appendix J of [Fauzi and Lipmaa](https://eprint.iacr.org/2015/1112)), but the evidence must convict one named member, and not merely the batch.

**(2) Aggregate signatures.** Let a statement be a public key and a message, and its witness a signature in any scheme whose verifier is a circuit. The chain proofs compute that verifier, so a scheme proved with a random oracle must be assumed unforgeable with its real hash. We get aggregate signatures that allow deletion and are verified from the set alone.

Give the attacker one challenge public key with its signing oracle, and let it choose all other keys. If single signatures are forged with probability at most $`\varepsilon_{\mathrm{sig}}`$, an aggregate that covers an unsigned message under the challenge key is accepted with probability at most $`32nD'\varepsilon_{\mathrm{sig}}+512n^2D'^2\,\mathsf{err}`$. The forger behind the first term runs $\mathsf{TGen}$, forwards the signing queries and extracts. These signatures are correct only below the caps, so they do not meet Definition 7.1 of [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678), who build adaptive multi-hop aggregate signatures from LWE.

For a common message and no deletion, the cap on depth can go. Let a label be the hash of the key alone. Put the message's hash in the payload, where $\mathsf{Chk}$ and $\Pi$ make it equal in parent and children, and a leaf's signature is checked against it. Fix $\mu=n$, and let $\mathsf{Verify}$ compare that hash with the message's and require $l\le|W|$. If one input's set contains the other's, aggregation returns that input. Otherwise the set grows with the level, so the requirement is kept. The reduction knows the challenge key in advance, so it can mark that key's label alone, by an equality test, and one carrier suffices. This gives, by recursion, the hint-free multi-signatures of [Hofheinz, Reichle and Wagner](https://eprint.iacr.org/2026/723) (their Definition 8, with the cap on signers of their Remark 1).

**(3) Hiding the history.** As it stands, a proof lets anyone confirm a guess at the deleted labels, by recomputing $`\mathsf{Ta}_c`$ and $\mathsf{Lf}$. Section O.2 of [merged sentinels](../recursion/merged-sentinels.md) replaces an inner payload's body by a statistically witness-indistinguishable proof, with its tool (Z), and adds an encryption of zero to each column. A leaf shows its witness, so $\mathsf{Prove}$ now outputs the merge of the leaf with itself, which uses up one level. If the proof of (Z) and the encryptions of zero use fresh true randomness, a proof's distribution then depends only on $(W,l,\mu)$, up to negligible error. They may instead use a secretly keyed pseudorandom function as there, with $W$ and $\mu$ among its inputs and a separate index for the body and for each column of each carrier. Hiding is then computational. For extraction, the tests hold the secret of (Z) and recover the body of each view that they open, as in Theorem 18(b) there. The bound holds with $D+1$ for $D$, and $\mathsf{err}$ gains $O(D')\varepsilon_Z+\varepsilon_A$ in the notation of that theorem. The proof has $\mathrm{poly}(\lambda,|x|)+\mathrm{poly}(\lambda)M$ bits.

**Goyal's problem.** [Goyal](https://eprint.iacr.org/2024/737) introduces mutable batch arguments. For subset mutations, which merge and delete as ours do, that paper builds private ones from LWE, with each new proof polynomial in the length of the old ones (Sections 2.2 and 9 there). It asks for general subset mutations with only a fixed polynomial additive growth in the proof, suggesting batch arguments of optimal rate as a route. The proofs of Theorems S and R do not grow at all, and the target may be named late. They still do not settle the problem. Goyal's multi-hop correctness (Section 8.1.1 there) covers every accepted proof, which rules out a cap on depth. Nor do we meet that paper's definitions of extraction at a fixed index, adaptive soundness and privacy (3.2, 4.1 and 4.3).

## 5. Theorem R: rate 1, with no growth

In Theorem S the witness rides in the payload, so the carriers spend a whole column on each of its bits. Here we move it to a slot, a compressed ciphertext with one bit per witness bit. The two carriers go on doing the bookkeeping, for a payload of only $\mathrm{poly}(\lambda,|x|)$ bits. A merge decrypts both children's slots homomorphically, selects one, and compresses the result again. Each level has its own keys, so the depth is fixed at setup.

**Theorem R (rate 1; sketch).** Under the assumptions of Section 1, there is a scheme for $D-1$ levels of merging with the sizes and the bound in row R of the table. With $n_s=1$, a string of $N$ bits and a verifier $`V_{\mathcal{L}}`$ that runs in time $t_V$, the error $\mathsf{err}$ gains

```math
(D'n_sM+t_V)\,O(\varepsilon_c)+n_sM^2\,O(\varepsilon_c+\lambda\varepsilon_L)+n_sD^2M\log_2M\cdot O(\varepsilon_L)+(M+N)2^{-\lambda},
```

and advantages are taken at the attacker's time plus $N$.

**The slot** is $`(h,\zeta,y)\in\mathbb{Z}_q^{n_L}\times\mathbb{Z}_q\times\{0,1\}^M`$, with $(h,\zeta)$ inside the payload. Write $\mathrm{rd}(v)=[v\in(q/4,3q/4)]$. At level $l$, bit $i$ of any slot decrypts under a secret $`s^l_{i,0}`$ to

```math
\mathsf{Dec}^l_i=y_i+\mathrm{rd}(\langle s^l_{i,0},h\rangle+\zeta)\bmod 2.
```

A leaf's slot is $(0,0,\text{witness})$, which decrypts to the witness under any secrets.

**Selecting.** All keys are uniform in the real string, and we describe what the reduction plants. There are duals $t_l=(-\tau_l,1)$ for $l\le D+1$, and one more, $`t_*`$. The string encrypts the bits of each $`s^l_{i,0}`$ under $`t_{l+1}`$. Since $\mathsf{Dec}^l_i$ has logarithmic depth, it is a branching program of length $\mathrm{poly}(n_L\log_2q)$ in those bits, which we evaluate as [Brakerski and Vaikuntanathan](https://eprint.iacr.org/2013/541) do. This *raises* bit $i$ of a slot to an ordinary LWE ciphertext under $`t_{l+1}`$. Switching keys take a ciphertext from any $`t_{l'}`$ to any later $t_l$, or to $`t_*`$. The string also encrypts $`\mathsf{ky}_1`$ under each $t_l$. So a merge at level $l$ can raise bit $i$ of both children, switch both to $t_l$, and choose between them with carrier 1's selector function. Call the result $(a_i,b_i)$.

**Compressing.** The merger hashes $a_1,\ldots,a_M$ to the root $h$ of a tree of depth $d=\lceil\log_2M\rceil$, in which the parent of $x_0,x_1$ is $A^l\mathsf{G}^{-1}(x_0;x_1)$. Let the path to leaf $i$ take side $i_j$ at depth $j$, where the two siblings are $`x_{j,0},x_{j,1}`$. For each $i$ and $j\le d$ the string has a row

```math
\mathsf{Rw}^l_{i,j}=s^l_{i,j-1}A^l-(s^l_{i,j}\mathsf{G}\text{ on side }i_j)+\text{noise},\qquad s^l_{i,d}=\tau_l.
```

The merger computes $`v_i=b_i+\sum_j\mathsf{Rw}^l_{i,j}\mathsf{G}^{-1}(x_{j,0};x_{j,1})`$. The sum telescopes, so $(h,v_i)$ encrypts the same bit under $`s^l_{i,0}`$, and all $M$ ciphertexts now share their long part. It remains to round each $v_i$ to one bit. With the margin $\mathsf{mg}=\lfloor q/(16M)\rfloor$, the merger takes the least shift $\zeta$ that puts every $v_i+\zeta$ more than $\mathsf{mg}$ away from $q/4$ and $3q/4$. One exists for any keys, since at most $`2M(2\,\mathsf{mg}+1)<q`$ values are barred. Then $y_i=\mathrm{rd}(v_i+\zeta)$.

**The third fingerprint.** Let $\tilde E_i$ be bit $i$ of a slot, raised and switched to $`t_*`$. The payload holds $F^3=\sum_iJ^3_i\mathsf{G}^{-1}(\tilde E_i)$, for matrices $J^3_i$ of height $n_L+2\lambda+1$, and $\mathsf{Verify}$ recomputes it. An inner body adds each child's $(h_c,\zeta_c,F^3_c)$, of which $\Pi$ need only tie $F^3_c$ to the child's payload. It also adds a chain proof $\Pi_3$. Step $i$ takes bit $i$ of the three slots, a path, and the keys that it needs, opened against a hash of the string. It recomputes $(a_i,b_i)$ and $v_i$, tests the path, the margin and $y_i$, and adds term $i$ to three registers. These must end at $F^3$, $F^3_1$ and $F^3_2$.

The leaves are now exactly the payloads of level 1, and there is no level 0. A leaf has its tally and zero fingerprints $F^1,F^2$ as before, $(h,\zeta)=0$, and the body $(x,\Pi_0)$. The chain of $\Pi_0$ records the bits $y_i$, adds up their fingerprint, compares it with $F^3$, and then runs $`V_{\mathcal{L}}`$ on them.

**Lemma R (decoding).** Let the keys be planted, with noise below $\mathsf{mg}/\mathrm{poly}(\lambda)$ for a suitable polynomial. (i) For every slot, $`t_*^\top\tilde E_i`$ is within some $B'\le\mathsf{mg}/2$ of $`(q/2)\,\mathsf{Dec}^l_i`$, where $B'$ also covers the noise of one fingerprint term and the rounding of $q/2$. The same holds for a slot's bit raised and switched to a later $t_l$. (ii) For all inputs that pass step $i$ of $\Pi_3$ with the string's own keys, bit $i$ of the new slot decrypts to the same value as bit $i$ of the selected child's, the one that carrier 1's selector chooses.

*Proof.* (i) Noise only adds up along a branching program, because each product multiplies a fresh ciphertext by bits. One switch follows. (ii) By the tests of the path, $`v_i=\langle s^l_{i,0},h\rangle+t_l^\top(a_i,b_i)+\text{noise}`$. The middle term is near $q/2$ times the selected bit. Raising and switching leave an error of at most $B'$. Selecting and the $d$ rows add $\mathrm{poly}(\lambda)$ noise terms, which total less than $\mathsf{mg}/2$ by the premise. So the margin keeps them from changing the rounding. Any passing path will do, so the tree need not be binding. ∎

Raising and selecting at each level comes from [Hubáček and Wichs](https://eprint.iacr.org/2014/669), and the short root from [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236). The tree and the margin argument follow Sections 3.3 and 3.4 of [Döttling, Malavolta and Paneth](https://eprint.iacr.org/2026/003), who build on [Abram, Malavolta and Roy](https://eprint.iacr.org/2025/336). The rows are those of [Döttling et al.](https://eprint.iacr.org/2023/404), and the shift is that of [Brakerski, Döttling, Garg and Malavolta](https://eprint.iacr.org/2019/720).

*Proof sketch of Theorem R.* In every world, plant the slot's keys and $\lambda$ *fingerprint duals* $\nu_a$. Dual $\nu_a$ has message $`\Gamma_{ia}t_*^\top\mathsf{G}`$ on $J^3_i$, for uniform bits $`\Gamma_{ia}`$, so it reads a hidden parity of a slot from the slot's fingerprint. Let $`m^*`$ be the decryption of the attacker's slot. Add to $\mathsf{Val}$ that the view's fingerprint has the parities of $`m^*`$:

```math
\mathrm{rd}(\nu_a^\top F^3)=\sum_i\Gamma_{ia}m^*_i\bmod 2\quad\text{for all }a.
```

This holds at the top by Lemma R(i). Add to $\mathsf{Ok}$ the same test on $`F^3_{c^*}`$. By both parts of the lemma, the steps of $\Pi_3$ keep this invariant: after $i$ steps, the $\nu_a$ read the parent's register and the selected child's as one vector in $`\{0,q/2\}^\lambda`$, up to $iB'$. A step that opens a false key instead gives a collision in the hash of the string, which the cost of a move covers. So the parities pass down exactly, for $M$ moves per level, until the view is a leaf in world 2.

It remains to show that the bits which $\Pi_0$ hands to $`V_{\mathcal{L}}`$ are those of $`m^*`$. Suppose that $`y_i\ne m^*_i`$ in mode $i$. Plant a fingerprint dual $\vartheta$ for entry $i$ alone, and duals $\nu^0_a$ for the parities without entry $i$. Sliding along the chain shows that, on the final fingerprint, $\vartheta$ reads $`1-m^*_i`$, each $\nu^0_a$ reads some bit, and $`\nu_a-\nu^0_a-\Gamma_{ia}\vartheta`$ reads zero. The three errors total at most $`3MB'<q/4`$. With $\mathsf{Val}$, this gives

```math
\Gamma_{ia}=\mathrm{rd}(\nu_a^{0\top}F^3)+\sum_{k\ne i}\Gamma_{ka}m^*_k\bmod 2\quad\text{for all }a.
```

This test reads no $\nu_a$, so free them. Row $i$ of $\Gamma$ is then independent of the right side, and the test passes with probability $2^{-\lambda}$. As in part (b) of the base proof, it follows that $`V_{\mathcal{L}}`$ accepts $`m^*`$.

The bound on rivals has to free $`\mathsf{ky}_1`$, which the slot's keys now encrypt. But these keys have no cycle: $`\mathsf{ky}_1`$, the secrets $s^{l-1}$ and the earlier $`t_{l'}`$ are hidden under $t_l$; $t_l$ is hidden under the $s^l$, the later duals and $`t_*`$; and $`t_*`$ is hidden under the fingerprint duals. So for that bound we drop the parity test, free the keys from the last backward, once per level, and continue as in Theorem S. At the end, free both carriers, $`\mathsf{ky}_2`$, the fingerprint duals and $`t_*`$. What remains is what $\mathsf{TGen}$ plants, and $\mathsf{Extract}$ decrypts the slot. ∎

The history can be hidden as in item (3) of Section 4, with one more mask. Give each level a uniform block of $(n_L+1)\lceil\log_2q\rceil+2\lambda$ columns, which the reduction and $\mathsf{TGen}$ plant with message 0 under $t_l$, as one more of the slot's keys. The merger adds a fresh random binary combination of these columns to each $(a_i,b_i)$ before compressing, and step $i$ of $\Pi_3$ takes the coefficients of the combination as a further binary input, and recomputes the sum. Under the uniform string the $(a_i,b_i)$ are then within $M2^{-\lambda}$ of uniform, on average over the block, by the leftover hash lemma, and the new slot and $F^3$ are functions of them. Under planted keys the mask only adds noise in Lemma R(ii). A leaf's slot is its witness, and the merge that $\mathsf{Prove}$ ends with masks it.

Rate 1 for a single batch is due to Devadas, Goyal, Kalai and Vaikuntanathan and to [Paneth and Pass](https://eprint.iacr.org/2023/1394). Over repeated merges the former add a polynomial per level, as do Döttling, Malavolta and Paneth, whose string is also independent of $M$. These schemes extract without loss at a position fixed at setup, whereas Theorem R takes a late name, allows deletion and loses $32nD'$. Its proofs do not grow, but only because the depth has moved into the string: string and proof together are longer than those of Döttling, Malavolta and Paneth.

The additive term also includes the carriers. The base scheme's single carrier already has about $2^{78}$ bytes at $\lambda=128$ before the batch arguments are counted (Section L.2 of its page), and ours are larger. The rate nears 1 only for witnesses larger still. At this $\lambda$ the bounds are void: a batch proof of $2^{199}$ bits makes $L$ exceed $2^\lambda$, which breaks the base scheme's condition $\log_2T\le\lambda$ and puts the statistical term, at least $L2^{-\lambda}$, above 1.

## 6. Theorem T: several slots

One slot can lose the named witness to a single rival, which is why $\theta$ has to be so small. With $n_s$ slots it takes $n_s$ rivals in the same set, and we can afford to mark many more labels.

**Theorem T (size against loss; sketch).** Under the assumptions of Section 1, for $n_s\le n$ there is a scheme for $D-1$ levels of merging with the sizes and the bound in row T of the table. Its error is that of Theorem R with this $n_s$, plus $D'\varepsilon_F$.

**The lists.** Here a payload lists $W$, $W_1$, $W_2$ and each label's side in the clear, which is why the size depends on $n$. $\mathsf{Chk}$ tests that all three lists are strictly sorted and at most $n$ long, that $W$ is nonempty, and that each of its labels is in its side's list. The proof $\Pi$ ties $W_c$ to the child's payload, and $\mathsf{Verify}$ compares the list with its input and recomputes all fingerprints.

There are no tallies, the size bound is always $\mu=n$, and one carrier of $n$ blocks, as in Lemma K′, follows every label at once. Block $k$ belongs to the $k$-th label of $W$, and its source is that label's block in the child on its side. Spare blocks have the same source as block 1. This routing uses no secret, so the reduction can read the lists while the marks stay hidden.

**The slots.** The marked labels $\mathsf{Hi}$ are those on which an $(n_s+1)$-wise independent hash into $[0,1)$ falls below $\theta$. Its values have $\kappa\ge\lambda$ bits, and rounding $\theta$ down to that grid costs a statistical term. The string holds this hash under the leveled homomorphic encryption, tool (F) of the base proof. It also encrypts the bits of that tool's key $\mathsf{sk}$ under each $t_l$, in place of $`\mathsf{ky}_1`$. Slot $k$ keeps the witness of the $k$-th label of $W\cap\mathsf{Hi}$. Its source is the slot, in the child on that label's side, at the label's rank among the child's marked labels. If $W$ has fewer than $k$ marked labels, or that rank exceeds $n_s$, the source is slot 1 of child 1.

A source is named by $r_s=\lceil\log_22n_s\rceil$ bits. We assume (F) for each of them, as a function of the lists and $k$. $\mathsf{Chk}$ computes their encryptions under (F), and these are part of the statement of $\Pi_3$. Each ciphertext has a decryption program, a branching program of length $l_B$ in the bits of $\mathsf{sk}$. Attach a copy of the second bit's program to each sink of the first, and so on. This gives one program of length $r_sl_B$, whose sinks name the sources. A merge at level $l$ puts the $2n_s$ ciphertexts under $t_l$ at the sinks, with that of the default source at any sink left over, and runs the program backward, as for a selector: a state that reads a key bit encrypted as $C$, with successors $u_0$ and $u_1$, gets $u_0+C\mathsf{G}^{-1}(u_1-u_0)$.

The slots are compressed together as $n_sM$ bits, with margin $q/(16n_sM)$, and each has its own *slot fingerprint* under the same $J^3_i$, apart from the blocks' fingerprints $F^k$. Step $i$ of $\Pi_3$ raises bit $i$ of all $3n_s$ slots once. It switches each raised bit to $`t_*`$ for its slot's register, and those of the children also to $t_l$ for the selection. The chain ends by testing all $3n_s$ slot fingerprints, and each child's are tied to its payload. Lemma R holds with this margin if (F) has real keys, and part (ii) then says that bit $i$ of each new slot decrypts to the same value as bit $i$ of its source. The selection adds $r_sl_B$ noise terms, which is still $\mathrm{poly}(\lambda)$. A leaf has $`W=\{H(x)\}`$, its witness in slot 1, zeros in the other slots, and zero fingerprints for the carrier. The trapdoor includes the hash, and $\mathsf{Extract}$ decrypts the slot at the rank of $`w^*`$ in $W\cap\mathsf{Hi}$.

*Proof sketch of Theorem T.* Let $\mathsf{As}$ require $`w^*\in\mathsf{Hi}`$, which costs a factor $\theta$. In Lemma K′, let $\mathsf{bl}$ be the position of $`w^*`$ in $W$, and $\mathsf{ix}$ its position in the view's list, or 1 if it is not there. Let $\mathsf{Val}$ say that $`w^*`$ is in the view's list, among its first $n_s$ marked labels, and that the slot fingerprint at that rank has the parities of the attacker's slot for $`w^*`$. Let $\mathsf{Ok}$ ask the same of the child on the side of $`w^*`$, whose list is in the view. If the rank of $`w^*`$ in the child's list is at most $n_s$, the slot at that rank is the source of the slot for $`w^*`$, and the parities pass down as in Theorem R. The rank fails only if the child's list holds at least $n_s$ other marked labels. To bound that, drop the parity test, which leaves an event that reads only the reader and the hash itself. The keys still have no cycle, since $\mathsf{sk}$ is hidden under the $t_l$ and hides only the hash. So free the slots' keys from the last backward, as in Theorem R. Nothing then reads $\mathsf{sk}$, and we replace the keys and ciphertexts of (F) by uniform bits, at cost $\varepsilon_F$. Now the hash is independent of the run. Given $\mathsf{As}$, the failure has probability at most

```math
\left(\frac{en\theta}{n_s}\right)^{n_s}=\frac{1}{2D'}\qquad\text{at}\qquad\theta=\frac{n_s}{en(2D')^{1/n_s}}.
```

At most $D'$ lists are involved, so $`p_{\mathrm{ext}}\ge p_{\mathrm{acc}}\theta/2-\mathsf{err}`$. ∎

The masks of Section 5 hide the history here too, with the changes to the bound given in item (3) of Section 4. The children's lists and the sides count as part of the body, and each column of each block and each bit of each slot has its own mask, drawn independently of the others.

This is shorter than carrying all $n$ witnesses only when $M$ exceeds a polynomial in $\lambda$ and $n$.

## 7. A lower bound

Must the loss grow with the depth? It must for a scheme that simply keeps a few whole witnesses.

In the *slot model*, every proof in an honest run *holds* a set of at most $n_s$ labels, determined by the randomness of $\mathsf{TGen}$ and by the run so far. A leaf holds at most its own label, and a merge holds only labels that its inputs held. The extractor gets one run, and succeeds only if the proof holds $`w^*`$.

A witness that has been dropped cannot come back. So the experiment shuffles the statements into new sets again and again, and each time some sets have more surviving witnesses than slots.

**Proposition Lo (loss in the slot model).** Let $n_s\le n/2$, and let $\rho$ be a positive integer. Start with proofs for $K=\rho^2n^2$ true statements with distinct labels. In each of $\rho+1$ rounds, partition them uniformly into sets of $n$, merge each set, and delete down to a separate proof for each member. Then name a uniform statement and output its proof. In the slot model,

```math
p_{\mathrm{ext}}\le\frac{18n_s}{n\rho^{1/n_s}}.
```

*Proof.* Let $y$ be $n$ times the fraction of labels that their own proofs hold, and $y'$ its value a round later. The number of such labels in one set is within statistical distance $n^2/K$ of the binomial $\mathrm{Bin}(n,y/n)$, and at most $n_s$ labels survive the merge. A label can also return from another statement's proof that still holds it. There are at most $n_sK$ such pairs, and each meets with probability at most $n/K$. So

```math
\mathbb{E}[y'\mid\text{past}]\le\varphi(y)+2n_s/\rho^2,\qquad\varphi(y)=\mathbb{E}\min(\mathrm{Bin}(n,y/n),n_s).
```

The function $\varphi$ is concave, increasing, 1-Lipschitz and at most $n_s$. After the first round $y\le n_s\le n/2$, and in that range

```math
y-\varphi(y)\ge\Pr[\mathrm{Bin}(n,y/n)=n_s+1]\ge\gamma y^{n_s+1},\qquad\gamma=4^{-n_s}(n_s+1)^{-(n_s+1)}.
```

So each application of $\varphi$ raises $y^{-n_s}$ by at least $n_s\gamma$, and $\rho$ applications leave at most $(\rho n_s\gamma)^{-1/n_s}\le 16n_s\rho^{-1/n_s}$. By Jensen's inequality and the Lipschitz bound, the final mean of $y$ exceeds this by at most $2n_s/\rho$. And $`p_{\mathrm{ext}}`$ is at most that mean divided by $n$. ∎

The experiment is honest, so $`p_{\mathrm{acc}}=1`$, and a round uses $\log_2n+1$ levels. With $\rho=\lfloor D/(\log_2n+2)\rfloor-1$, the rounds take at most $D-1$ levels. Hence, for $n_s\le n/2$, $D\ge 3(\log_2n+2)$ and up to the negligible error,

```math
L_x\ge\frac{n}{18n_s}\left(\frac{D}{\log_2n+2}-2\right)^{1/n_s}.
```

At such depths, and for witnesses long enough that the slots dominate the size, Theorem R is within a factor $O(\log_2n)$ of the best loss in the model, and Theorem T within $O((\log_2n)^{1/n_s})$. The lower bound is false if what a proof holds may depend on the future, or if $n_s\ge n$.

The bound shows growth with the depth only for few slots. Merging $n$ statements into one set and naming a uniform one already gives $L_x\ge n/n_s$, as Farber Brodsky, Choudhuri, Jain and Paneth note for one slot (their Section 2.1), and our bound is the larger only when $D/(\log_2n+2)-2>18^{n_s}$. For $n_s\ge\ln 2D'$, Theorem T loses at most $2e^2n/n_s$.

## 8. Other routes and open problems

Guessing the named label loses $2^\kappa$. Guessing a side at each level loses $2^D$, which beats $32nD'$ for shallow trees: up to $D=20$ when $n=2^{11}$.

One could also put the labels in buckets and keep one hidden bucket's witnesses, as [our polylogarithmic ledger](../systems/ranked-records-ledger.md) does. We conjecture that this allows late names and deletion at any depth, with room for one bucket's witnesses and a loss equal to the number of buckets. But a merge that overfills a bucket is refused. This agrees with Proposition Lo, whose experiment must overfill a bucket unless there are enough of them to meet its bound.

If a test fixed before a trusted setup recognizes the bad statements, [fault extraction](../recursion/fault-extracting-pcd.md) needs no name, either at any depth under circular LWE (Theorem 18 there) or at a depth fixed at setup under plain LWE (Theorem 34).

Three questions remain.

1. Can a statement be named late with no cap on depth, and without buckets?
2. Can Theorem T have a size independent of $n$?
3. Does the lower bound hold when slots may store coded combinations of witnesses?
