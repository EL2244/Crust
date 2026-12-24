# What a random oracle alone gives for incremental proofs

A recursive proof verifies another proof inside a circuit, so that circuit has to compute the hash that makes the challenges. This leaves the random-oracle model. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the model has no succinct arguments for general circuits that call the oracle, and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show what can go wrong when a circuit computes the concrete hash. Recursive designs therefore assume extraction ([Chapter 7](../../07-recursion.md)). This page asks how far one can get with a random oracle that no circuit calls, and no other cryptography.

Recursion does two jobs. In [Valiant](https://doi.org/10.1007/978-3-540-78524-8_1)'s *incrementally verifiable computation* (IVC), anyone who holds a proof for $t$ steps of a computation can cheaply extend it to $t+1$. In *proof-carrying data* (PCD), proofs made by different parties are merged along a tree or graph, whose nodes must each satisfy a given *predicate*. We find one construction and two barriers.

- **Extending is possible** (Part I, Sections 2 to 7). A deterministic step of $s$ gates has IVC at cost $`\tilde O(s)\,\mathrm{poly}(k)\,2^{O(\log^{2/3}T)}`$, where $k$ is the security parameter and $T$ a known bound on the number of steps. That grows more slowly than any power of $T$. Every accepted proof can be extended, although a forged one may turn into a *waiver*, which passes for every later claim. Proofs are also *unique*: it takes very many queries, classical or quantum, to find any accepted proof but the honest one. The steps take no witnesses, and the proofs hide nothing.
- **Merging is limited** (Part II, Sections 8 and 9). Take short proofs that are *made apart*, by provers who know nothing of each other's statements. If they can always be merged, quickly and without a long key, into one that anyone checks with few queries and that is sound against provers limited only in their queries, then their statements have short certificates that need no oracle. Given a circuit lower bound, this asymptotically rules out any publicly verified PCD scheme that handles every predicate, is sound against provers with polynomially many queries and unlimited computation, and is *fully succinct*: neither merging nor verifying grows much with the work behind a proof.
- **Forgotten witnesses cannot be extracted** (Part III, Section 10). Given collision resistance, succinct IVC or PCD whose steps hash random witnesses into a short state has no black-box extractor.

The barriers concern classical algorithms. The construction and the merge barrier are asymptotic, and both are vacuous at real sizes. [Lean](../../lean/recursion/random-oracle-incremental-proofs) proves the construction's completeness and its uniqueness against classical queries, and, in finite models, the main probability bounds inside both barriers. The costs, the circuit sizes and the quantum bounds are argued on paper. Each result below names the Lean theorems that cover it.

## 1. The ideas

### Extending

Without recursion, we prove a block of steps by running it again. The folklore scheme cuts the run into windows of $\sqrt T$ steps and keeps one of [Micali](https://doi.org/10.1137/s0097539795284959)'s short hash-based proofs for each, at a cost of about $\sqrt T s$. To do better, we keep proofs for blocks of several lengths, like the digits of a counter. In base ten, after 2,345 steps, the whole proof would hold the following.

| Block length | Finished proofs | Steps that they cover | Proof in progress |
|-|-|-|-|
| 1,000 | 1 | 0 to 1,000 | 1,000 to 2,000 |
| 100 | 12 | 1,000 to 2,200 | 2,200 to 2,300 |
| 10 | 13 | 2,200 to 2,330 | 2,330 to 2,340 |
| 1 | 15 | 2,330 to 2,345 | none |

An update takes one step and does a little work on each proof in progress. When one of these is finished, it replaces ten proofs from the line below.

The catch is that the updater has no memory except the proof. Whatever a half-finished prover holds must travel in the proof, and if it holds the *trace*, the list of every gate value in its block, then the proof is about as long as the run. So we need a prover that takes nearly linear time and very little space. Theorem S gives one. It commits to nothing, because the start of a deterministic run already fixes the trace. Each of its messages is a sum over the steps, which one re-execution accumulates. That is enough for a chain of honest updaters (Theorem A).

But someone else's half-finished sum may be wrong, and then the proof will fail later, in honest hands. So the verifier must check unfinished work too. A partial sum is itself the result of a shorter deterministic run, and we prove it in the same way. Except with tiny probability, the protocol catches any message but the honest one. So everything in the proof has exactly one right value, and the verifier can hold an updater to it (Theorem B). Should a forgery ever pass and then fail to extend, the evidence of that failure is the waiver. The verifier accepts it for every later claim, true or false, and it is as hard to find as a forgery.

### Merging

Suppose that $K$ *makers* each prove one statement, knowing nothing of the others, and that the verifier of the merged proof makes far fewer than $K$ queries. For most makers, it then touches none of the oracle inputs that only their proof brings into the merge. We can let the merge read a table of invented answers at those inputs, and the verifier will not notice. The table is easy to describe: a proof of $p$ bits tells only about $p$ bits about the oracle, so rerunning the merge $O(p)$ times finds the inputs that matter.

A proof together with its table is thus a certificate that a circuit can check with no oracle. A certificate for a false statement would let a cheater fool the real verifier. The circuit's size depends on the cost of the merge, including the whole length of any key, but not on how long the maker worked. That is too good to be true if some function computable in time $2^{O(n)}$ needs nondeterministic circuits of exponential size, which is the lower bound that we assume (Corollary 2). Section 8 makes the argument for small constant completeness and soundness errors. For lists of statements, Appendix A allows any two errors whose sum stays noticeably below $1-v/K$, where $v$ counts the verifier's queries.

### Forgetting

The same trick removes the oracle from a randomly chosen window of a long chain. A prover runs that window on a private imitation of the oracle, and a verifier with far fewer queries than there are windows is unlikely to notice. An extractor that treats this prover as a black box learns no more about the window than the short state and proof that leave it. If the window hashed many more random witness bits than those can hold, the extractor cannot recover them, and any other witness would give a collision (Theorem E). This limits a way of proving security; the prover's statement is true. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) prove a barrier of this kind, in their Theorem 2, for proof systems with *structured oracle queries*, which can tell with noticeable probability whether a query was made earlier in the chain.

### The sizes

At $k=128$, our proof simply holds the trace for every $`T<2^{90}`$. With its constants set to 1 and field-size factors dropped, our bound on the cost of an update stays below that of rerunning everything only from $T=2^{1082}$. It stays below the cost of the folklore scheme, whose proofs are not unique, from about $2^{6060}$. For such long runs the error bound needs a larger $k$. Neither figure changes at $k=512$, which is enough for classical queries, or at $k=1024$, which is enough for quantum ones (Section 7). As for the merge barrier, take $2^{18}$ proofs of $2^{20}$ bits, merged and verified in time equal to their total length, by a verifier that makes at most $2^{12}$ queries. The barrier then needs soundness against $2^{124}$ queries, and the circuit that it gives has more than $2^{124}$ gates, far more than any real maker's work (Section 9). So these two results tell us about the model, and only Part III bears on a shielded ledger, for proofs carried across many blocks (Section 11).

## 2. Part I: model and results

Put $`B=\{0,1\}`$. The oracle $\mathcal O$ gives each input $y$, which we call a *point*, an independent uniform answer. A long answer is read in blocks $\mathcal O(y,1),\mathcal O(y,2),\ldots$, and reading a block counts as a query at $y$.

The *step* $F:B^n\to B^n$ is a circuit of $s$ NAND gates, with no oracle gate. Its outputs must be $n$ distinct gates, which the verifier checks and which $2n$ extra gates can always arrange. A triple $(z_0,z,t)$ claims that $F^t(z_0)=z$. An IVC scheme is a pair of deterministic oracle algorithms, each of which takes $F$, such a triple and a proof $\Pi$. The verifier V accepts or rejects, and the updater U outputs a proof for the next step. The *honest proofs* are the empty proof $\Pi_0$ and $`\Pi_{t+1}=\mathrm U(F,(z_0,F^t(z_0),t),\Pi_t)`$.

Fix a security parameter $k\ge 6$, put $\varepsilon=2^{-k}$, and choose a base $L=2^\lambda\ge 2$ for the counter. Let $l$ be the number of levels: in Theorem S the run has $T=L^l$ steps with $l\ge 1$, and in Theorems A and B we put $l=\lceil\log_L(t+1)\rceil$ at time $t>0$. The costs depend on four quantities, which Sections 3 and 5 define exactly.

| Quantity | Size |
|-|-|
| Number of messages | $`R=O(4^l\,l^3\lambda\log\log(kL))`$ |
| Length of a message | $w=O((kL+k^2l)^4L^2s)$ |
| Depth of the circuit that is summed to give a message | $`\delta^*=O(l^2\log\log k+\log(l\lambda))`$ |
| Bits in a field element | $\beta=O(k+l\lambda)$ |

We count bits and RAM steps, up to a factor $\mathrm{poly}(\beta,\log s)$.

The core is an interactive proof that needs no oracle. It is *unambiguous*: even when the statement is true, a prover who departs from the honest messages is caught.

**Theorem S (streaming proof).** For $T=L^l$, the statement $F^T(z_0)=z$ has a public-coin interactive proof with $R+1$ messages of length $O(w)$. It is perfectly complete. It is sound and unambiguous with error $\varepsilon$ per challenge (it is *tight*, in the sense of Section 3), and so with error $2R\varepsilon$ in all. The prover computes each message in one re-execution of $F^T$, and takes time $`O(TR\delta^*w)`$ and space $`O(\delta^*w)`$ altogether. The verifier takes time $`O(R\delta^*w)`$.

**Theorem B (unique IVC).** There are U and V with the following properties.

1. *Every accepted proof extends.* For all $\mathcal O,F,z_0,z,t,\Pi$, V accepts $(z_0,z_0,0)$ with the empty proof, and if it accepts $(z_0,z,t)$ with $\Pi$, then it accepts $(z_0,F(z),t+1)$ with the output of U.
2. *Only the honest proof can be found.* An algorithm of any running time, with $q$ queries and advice independent of $\mathcal O$, outputs an accepted $(F,z_0,z,t,\Pi)$ with $(z,\Pi)\ne(F^t(z_0),\Pi_t)$ with probability at most $(q+v)\varepsilon$. For quantum queries the bound is $8(2q+2v+1)^2\varepsilon$. Here $v$ is the number of points that V queries, at the largest $t$ that the algorithm outputs.
3. *Costs.* We have $v=O(l^2LR^2)$ and $|\Pi|=O(l^2LR^2w)$. V takes time $O(l^2LR^3w)$, and U takes $O(\omega)$ times that, where $`\omega=2^{l(l+1)}\,O(l^3\lambda\log\log(kL))^l`$.

The factor $\omega$ is the price of proving unfinished work, and it disappears if we ask for less.

**Theorem A (honest chains).** If item 1 is required only for the honest proofs $\Pi_t$, and item 2 only for outputs with $z\ne F^t(z_0)$, then there is a scheme in which $|\Pi|$ and the times of V and U are all $O(lLR^2w)$, and $v=O(lLR)$.

It remains to choose the base. A large base makes the messages long, since $w$ grows as a fixed power of $L=2^\lambda$. A small one makes many levels, since $l\lambda\approx\log_2T$, and $R$ grows roughly as $4^l$ and $\omega$ as $2^{l^2}$. So we balance $\lambda$ against $l$ for Theorems S and A, and against $l^2$ for Theorem B.

**Corollary 1 (choosing the base).** In both parts, the bound for the time of Theorem S's prover is $T$ times the one stated.

- (a) Let $\lambda=\lceil\log_2k\rceil$. Then one bound $`s\,\mathrm{poly}(k,\log s)`$ holds for all costs of Theorem B when $t\le k^{\sqrt{\log_2k}}$, and for all costs of Theorems A and S when $t\le k^{\log_2k}$.
- (b) If a bound $T\ge t$ is known, the costs are $`s\,\mathrm{poly}(k,\log s)`$ times $2^{O(\log^{2/3}T)}$ for Theorem B, and times $2^{O(\log^{1/2}T)}$ for Theorems A and S.

For a length that is not a power of $L$, Theorem S is applied to a chain of fewer than $lL$ runs, and V reruns any single steps itself. The corollary is argued in Section 7.

**In Lean.** The development defines these protocols with the parameters of Section 3, over any large enough field of characteristic 2, and treats classical queries.

- *Theorem S.* The protocol is tight with error $\varepsilon$, and has at most $R+1$ messages and $2R$ challenges (`Par.step_prot_tight`). A message fits in $w$ field elements (`Par.step_prot_size`). The total error is at most $2R\varepsilon$ (`Par.step_prot_error`).
- *Theorem B.* Item 1 is `Par.ivc_complete`; in addition, the honest proof is accepted and is never a waiver (`Par.honest`). Item 2 is `Par.ivc_unique`, stated for outputs with $`t<L^l`$ and with $v$ given by the explicit count $`v_0=2lR\,(2L+1+l(2(R+1)L+1))`$. `Par.ivc_unique_all` lets the attacker choose $n$ and $s$ as well. For item 3, Lean proves the counting statements: V's verdict uses at most $2v_0+4lR$ queries (`Par.v_count`), and the records, their lengths and the micro-steps of an update obey the bounds of Section 6 (`Stk.records_le`, `Par.rec_size`, `Par.mid_le`).
- *Theorem A.* Honest proofs are accepted (`Par.tiled_native`), and a false $z$ with $`t<L^l`$ is accepted with probability at most $(q+4lLR)\varepsilon$ (`Par.tiled_sound_par`).

Item 1 is meaningful only in combination with item 2. Because of the waiver rule, any method of checking records satisfies it, and a verifier that rejects every record ends up accepting every value (`Sch.reject_all`). One concrete setting: with $k=512$ and $L=2^{91}$, item 2 limits an attacker making $2^{256}$ classical queries to success probability at most $2^{-255}$ on every run of fewer than $2^{1092}$ steps (`ivc_unique_512`).

In Lean, U and V are functions that carry no running time or space, and the stream queries of Section 5 are not computed: their existence is proved and they are then chosen. A verifier that repeated the entire computation would also satisfy items 1 and 2. Lean proves that the batch protocol's verifier depends on the step only via the map $\eta$ of Section 4 (`Sys.batch_free`). That our verifier is faster is argued on paper, as are Corollary 1 and the quantum bound.

## 3. Tight protocols and tools

### Tightness

Think of sumcheck. The verifier starts with a claim about a large table, which it never reads, and ends with a simpler claim about the same table. In each round exactly one polynomial is correct. If the prover P sends any other, whether to defend a false claim or on a whim, then all but a few challenges leave it with a false claim to defend. *Tightness* is this property in general: soundness and unambiguity, both round by round. The first half is the round-by-round soundness of [Canetti et al.](https://eprint.iacr.org/2018/1004), who prove it for sumcheck and for the layer-by-layer protocol that Section 5 follows. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) show that hash-based arguments compiled from oracle proofs with this soundness resist quantum queries.

A *fragment* is a piece of a public-coin protocol about a *reference* $x$, a table that V does not read. Its messages have fixed formats, its challenges are uniform strings of fixed length, and V ends by rejecting or with a claim about $x$. The fragment is *tight* for a predicate Good if we can specify two things. For each Good $x$ there are *prescribed* messages, which are functions of the input, $x$ and the challenges so far. For each $x$ and each prefix of a transcript there is a set Bad of values for the next challenge, of density at most $\varepsilon$. These must satisfy two conditions.

- If $x$ is Good and all messages are prescribed, the transcript is called *ok*. Then V does not reject, and its claim is true.
- Any other transcript is *doomed*. Then, unless some challenge lies in its Bad set, V rejects or its claim is false.

In a *closed* protocol the statement fixes the reference, and V decides for itself. It accepts an ok transcript, and rejects a doomed one that has no Bad challenge.

**Composition.** A reference exists only in the analysis, so we may give a sub-fragment a reference that nobody ever computes. Fix the outer reference. After an ok prefix, each sub-fragment starts with a Good reference, and we use its Bad sets. After a doomed prefix, our proof names a *case*. In that case the next sub-fragment either starts with a reference that is not Good, and we use its Bad sets, or it is *irrelevant*, and we need nothing from it. The case may also give any other challenge one Bad set, outside which a named case holds. Once a challenge has been Bad or V has rejected, all later Bad sets are empty.

Cases and references are functions of the outer reference and the prefix, fixed before the challenge that they serve. So each challenge has just one Bad set, and $\varepsilon$ does not grow. The whole is tight if ok transcripts pass and the last case is always "the claim is false".

**Lemma 1 (Fiat–Shamir; standard).** Take a closed protocol that is tight for "the statement $\mathcal X$ is true". Let each challenge be the value of $\mathcal O$ at an injective encoding of $\mathcal X$ and all earlier messages and challenges, and let the proof $\pi$ be the list of messages. A *break* is an accepted $(\mathcal X,\pi)$ in which $\mathcal X$ is false or $\pi$ is not prescribed. With $q'$ queries, the verifier's included, a break is found with probability at most $q'\varepsilon$, or $8(2q'+1)^2\varepsilon$ if the queries are quantum.

*Proof.* A point $y$ encodes a statement and a prefix, so it determines a set $\mathrm{Bad}(y)$ that does not depend on $\mathcal O$. Mark $y$ if $\mathcal O(y)\in\mathrm{Bad}(y)$. Points are marked independently, each with probability at most $\varepsilon$, and verifying a break queries a marked point. This gives the classical bound. By Lemma 2.1 of [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916), $q''$ quantum queries to such marks find a marked point with probability at most $8\varepsilon(q''+1)^2$. On a finite domain, two such queries simulate one to $\mathcal O$. ∎

Lean proves the classical bound, on any domain (`FS.fiat_shamir_sound`).

### Parameters

Fix a bound $l$ on the number of levels.

| Symbol | Value | Role |
|-|-|-|
| $e$ | $kL+4k^2l$ | A cheater is made to lie about more than $e$ rows |
| $\Delta$ | The least power of 2 with $\Delta\ge 2Le$ | Length of a checksum |
| $`a^*`$ | The least multiple of $\lambda$ with $`2^{\lfloor a^*/2\rfloor}\ge(e+1)^2`$ | A table of up to $`2^{a^*}`$ rows is sent whole |
| $w$ | $`2^{a^*}(L+1)s`$ | Most field elements in a message |
| $k'$ | $\lfloor\log_2(4k)\rfloor$ | Degree of a hash |
| $D$ | $l\lambda k'^2$ | Degree of a weight in a sum |
| $\beta$ | The least $2\cdot 3^i$ with $\beta\ge l\lambda$ and $2^\beta\ge 2^k(D+\Delta+2)$ | Bits in a field element |

These satisfy $`L\Delta<2^{a^*}<4L(e+1)^4`$ (`par_bounds` in Lean). For $\beta$ of this form, $K=\mathrm{GF}(2)[\xi]/(\xi^\beta+\xi^{\beta/2}+1)$ is a field, with basis $\xi_i=\xi^{i-1}$, and any $D+\Delta+2$ of its elements have density at most $\varepsilon$. A polynomial is sent as its values at the first elements of $K$.

### Tables and checksums

A *table* $u$ maps $B^a$, with $a\le l\lambda$, to vectors over $K$, which are its rows. The distance between two tables is the number of rows in which they differ. The multilinear extension of $u$ is $\hat u(\rho)=\sum_y\mathrm{eq}(\rho,y)u(y)$, where $\mathrm{eq}(\rho,y)=\prod_i(1+\rho_i+y_i)$. A *point claim* $(\rho,\zeta)$ on $u$ says that $\hat u(\rho)=\zeta$.

Read a row's index $y$ as the field element $\langle y\rangle=\sum_iy_i\xi_i$. Our checksum is the Reed–Solomon *syndrome*

```math
\mathrm{syn}(u)=\Big(\sum_y\langle y\rangle^i\,u(y)\Big)_{i<\Delta},\qquad 0^0=1.
```

Vandermonde matrices are invertible, so syn is onto if $2^a\ge\Delta$, and we have:

**(Dist)** Distinct tables with the same syndrome differ in more than $\Delta$ rows (`syn_dist` in Lean).

To check a syndrome by sumcheck, we need the powers of $\langle y\rangle$ as polynomials of low degree in the bits of $y$. Squaring is linear in characteristic 2, so the linear form $`\ell_\gamma(y)=\sum_iy_i\xi_i^{2^\gamma}`$ on $K^a$ equals $\langle y\rangle^{2^\gamma}$ on $B^a$. Hence

```math
\mathrm{Syn}_\mu(y)=\prod_{\gamma<\log_2\Delta}\big(1+\mu^{2^\gamma}\ell_\gamma(y)\big)
```

equals $`\sum_{i<\Delta}\mu^i\langle y\rangle^i`$ on $B^a$, although its degree in $y$ is at most $\log_2\Delta$.

### Three fragments

**LIN$`(u,W,\zeta)`$** turns a weighted sum of rows into a point claim. The *weight* $W$ is a polynomial on $K^a$ of degree at most $D$, which V evaluates, and Good means that $`\sum_{y\in B^a}W(y)u(y)=\zeta`$. Run sumcheck on $W\hat u$, coordinate 1 first, with challenges $\rho_1,\ldots,\rho_a$. At the end P sends $\zeta'=\hat u(\rho)$, V checks $W(\rho)\zeta'$ against the current value, and the claim is $(\rho,\zeta')$. This is tight, where Bad is the set of at most $D+1$ values at which a wrong polynomial agrees with the true one.

**Mix** joins several such sums over one table. After a challenge $\mu\in K$, the claims $\sum_yW_i(y)u(y)=\zeta_i$, for $0\le i\le\Delta+1$, become one claim with weight $\sum_i\mu^iW_i$ and value $\sum_i\mu^i\zeta_i$. If one of them is false, Bad is the set of roots of a nonzero polynomial.

**SC$`(Y,C,b,\theta,\zeta)`$** is sumcheck for a sum $`\sum_t\theta(t)\,C(Y(t))`$, entered after $b$ rounds have already been done. Here $Y$ is a table on $B^m$, with coordinate 1 least significant, and $C$ is a map of degree at most 2. The weight is a *tensor* $`\theta=(\theta_{i0},\theta_{i1})_{i\le m}`$, which has one factor for each bit of $t$: we write $`\theta_I(t)=\prod_{i\in I}\theta_{i,t_i}`$ and $`\theta(t)=\theta_{\le m}(t)`$. The tensor $\theta[i:X]$ is $\theta$ with $(1+X,X)$ at position $i$. Good means that $\Xi_b(Y,C,\theta)=\zeta$, where

```math
\Xi_b(Y,C,\theta)=\sum_{t_{>b}}\theta_{>b}(t)\,C\Big(\sum_{t_{\le b}}\theta_{\le b}(t)\,Y(t)\Big).
```

Each round moves one more bit of $t$ inside $C$. For $i=b+1,\ldots,m$, P sends the polynomial $p(X)=\Xi_i(Y,C,\theta[i:X])$, of degree at most 2. V checks that $`\theta_{i0}p(0)+\theta_{i1}p(1)=\zeta`$, draws a challenge $\alpha\in K$, and sets $\theta:=\theta[i:\alpha]$ and $\zeta:=p(\alpha)$. At the end P sends $\zeta'=\sum_t\theta(t)Y(t)$, V checks that $C(\zeta')=\zeta$, and the claim is that this sum is $\zeta'$. If $b=0$, that is a point claim on $Y$.

SC is tight. The true $p$ has $`\theta_{i0}p(0)+\theta_{i1}p(1)=\Xi_{i-1}(Y,C,\theta)`$, so a prover with a false $\zeta$ must send another polynomial, just as one who deviates does. Bad is the set of at most 2 values at which the two agree. A false last $\zeta$ forces a false $\zeta'$. Lean proves the tightness of all three fragments (`lin_tight`, `mix_lin_tight`, `sc_tight`).

### Folding without losing distance

We will shrink a table by *folding* it: cutting it into $L$ slices and taking a random linear combination of them. A table that is far from what the prover says about it must stay far. Write two slices side by side, as one table with twice as many columns. For any $e'\le\Delta/3$, if that table is more than $e'$ away from what the prover says, then so is almost every combination of the two slices.

**Lemma 2 (lines; standard).** Let $3e'\le\Delta\le 2^a$. Suppose that no pair of tables $(g_0,g_1)$ with syndromes $(\chi_0,\chi_1)$ is within distance $e'$ of the table $(u_0,u_1)$. Then, for all but at most $e'+1$ values $\alpha$, no table with syndrome $(1+\alpha)\chi_0+\alpha\chi_1$ is within $e'$ of $u(\alpha)=(1+\alpha)u_0+\alpha u_1$.

*Proof.* By subtracting a pair with these syndromes, we may take $\chi_0=\chi_1=0$. Call $\alpha$ exceptional if a table of syndrome 0 is within $e'$ of $u(\alpha)$. Given two exceptional values, subtract the pair of syndrome 0 whose line passes through their two nearby tables. Now $u(\alpha)$ has at most $e'$ nonzero rows at these two values, so $(u_0,u_1)$ has $N\le 2e'$ nonzero rows, and $N>e'$ by hypothesis. At any exceptional $\alpha$, the nearby table has at most $3e'$ nonzero rows, so it is 0 by (Dist), and $u(\alpha)$ vanishes on at least $N-e'$ of the $N$ rows. Each of these rows vanishes for at most one $\alpha$. So there are at most $N/(N-e')\le e'+1$ exceptional values. ∎

In Lean this is `line_lemma`, and `fold_lemma` applies it at each challenge of a fold.

But writing the slices side by side can itself lose distance. If each slice has a wrong row in the same position, then $L$ wrong rows become one. So we first shuffle the rows within each slice. The shuffle will appear in weights and must have low degree, so we build it from polynomial hashes.

**Hashes.** A challenge $`\vartheta=\sum_{N<4k}\vartheta_NX^N\in K[X]`$ gives the $4k$-wise independent function $`h(y)=(\mathrm{Tr}(\xi_i\vartheta(\langle y\rangle)))_i`$, with up to $\beta$ uniform output bits; Tr is the field trace to $\mathrm{GF}(2)$. Bit $i$ extends to the polynomial

```math
\sum_{\gamma<\beta}\sum_{N<4k}(\xi_i\vartheta_N)^{2^\gamma}\prod_{\gamma'}\ell_{\gamma+\gamma'}(y),
```

where $\gamma'$ runs over the positions of the ones in the binary expansion of $N$. Its degree is at most $k'$.

**Shuffles.** For $`a'\ge a^*+\lambda`$, write an element of $B^{a'}$ as $(d,\sigma,\tau)$, where $d\in B^\lambda$ names the slice and $\sigma$ has $\lfloor(a'-\lambda)/2\rfloor$ bits. A *shuffle* is two Feistel rounds. A single challenge, a pair of polynomials, gives two independent hashes $(h_1,h_2)$, and the permutation is $\kappa(d,\sigma,\tau)=(d,\sigma',\tau')$, with

```math
\tau'=\tau+h_1(d,\sigma),\qquad\sigma'=\sigma+h_2(d,\tau').
```

Both $\kappa$ and $\kappa^{-1}$ extend to polynomial maps of degree at most $k'^2$. Whenever a hash or a shuffle appears in a weight, we mean these extensions.

The next lemma says that a shuffle puts few wrong rows side by side, and that a hash which keeps one row in $L$ is unlikely to miss all of $kL$ wrong rows.

**Lemma 3 (shuffling and sampling).**

- (i) Let $E\subseteq B^{a'}$ have $N\le e+1$ elements. The probability that $\kappa(E)$ has fewer than $N-4k^2$ distinct values $(\sigma',\tau')$ is at most $\varepsilon$.
- (ii) Let $E\subseteq B^\lambda\times B^a$ have at least $kL$ elements. The probability that no $(h(y),y)$ lies in $E$ is at most $\varepsilon$.

*Proof.* (i) In that event, more than $4k^2$ elements share their $(\sigma',\tau')$ with another element, which must have a different $d$. An element is determined by its two labels $(d,\sigma)$ and $(d,\tau')$, so one kind of label takes more than $2k$ values on these elements. On those labels, the colliding pairs form a graph with no loop and no isolated vertex, which therefore contains a forest of $k$ edges.

Fix $k$ pairs that form a forest on the labels $(d,\sigma)$. That each pair agrees in $\tau'$ is $k$ independent conditions on at most $2k$ values of $h_1$, and has probability at most $`2^{-k\lfloor a^*/2\rfloor}\le N^{-2k}`$. Given $h_1$, the same holds for the labels $(d,\tau')$, with $\sigma'$ and $h_2$. A union bound gives $2\binom{N^2/2}{k}N^{-2k}\le 2(2.72/(2k))^k\le\varepsilon$.

(ii) Keep $kL$ elements of $E$, of which $N_y$ lie over $y$. The hash hits one over $y$ with probability $N_y/L$, and these probabilities sum to $k$. The first $4k$ sums of inclusion–exclusion are the same as for independent hits. So by the Bonferroni inequalities, the probability of no hit is at most $\exp(-k)+k^{4k}/(4k)!\le 0.37^k+0.22^k\le\varepsilon$. ∎

Lean proves both parts for these hashes (`first_shear_inst`, `second_shear_inst`), and calls a Feistel round a shear.

## 4. The batch protocol

To prove one long run, we prove many shorter runs at once. The recursion and its case analysis follow the elegant protocol of [Chen, Hong, Kalai and Xi](https://eprint.iacr.org/2026/1287), which builds on a line of work begun by [Reingold, Rothblum and Rothblum](https://doi.org/10.1145/2897518.2897652). We arrange it so that it is tight and its prover can stream.

Suppose that each row of a table claims the start and end of a run of $L^j$ steps. Cutting every run at $L-1$ midpoints gives $L$ times as many runs, each $L$ times shorter. P cannot afford to send the table of ends and midpoints, so it sends only the syndrome, and proves the shorter runs recursively. The part of the syndrome that covers the ends is checked separately, so take that part to be right.

Now let a single row be false. At most one table within distance $e$ of the true midpoints has the syndrome that P sent. If there is one, P is in effect committed to it. It contains an invalid short run, so the recursion ends in a claim that is false of it. Either way, no table near the truth agrees with all that P has said. One lie has become more than $e$.

That many lies can be caught by sampling. We fold the table of midpoints until it is small enough to send, keeping nearly all the distance. V then picks one row in $L$ of what P sends. These rows depend on only one in $L$ of the original runs, and a second recursive call checks them. So one call has shorter runs and more of them, and the other has fewer runs of the same length.

### What a call claims

A *configuration* $c\in K^s$ holds all the gate values of one step, and $\mathrm{out}(c)$ is its $n$ outputs. Let $c'$ be meant to follow $c$, so that the inputs $\psi,\psi'$ of gate $i$ are among $\mathrm{out}(c)$ and the earlier entries of $c'$. Put

```math
\eta(c_*,c,c')_i=c_*c'_i+c_*^2+\psi\psi'.
```

With the flag $`c_*=1`$, this vanishes when the gate computes NAND. The flag also makes $\eta(0)=0$, so that rows of zeros pass. For every $c\in K^s$, Boolean or not, exactly one $c'$ has $\eta(1,c,c')=0$, and we call it $F(c)$. It is Boolean if $\mathrm{out}(c)$ is, and then $\mathrm{out}(c')=F(\mathrm{out}(c))$.

Fix a segment of $2^m$ steps, where $m=j_0\lambda$ and $`0<j_0\le l`$. The fragment $\mathrm{Batch}(j,\iota,\Phi,\Gamma)$ has a reference $x=(x',x''):B^a\to K^{2s}$, with $a$ a multiple of $\lambda$, and it outputs a point claim on $x$. Row $y$ is *valid* if $x''(y)=F^{L^j}(x'(y))$. The *midpoint table* $M_x$ has $L+1$ blocks of columns: block $`d<L`$ is $F^{dL^{j-1}}(x')$, and block $L$ is the claimed end $x''$. The other arguments are as follows.

- The injection $\iota:B^a\to B^{m-j\lambda}$ places the rows in time: row $y$ stands for the $L^j$ steps from time $\iota(y)L^j$. It is kept as a list $`\iota_1\circ\cdots\circ\iota_\nu`$ of the shuffles and samples made so far, and is the identity if $\nu=0$.
- $\Phi$ is a point claim on $M_x$. It carries the sampled rows into the second recursive call.
- $`\Gamma=(\theta,\zeta_\Gamma)`$ claims that $`\sum_t\theta(t)\,\mathrm{row}_t=\zeta_\Gamma`$, where $`\mathrm{row}_t=(c_t,F(c_t))`$ and $c_t$ is the configuration at time $t$ on the runs from the $x'(y)$. It occurs only with $\nu=0$, and Section 5 uses it to prove sums.

Either claim may be absent, which we write as $\bot$. Good means that all rows are valid and that $\Phi$ and $\Gamma$ are true.

For any table $N$ of $L+1$ blocks, write $\partial N=(N_0,N_L)$ for its two ends, and $`N^+(d,y)=(N_d(y),N_{d+1}(y))`$ for its table of shorter runs, with $d\in B^\lambda$ read as a number. These are placed in time by $\iota^+(d,y)=(d,\iota(y))$, the list of the maps $\mathrm{id}\times\iota_i$. Since $F$ is deterministic, we have:

**(Split)** If $\partial N=x$ and all rows of $N^+$ are valid, then $x$ is valid, $N=M_x$, and the runs of $N^+$ are those of $x$. If $x$ is valid, so is $M_x^+$.

### The three cases

**Base** ($j=0$). The runs are single steps, so one sumcheck can test all their gates. We run it with the rows in time order, for the streaming prover's sake, and then carry its claim back through the maps one at a time. Let $u_i$ be the table on the domain of $\iota_i$ (on $B^m$ for $i=0$) that is $(1,x(y))$ at $`\iota_{i+1}\cdots\iota_\nu(y)`$ and 0 elsewhere.

1. After a challenge $\rho'\in K^m$, $`\mathrm{SC}(u_0,\eta,0,(1+\rho'_i,\rho'_i)_i,0)`$ gives a claim $(\rho,\zeta)$ on $u_0$.
2. If $\Gamma$ is present, then after a challenge $\mu$ the next $(\rho,\zeta)$ comes from LIN on $u_0$, with weight $\mathrm{eq}(\rho,\cdot)+\mu\hat\theta$ and value $`\zeta+\mu(\sum_t\theta(t),\zeta_\Gamma)`$.
3. For $i=1,\ldots,\nu$, the next $(\rho,\zeta)$ comes from $\mathrm{LIN}(u_i,\mathrm{eq}(\rho,\iota_i(\cdot)),\zeta)$.
4. V checks that $\zeta$ has the form $(1,\zeta')$, and outputs $(\rho,\zeta')$.

**Small** ($j>0$ and $`a\le a^*`$). There are few rows, so P sends $N=M_x$ whole, and V checks $\Phi$ on $N$. They run $\mathrm{Batch}(j-1,\iota^+,\bot,\Gamma)$, and V checks its claim on $N^+$. After a challenge $\rho\in K^a$, the output is $(\rho,\widehat{\partial N}(\rho))$.

**General** ($j>0$ and $`a=a^*+r\lambda`$ with $r>0$).

1. *Checksum.* P sends $\chi=\mathrm{syn}(M_x)$.
2. *Shorter runs.* $\mathrm{Batch}(j-1,\iota^+,\bot,\Gamma)$ gives a claim $((\rho',\rho),\zeta)$, with $\rho'\in K^\lambda$. P sends $Z=\hat M_x(\rho)$, and V checks that $`\sum_d\mathrm{eq}(\rho',d)(Z_d,Z_{d+1})=\zeta`$. Put $f=M_x$. What P has said about $f$ is the syndrome $\chi'=\chi$ and the point claims $`\Psi=\{(\rho,Z),\Phi\}`$.
3. *Fold.* Stages $i=1,\ldots,r$ fold $f$ down to a table on $`B^{a^*}`$. In stage $i$, $f$ is a table on $B^{a-(i-1)\lambda}$.
   - The challenge is a shuffle $\kappa_i$, which gives the slices $f_d(y)=f(\kappa_i^{-1}(d,y))$. P sends every $\chi_d=\mathrm{syn}(f_d)$.
   - Mix joins the one or two claims $(\rho^0,\zeta^0),(\rho^1,\zeta^1)$ of $\Psi$ with $\mathrm{syn}(f)=\chi'$. Then LIN runs on $(d,y)\mapsto f_d(y)$ with weight $`(\mathrm{eq}(\rho^0,\cdot)+\mu\,\mathrm{eq}(\rho^1,\cdot)+\mu^2\,\mathrm{Syn}_\mu)\circ\kappa_i^{-1}`$, less the term of an absent claim. It gives $((\alpha_i,\rho),\zeta)$, with $\alpha_i\in K^\lambda$.
   - Put $f:=\sum_d\mathrm{eq}(\alpha_i,d)f_d$, $\chi':=\sum_d\mathrm{eq}(\alpha_i,d)\chi_d$ and $`\Psi:=\{(\rho,\zeta)\}`$.
4. *Sample.* P sends $f$, and V checks $\Psi$ on it. After a challenge $\mu$, V checks that $`\sum_y\mathrm{Syn}_\mu(y)f(y)=\sum_i\mu^i\chi'_i`$. The next challenges are a hash $`h:B^{a^*-\lambda}\to B^\lambda`$ and then $`\rho\in K^{a^*-\lambda}`$. V computes the value $\zeta$ at $\rho$ of the extension of $y\mapsto f(h(y),y)$, and puts $\Phi'=((\alpha_1,\ldots,\alpha_r,\rho),\zeta)$.
5. *Fewer runs.* Shuffle and sample $x$ in the same way. For $i\le r$, let $\varphi_i=\mathrm{id}\times\kappa_i^{-1}$ on $B^a$, fixing the first $(i-1)\lambda$ coordinates. Let $`\varphi_{r+1}=\mathrm{id}\times(y\mapsto(h(y),y))`$, fixing the first $r\lambda$, and put $x_i=x\circ\varphi_1\cdots\varphi_i$. Then $`\mathrm{Batch}(j,\iota\circ\varphi_1\cdots\varphi_{r+1},\Phi',\bot)`$ gives a claim $(\rho,\zeta)$ on $`x_{r+1}`$. Insert $0^\lambda$ into $\rho$ after its first $r\lambda$ coordinates, and put $`\kappa_{r+1}(d,y)=(d+h(y),y)`$. In the next weight, the factor $\mathrm{eq}(0,d+h(y))$ will then select the sampled rows.
6. *Return.* For $i=r+1,\ldots,1$, the next $(\rho,\zeta)$ comes from $`\mathrm{LIN}(x_{i-1},\mathrm{eq}(\rho,(\mathrm{id}\times\kappa_i)(\cdot)),\zeta)`$. Before the last of these, Mix joins in the claims $\mathrm{syn}(x)=\partial\chi$, which adds $`\mu\,\mathrm{Syn}_\mu`$ to the weight and ties blocks $0$ and $L$ of the checksum to $x$. The output is the last $(\rho,\zeta)$.

**Lemma 4 (batching).** Batch is tight.

*Proof.* We induct on $2j+a/\lambda$, which each recursive call lowers by 1. All weights have degree at most $D$, since $`\log_2\Delta<a^*<m`$ whenever General runs.

*Base.* The references are the $u_i$. If a row is invalid, Bad for $\rho'$ is the zero set of the nonzero multilinear map $\rho'\mapsto\sum_t\mathrm{eq}(\rho',t)\eta(u_0(t))$, of density at most $m/|K|$. Outside it, SC starts not Good. If $x$ is valid, then $\Gamma$ is exactly the claim on $u_0$ that step 2 mixes in, and if that is false, SC is irrelevant. The remaining steps carry a claim along by $`\hat u_{i-1}(\rho)=\sum_y\mathrm{eq}(\rho,\iota_i(y))u_i(y)`$ and $`\hat u_\nu=(1,\hat x)`$.

*Small.* If $\partial N\ne x$, only the last challenge matters, and Bad is where the two extensions agree. Otherwise the call has reference $N^+$. By (Split), that is Good exactly when $N=M_x$, $x$ is valid and $\Gamma$ is true. V checks $\Phi$ itself.

*General, steps 1 and 2.* Put $M=M_x$, and let $f$ always denote the true fold of $M$. A table *fits* if it has syndrome $\chi'$ and meets the claims $\Psi$. We say that $\mathrm{Far}(e')$ holds if no fitting table is within $e'$ of $f$. After step 1 there are three cases.

- (a) $\partial\chi\ne\mathrm{syn}(x)$. Then only the Mix of step 6 and the last LIN, with reference $x$, matter.
- (b) Otherwise, let $`M^*`$ be the table with syndrome $\chi$ within $e$ of $M$. By (Dist) it is unique, and $`\partial M^*=x`$. If there is no such table, or $\Phi$ is false on it, then step 2 is irrelevant and $\mathrm{Far}(e)$ holds.
- (c) Otherwise, step 2 has reference $`M^{*+}`$. By (Split), that is Good exactly when $x$ is Good and $\chi$ is prescribed. If the call ends doomed, a $Z$ that passes differs from $`\hat M^*(\rho)`$, so $`M^*`$ does not fit. If it ends ok, then $`M^*=M`$, and $Z$ is either prescribed or false of $`M^*`$.

So outside case (a), step 2 ends either ok or with $\mathrm{Far}(e)$.

*General, step 3.* Put $e_i=e-4k^2(i-1)$, so that $`e_{r+1}\ge kL`$ because $`r<l`$. We show that if stage $i$ starts ok or with $\mathrm{Far}(e_i)$, then it ends ok or with $`\mathrm{Far}(e_{i+1})`$.

Let $g^0$ be the fitting table within $Le_i$ of $f$, if there is one. It is unique because $2Le\le\Delta$, and it is $f$ if the stage starts ok. Under Far, if $g^0$ exists, let $E$ be the first $e_i+1$ rows in which it differs from $f$, and let Bad for the shuffle be the event of Lemma 3(i). Outside it, the tuples of slices $(f_d)$ and $(g^0_d)$ differ at more than $`e_{i+1}`$ positions $y$.

Now let $g=(g_d)$ be the tuple with syndromes $\chi_d$ that differs from $(f_d)$ in at most $`e_{i+1}`$ positions, which is again unique. If there is none, only the $\lambda$ challenges in $\alpha_i$ matter. Lemma 2 applies at each, with the slices not yet folded as columns, and gives $`\mathrm{Far}(e_{i+1})`$. If there is one, then $g\circ\kappa_i$ is within $Le_i$ of $f$. So it fits only if it is $g^0$, and hence only if the stage started ok and the $\chi_d$ are prescribed. Give Mix and LIN the reference $g$. The fold of $g$ is the only table with the new syndrome $\chi'$ within $`e_{i+1}`$ of the fold of $f$. If LIN ends doomed, this table violates the new $\Psi$, and $`\mathrm{Far}(e_{i+1})`$ holds.

*General, steps 4 to 6.* Let $`f^*`$ be the table sent. If $`\mathrm{syn}(f^*)\ne\chi'`$, then V rejects unless $\mu$ is a root of a nonzero polynomial. Otherwise an $`f^*`$ that passes fits. Unless the transcript is ok, it then differs from $f$ on a set $E$ of more than $`e_{r+1}`$ rows, by Far, or of more than $\Delta$ rows, by (Dist). Bad for $h$ is the event of Lemma 3(ii), and Bad for $\rho$ is where the extensions of the two samples agree.

The extension of $y\mapsto f(h(y),y)$ at $\rho$ equals that of $`M\circ\varphi_1\cdots\varphi_{r+1}=M_{x_{r+1}}`$ at $(\alpha_1,\ldots,\alpha_r,\rho)$. So step 5, with reference $`x_{r+1}`$, starts Good exactly when the transcript is ok. In step 6 the references are the $`x_{i-1}`$, the claim on $x_i$ is the stated sum over $`x_{i-1}`$, and $\mathrm{syn}(x)=\partial\chi$ is true. ∎

In Lean the lemma is `Sys.batch_tight`, proved under hypotheses on the parameters, and `sysI_hyp` establishes those hypotheses for our parameters.

The *root* is the call $\mathrm{Batch}(j_0,\mathrm{id},\bot,\Gamma)$ with $a=0$. Its single row $x=(c,c')$ consists of the start of the segment and its claimed end. The recursion is binary, with depth at most $2j_0$, and therefore makes fewer than $2\cdot 4^{j_0}$ calls. That bound is the source of the $4^l$ in $R$. After $i$ passes through step 5, a call has $a/\lambda=j_0-j-i$. Since General requires $j\ge 1$ and $a\ge 2\lambda$, a call running General has $i\le l-3$ and $r+1\le l-1$. Together, then, the $\nu$ maps of $\iota$, the call's shuffles and its sample total fewer than $l^2$. Only step 5 lengthens $\iota$, so every call has $`\nu<l^2`$. A direct count bounds a call's own messages by $(l^2+2)(m+2)$ and its challenges by twice that number, all in a fixed order. No message has more than $w$ elements, as $L\Delta$ and $D+2$ are both at most $`2^{a^*}`$. The Lean files check these counts for the root (`Sys.root_cnt`, `Par.root_sz`).

## 5. Every message is a stream query

The prover above seems to need tables as long as the run. But consider the syndrome $\sum_y\langle y\rangle^iM_x(y)$. Each configuration in $M_x$ occurs at some time $t$, from which its row $y$ can be computed. So P reruns the computation, and whenever it passes such a configuration, it adds it to $\Delta$ running sums with the right weights. We show that every message has much this form. Better, the form is closed: the messages that prove the value of such a sum are again such sums, within the same bounds on size.

Fix a start $c\in B^s$. The segment may be part of a longer run, so it also has a *prefix* $\bar t$, the $l\lambda-m$ higher bits of the time. On the true run from $c$, put $`Y_0(t)=(t,\bar t,\mathrm{row}_t)`$ for $t\in B^m$. We feed each of these through a layered circuit $`C=(C_1,\ldots,C_\delta)`$, so that $`Y_i(t)=C_i(Y_{i-1}(t))`$. The layers have degree at most 2, and are given as sums of products of two affine forms, of total length $|C|$. We write $C^-$ for $C$ without its last layer.

A *stream query* $Q=(C,b,\theta)$ is a question about the run, and has nothing to do with the oracle. There are three kinds.

- A *point* query has the answer $`\Xi_b(Y_{\delta-1},C_\delta,\theta)`$. For $b=0$ this is just $`\sum_t\theta(t)Y_\delta(t)`$. If $\delta=0$, we require $b=0$ and take that sum as the answer. So $(C^-,0,\theta)$ always has the answer $`\sum_t\theta(t)Y_{\delta-1}(t)`$.
- A *line* query has $b>0$. Its answer is the same expression at $\theta[b:X]$, a polynomial in $X$.
- The *empty* query has no answer, and splits into empty queries.

**Lemma 5 (stream queries).**

- (i) One re-execution computes an answer, in time $O(2^m(|C|+s+m))$ and space $O(|C|+s+m)$.
- (ii) Put $m'=m-\lambda$, and let *child* $d\in B^\lambda$ be the segment with prefix $(d,\bar t)$ and start $`c_{d2^{m'}}`$. The answer to $Q$ can be computed from the children's answers $\zeta_d$ to a single query. This is $`(C,b,\theta_{\le m'})`$, of the same kind as $Q$, if $b\le m'$. Otherwise it is the point query $`(C^-,0,\theta_{\le m'})`$.
- (iii) If the root is Good, each of its prescribed messages is the answer to a stream query that is computed from $F$, the tensor of $\Gamma$ and the challenges. Its layers have size $O(w)$, and their number $\delta$ is at most

```math
\delta^*=(2l^2+2)\lceil\log_2\log_2(4k)\rceil+\lceil\log_2(l\lambda)\rceil+5.
```

*Proof.* (i) The inner sums of $\Xi_b$ run over consecutive times. So it is enough to keep an inner and an outer accumulator, for each of 3 values of $X$.

(ii) The child's $Y_i(t')$ is the parent's $Y_i(t',d)$. If $b\le m'$, the answer is $`\sum_d\theta_{>m'}(d)\zeta_d`$. Otherwise it is $`\Xi_{b-m'}`$ of the table $d\mapsto\zeta_d$, the map $`C_\delta`$ and the tensor $`\theta_{>m'}`$, with $[b:X]$ applied for a line query.

(iii) Every table $u$ behind a prescribed message is made of true configurations, so it has the form

```math
u(y)=\sum_{t:\,y(t)=y}A_t(1,\mathrm{row}_t).
```

The row $y(t)$ comes from the high bits of $t$ by undoing at most $l^2$ maps in order, those of $\iota$ and then the call's own, each of which has at most two hashes. The linear map $A_t$ is a product of three kinds of factor.

- *Flags* remove the steps that were not sampled. Undoing $y\mapsto(h(y),y)$ drops the $\lambda$ bits of $d+h(y)$, and each gives a factor of 1 plus that bit.
- *Fold factors* are the $\mathrm{eq}(\alpha_i,d_i)$.
- A *selector* puts $c_t$ in block $`d<L`$ if $t\equiv dL^{j-1}$, and $`c_{t+1}`$ in block $L$ if $t\equiv-1$, both modulo $L^j$. In Base it keeps everything.

Outside the rounds of SC, a message is $\sum_yW'(y)u(y)$ for a list of weights $W'$. These are $\langle y\rangle^i$ on a slice for a syndrome, the indicators $[y=y_0]$ for a whole table, and $\mathrm{eq}(\rho,y)$ for a value of the extension. For round $i$ of LIN they are $`W(\rho_{<i},X,y_{>i})\,\mathrm{eq}((\rho_{<i},X),y_{\le i})`$, at $D+2$ values of $X$. So the message is $`\sum_tY_\delta(t)`$ for a circuit that computes step $t$'s contribution: a point query with $b=0$ and every $\theta_i=(1,1)$. A round of SC in Base is the line query with $`Y_{\delta-1}=u_0`$ and $`C_\delta=\eta`$.

P and V build $C$ with the same generator, which lays it out in this order. First it undoes the $2l^2$ hashes, and then it computes the two hashes inside $W$ for each $X$. Each hash takes $\lceil\log_2\log_2(4k)\rceil$ layers of balanced products, and $\mathrm{poly}(\beta)$ wires. Next come all the products of at most $m$ factors, in parallel. Three layers multiply six things together: the flags, the fold factors, the selector, the row, and the at most two parts of $W'$, such as $W$ and eq. Last comes $\eta$, which leaves one layer to spare. All other wires are copied in a fixed order. ∎

Lean proves that the loop of (i) computes the answer (`Qr.body_ok`), the splitting rule of (ii) (`Qr.answer_split`), and that the sums of (iii) exist, the same for every start $c$, with this depth and number of products (`sysI_famX`). Linear maps are not charged. The time and space in (i) and the generator in (iii) are on paper.

### Proving an answer

A *statement* $`\mathcal X=(k,\lambda,l,F;\,j,\bar t,c,Q;\,c',\zeta)`$ lists the parameters, a segment with a stream query, and a claimed end and answer. Here $c,c'\in B^s$, $m=j\lambda$ and $`\delta\le\delta^*`$. It is true if $c'=F^{L^j}(c)$ and $\zeta$ is the answer to $Q$.

**Protocol $`\mathrm{Pf}_j`$** ($j>0$) peels off the circuit one layer at a time, as [Goldwasser, Kalai and Rothblum](https://doi.org/10.1145/1374376.1374396) do, until what is left is a claim $\Gamma$ on the run.

1. If $Q$ is a line query, draw a challenge $\alpha$, and set $\theta:=\theta[b:\alpha]$ and $\zeta:=\zeta(\alpha)$.
2. While $\delta>0$, $`\mathrm{SC}(Y_{\delta-1},C_\delta,b,\theta,\zeta)`$ gives a new $\theta$ and $\zeta$, and $Q:=(C^-,0,\theta)$.
3. At $\delta=0$, V checks the $(t,\bar t)$ part of $\zeta$ itself, by a product formula in $\theta$. The rest of $\zeta$ is $`\zeta_\Gamma`$. For the empty query these three steps are skipped, and $\Gamma=\bot$.
4. Run the root, and check its claim on $(c,c')$.

We pad with empty messages, which answer the empty query and draw no challenge, to exactly

```math
R_j=2\cdot 4^j(l^2+2)(m+2)+\delta^*(m+1)
```

messages. There are at most $2R_j$ challenges. Put $R=R_l$.

**Lemma 6 (closure).** $`\mathrm{Pf}_j`$ is tight for "$`\mathcal X`$ is true". Each prescribed message is the answer to a stream query on the same run, computed from $(F,j,Q)$ and the challenges. Its circuit is either a prefix of the circuit of $Q$ or comes from Lemma 5(iii), so the bounds $`\delta^*`$ on depth and $O(w)$ on the size of a layer do not grow.

*Proof.* If $c'$ is false, everything before the root is irrelevant, and the root is not Good. Otherwise, Bad in step 1 is where the claimed and true polynomials agree, and each SC has the true table as its reference. A false last $\zeta$ either fails V's check or makes $\Gamma$ false. Now apply Lemma 4. The messages of SC answer the line queries $(C,i,\theta)$ and the point query $(C^-,0,\theta)$. ∎

In Lean, tightness is `Qr.pf_tight`, the count of messages is `Qr.pf_cnt`, and `Qr.pf_fam` gives their form: one query and one injective linear map, the same for every start $c$, make each message an answer.

*Proof of Theorem S.* Let $c_0$ be $z_0$ on the output gates and 0 elsewhere. P sends $c'=F^T(c_0)$, V checks that $z=\mathrm{out}(c')$, and they run $`\mathrm{Pf}_l`$ with the empty query. Lemmas 6 and 5(i) give tightness and the cost of each message. P stores no messages. To build a query it needs only the challenges of the $O(l)$ open calls and the points $\rho$ that their sub-calls returned, which take $\mathrm{poly}(\beta)$ bits. ∎

## 6. From tight proofs to unique IVC

A proof of a segment takes one *pass* over it to find the result, and one more for each message. By Lemma 5(ii), a pass splits into $L$ pieces, each of which asks for the end of a shorter segment and the answer to a stream query on it. By Lemma 6, each piece can be proved in the same way, and so on down to single steps. So the prover is a depth-first recursion, and everything on its stack can carry a proof. We take this stack from [Choudhuri et al.](https://eprint.iacr.org/2019/549) and [Ephraim, Freitag, Komargodski and Pass](https://eprint.iacr.org/2019/619), who use it for computations that reduce to smaller copies of themselves. Closure supplies such a reduction for every deterministic run.

### What the stack needs

A *self-proving family* of arity $\Lambda\ge 2$ consists of the following, none of which calls the oracle.

- *Tasks* have levels $j\ge 0$. Each names $F$ and its own protocol, and has one *true result*. At level 0, V computes the result itself.
- For $j>0$, a closed protocol is tight for "this is the true result of this task". It has a fixed number $R_j$ of messages, and $O(R_j)$ challenges.
- For each pass $i=0,\ldots,R_j$ and each $`d<\Lambda`$, a rule gives a *child* task $(i,d)$ of level $j-1$. It reads the task, the challenges before message $i$ (none if $i=0$), and the results of the children $(i,d')$ with $`d'<d`$.
- A second rule *assembles* the result, if $i=0$, or else message $i$. It reads the task, the same challenges, and the $\Lambda$ results of pass $i$. Both rules are deterministic and total, and true results assemble to the true result and the prescribed messages.
- $F$ acts on *states* $c$, with $\mathrm{out}(F(c))=F(\mathrm{out}(c))$, and there is a start $c_0$ with $\mathrm{out}(c_0)=z_0$. The *job* of level $J$ from $c$ is a fixed task whose result is $c'=F^{\Lambda^J}(c)$.

Put $`\omega_J=\prod_{1\le j\le J}(R_j+1)`$, the number of times that a job of level $J$ goes over each step. The $R_j$ may depend on $J$, and we require $`\omega_J\ge 2\omega_{J-1}`$.

**Lemma 7 (stack).** Take a self-proving family, and let $`l=\lceil\log_\Lambda(t+1)\rceil`$. Suppose that, in and below all jobs of level less than $l$, we have $R_j\le R$, and results, messages and challenges have length $O(w)$. Suppose that tasks, child rules and level 0 cost $O(Rw)$, that an assembly costs $O(\Lambda Rw)$, and that the protocol's verifier costs $O(R^2w)$. These bounds must hold for tasks derived from any results, true or not. Then items 1 to 3 of Theorem B hold, with $\Lambda$ for $L$ and with $`\omega=\omega_{l-1}`$.

### The scheme

**Records and stacks.** Make the protocols non-interactive by Lemma 1. A *record* for a task is a result with a proof $\pi$, or with none at level 0. The *honest* record has the true result and the prescribed $\pi$. To make it, the procedure Prove calls itself on the children $(i,d)$ in lexicographic order, and after each pass it assembles their results and hashes to get the next challenges. A job of level $J$ thus makes $\Lambda^J\omega_J$ calls at level 0.

Midway through a job, one task is open at each level, and the job's *stack* lists only the records of these tasks' finished children. After the last call it is a single record. A *micro-step* makes one call at level 0, appends its record, and replaces each full list by the record that it assembles to, one level up. To verify a stack, walk down from the job, derive each child task as Prove does, and verify its record.

**The proof.** The job for a block of $\Lambda^j$ steps runs during the next $\Lambda^j$ steps, and until it ends, records of lower levels cover the block. This is the table of Section 1. Put $t_0=t$, and $`t_j=\max(\lfloor t/\Lambda^j\rfloor-1,0)\,\Lambda^j`$ for $j>0$. The proof $\Pi_t$ has two parts.

- (a) For $j$ descending, it holds the fewer than $2\Lambda$ records of jobs of level $j$ that tile the times $`[t_{j+1},t_j)`$. The first job starts at $c_0$, and each later one at the result $c'$ before it. We call the last result $c_t$.
- (b) For each $j>0$ with $\Lambda^j\le t$, it holds the stack of the job of level $j$ from the state that (a) shows at time $t_j$, after $`(t\bmod\Lambda^j)\,\omega_j`$ calls.

**The update.** U appends a record of level 0, makes $\omega_j$ micro-steps in the job of level $j$ for $j$ ascending, and ends with one *move*. For every $j>0$ such that $\Lambda^j$ divides $t+1$, the move starts the next job. If also $\Lambda^j\le t$, it puts the finished job's record at the end of level $j$, and drops the first $\Lambda$ records of level $j-1$.

We call each of these operations Next. It leads from a *micro-state* at $(t,i)$ to one at $(t,i+1)$, and the last leads to $(t+1,0)$. The algorithm $\mathrm V_0$ checks a micro-state: that it has the shape fixed by $(t,i)$, that its encodings are canonical, that each record of (a) and each stack of (b) verifies, and that the results of jobs are states.

**The waiver rule.** Item 1 asks that every accepted proof extend, even a lucky forgery, whose false records may assemble to one that fails. But then U holds evidence of a break, and that is as hard to come by as a forgery. So we let the evidence stand as a proof of every later claim. U runs $\mathrm V_0$ after each Next. At the first rejection it outputs $(\mathrm{waiver},\Sigma)$, where $\Sigma$ is the last accepted micro-state with its position $(t',i)$, and it passes a waiver on unchanged forever. V accepts $\Pi$ in two cases.

- $\mathrm V_0$ accepts $\Pi$ at $(t,0)$, and $z=\mathrm{out}(c_t)$.
- $\Pi=(\mathrm{waiver},\Sigma)$ with $`t'<t`$, and $\mathrm V_0$ accepts $\Sigma$ but rejects $\mathrm{Next}(\Sigma)$, for the same $(F,z_0)$.

*Proof of Lemma 7.* Item 1 holds by the waiver rule. If no waiver arises, the last record of (a) is $F(c_t)$, since a move drops only the first $\Lambda$ of $2\Lambda$ records.

For item 2, we first show that honest proofs are never waivers. By induction on the level, and since ok transcripts pass, Prove returns honest, accepted records for every $\mathcal O$. In a move, the finished record and the dropped ones both tile $[t+1-2\Lambda^j,t+1-\Lambda^j)$. This interval starts level $j-1$, and lies within it because $\Lambda\ge 2$. So every honest micro-state has an accepted successor, and an accepted waiver holds an accepted $\Sigma$ that is not honest.

The honest proof $\Pi_t$ also forces $z$. So, waiver or not, a successful attacker's output holds an accepted micro-state that differs from the honest one at its position. Take the first record that differs, in the order in which $\mathrm V_0$ reads them. Its task is derived from earlier records, which agree, so it is the honest task. The record is accepted but not honest, so it has positive level, and it is a break that V verifies. Now apply Lemma 1.

For item 3, there are at most $2\Lambda l+l^2\Lambda(R+1)$ records. Each has length $O(Rw)$, and verifying it hashes $O(R)$ points of length $O(Rw)$. Next costs no more than $\mathrm V_0$, and an update makes $\sum_j\omega_j\le 2\omega$ micro-steps. ∎

For every self-proving family, Lean proves item 1 (`SPF.family_complete`) and the classical bound of item 2 (`SPF.family_sound`).

*Proof of Theorem B.* Take $\Lambda=L$, and let the states be Boolean configurations, with $c_0$ as for Theorem S. The tasks are $`(k,\lambda,l,F;\,j,\bar t,c,Q)`$, with results $(c',\zeta)$ and protocols $`\mathrm{Pf}_j`$. A job of level $J$ has $l:=J$, no prefix and the empty query; for $J=0$ it holds only $F$ and $c$. Pass $i$ takes the query of message $i$, or $Q$ itself if $i=0$, splits it by Lemma 5(ii), and starts each child where the one before ended. By Lemma 6 the queries do not grow on the way down. Moreover $`\delta^*\le R`$, and $R_j$ rises with $l$. So Lemma 7 applies, with $`R_j+1\le 4^j\,O(l^3\lambda\log\log(kL))`$. ∎

*Proof of Theorem A.* Keep part (a) of the proof. In place of a stack, a job runs the $R_j+1$ passes of $`\mathrm{Pf}_j`$ directly by Lemma 5(i), re-executing $R_j+1$ steps in each update, and it keeps only its start, its accumulators and its transcript. V reads only (a). If $z$ is false, the first false record is a break. ∎

### Without closure

The stack can also use a streaming proof as a black box. A pass is a run of a larger step, one that carries the accumulators along, so it can be proved like any other run. The cost is that the step grows at every level.

**Lemma 8 (black box).** Fix $T=\Lambda^J$ with $\Lambda\ge 2$, $R\ge 1$ and $G\ge 2$. Suppose that the following holds for every step $F'$, of any number $s'$ of gates, and every $N=\Lambda^j$ with $`0<j\le J`$. The statement that $N$ steps of $F'$ lead from $c$ to $c'$ has a tight closed protocol with $R$ messages after padding, $O(R)$ challenges of at most $s'GR$ bits, and verifier time $s'GR$. Its prescribed message $i$ can be read off the result of $N$ steps from $(c,0)$ of a step $F'_i$ of at most $s'G$ gates. A canonical procedure builds $F'_i$ from $F'$, $j$, $i$ and the earlier challenges, and reads the message, in time $\tilde O(s'G)$. Then items 1 and 2 of Theorem B hold for $`t<T`$, with $v=O(J^2\Lambda R^2)$ and, for a step of $s$ gates, all costs $s\Lambda(RG)^{O(J)}$.

*Proof.* We give a self-proving family of arity $\Lambda$. The states of a step are its inputs, out is the identity, and $c_0=z_0$. A task is $(F',j,c)$, for any step $F'$ and state $c$ of $F'$, and its true result is $c$ after $\Lambda^j$ steps of $F'$. The job of level $j$ from $c$ is $(F,j,c)$. At level 0, V evaluates $F'(c)$, and at level $j>0$ the protocol is the one for $F'$ and $N=\Lambda^j$.

Put $F'_0=F'$. In pass $i$, child $d$ is $(F'_i,j-1,c^{(d)})$. Here $c^{(0)}$ is $c$ if $i=0$ and $(c,0)$ otherwise, and each later $c^{(d)}$ is the result of the child before. The assembly takes the result of the last child, and outputs it if $i=0$, or else the message read off it. If the results are true, the $\Lambda$ children chain to a run of $\Lambda^j$ steps of $F'_i$ from $c^{(0)}$, so they assemble to the true result and the prescribed messages. Both rules are total, since $F'_i$ is defined for all challenges and $\mathrm V_0$ checks the length of each result. All $R_j$ equal $R\ge 1$, so $`\omega_j=(R+1)^j\ge 2\omega_{j-1}`$.

The step of a task is built from $F$ and challenges, and never from results. It grows by a factor of at most $G$ from one level to the next, so below a job of level less than $J$ no step has more than $sG^J$ gates, whatever the results. A state is no longer than its step, and a message is no longer than the verifier's time. So results, messages and challenges have length at most $w=sRG^J$, the verifier costs $O(w)$, and each rule costs $\tilde O(w)$. Lemma 7 applies with $l\le J$, $\omega\le(R+1)^J$ and $w$ enlarged by the logarithmic factors that $\tilde O$ hides. Its largest cost, that of U, is $\tilde O(\omega J^2\Lambda R^3w)=s\Lambda(RG)^{O(J)}$. ∎

Lean builds this family from protocols given at every level (`self_proving_family`), so items 1 and 2 follow there as for Lemma 7. The sizes are on paper.

Section 7 sketches what this gives with Lemma 5(i): when $(\log_2k)^2\le\log_2T$, the exponent of $\log T$ is $3/4$, against $2/3$ with closure.

## 7. Ranges, sizes and limits

### Choosing the base

*Proof of Corollary 1.* (a) Here $`L<2k`$. If $t\le k^{\sqrt{\log_2k}}$, then $l\le\sqrt{\log_2k}+1$, and so $\omega\le k^{1+o(1)}$. If $t\le k^{\log_2k}$, then $l\le\log_2k+1$, and so $4^l\le 4k^2$.

(b) Let $T\ge 2$. For Theorem B, take $\lambda=\lceil\log_2^{2/3}T\rceil$, so that $l^2=O(\lambda)$. Since $`(\log_2\log_2(kL))^l\le kL\,2^{l^2}`$, this gives $`\omega\le k\,2^{O(\lambda)}`$. For Theorems A and S, take $\lambda=\lceil\log_2^{1/2}T\rceil$, so that $l=O(\lambda)$. ∎

**Runs of unknown length (sketch).** Theorems A and B need not know $T$. Cut the run into phases, give phase $i$ a length of $2^i$ steps and its own base, and keep the last state and proof of each finished phase. The costs and $v$ grow by a factor of $\log_2t$.

**What closure buys (sketch).** Give Lemma 8 the protocol of Theorem S, whose passes are runs of a larger step by Lemma 5(i). Dropping factors of $\log s$, we have $`RG=\mathrm{poly}(k)\,2^{O(\log^{1/2}T)}`$, and $J$ levels cost $`s\,T^{1/J}(RG)^{O(J)}`$. A constant $J$ already gives an overhead of $`T^\gamma\,\mathrm{poly}(k)`$, for any fixed $\gamma>0$, and the best $J$ gives $`2^{O(\log^{3/4}T+(\log T\log k)^{1/2})}\,\mathrm{poly}(k)`$. Closure lowers the exponent $3/4$ to $2/3$, and removes the term that mixes $T$ with $k$.

**With an ordinary hash (sketch).** Suppose that circuits may compute a second hash $H$, of $|H|$ gates, which never calls the oracle. The prover sends the checksums of all levels at once, and then Merkle roots of their tables. It proves each root right, in few rounds since a tree is shallow, and that proof ends in the claim that the level above needs. So all levels are sampled side by side, and the samples are treated in the same way. The factor $4^l$ moves from the number of messages, where it compounds from level to level, into their length, and for known bounds on $t$ and $s$, Theorem B's factor $2^{O(\log^{2/3}T)}$ in Corollary 1(b) becomes $`2^{O(\sqrt{\log T\log\log T})}\,\mathrm{poly}(|H|)`$. The checksums fix the tables that are hashed. So if the keys of $H$ are uniform, a later challenge can supply one key for each layer of the trees, as in [Bellare and Rogaway](https://eprint.iacr.org/1997/009), and resistance to target collisions is enough. We owe the idea of proving the roots in parallel under such a hash to [Amit and Rothblum](https://eprint.iacr.org/2023/802). The reduction does not rewind. The price is that attackers must be bounded in time, and $H$ must resist attacks whose time and inverse advantage are polynomial in $(q+v)T$ and in the attacker's time. So $|H|$ grows with $T$, and a hash that resists only time $2^{O(\log^{3/2}|H|)}$ gains nothing. With a stronger one, the gain is asymptotic.

### Where the construction starts to save

Take $k=128$ and the best base. The batch protocol saves only in its General case, which never runs if $`T\le 2^{a^*+\lambda}`$. That covers every $`T<2^{90}`$, and there the proof holds the trace. [Counted exactly](../../code/recursion/random-oracle-incremental-proofs/proof_length.py) ([output](../../code/recursion/random-oracle-incremental-proofs/proof_length.out)), the proof of Theorem S is first shorter than the trace's $Ts$ bits at $T=2^{99}$. It is not shorter at every larger $T$: a single run of $2^{101}$ steps has no good base, and its proof is longer.

For IVC, we [evaluate the bounds](../../code/recursion/random-oracle-incremental-proofs/crossovers.py) ([output](../../code/recursion/random-oracle-incremental-proofs/crossovers.out)) of Theorems A and B with the exact $w$ and $R_j$, for a top job of level $l-1$. We set the other constants to 1 and drop the factor $\mathrm{poly}(\beta)$. The table gives the $T$ from which each bound stays below a simpler scheme's cost, within the range searched. A figure in parentheses is for $k=512$, where that differs.

| Bound | Below re-execution, $Ts$ | Below the folklore scheme, $\sqrt Ts$ |
|-|-|-|
| Theorem A, all costs | $2^{213}$ ($2^{233}$) | $2^{676}$ |
| Theorem B, proof | $2^{217}$ ($2^{237}$) | $2^{695}$ |
| Theorem B, verifier | $2^{296}$ ($2^{308}$) | $2^{937}$ ($2^{972}$) |
| Theorem B, updater | $2^{1082}$ | about $2^{6060}$ |

Costs aside, the folklore scheme lacks only uniqueness. In Theorem B's three rows, $\log_2v$ runs from 111 to 399, and the error bound needs $k>\log_2v$. So for classical queries, $k=512$ is enough throughout these rows, while $k=128$ keeps the bound below 1 for only one of the six figures, $2^{217}$. There it leaves about 17 bits, or 9 with the explicit count $v_0$ of Section 2 (`v0_values`). The quantum bound is at least $32v^2\varepsilon$, so it needs more than twice the $k$. It is void at all six figures for $k=128$. For $k=512$ it is void only at $2^{6060}$, where $v_0$ calls for $k\ge 817$. At $k=1024$ it is below 1 throughout, and the updater's two figures are the same. In Theorem A's row, with $4lLR$ for $v$, $k=128$ leaves about 60 and 12 bits for classical queries and none for quantum ones, while $k=512$ is enough for both.

Corollary 1(a) is just as asymptotic: until $k$ is about $2^{200}$, its bound on an update exceeds the cost of rerunning all $k^{\sqrt{\log_2k}}$ steps.

Section 10 of [the page on small-space provers](../short-proofs/small-space-provers.md) sketches a tuning with much shorter messages, and [a script](../../code/short-proofs/small-space-provers/tuned_costs.py) estimates its lengths ([output](../../code/short-proofs/small-space-provers/tuned_costs.out)). At $s=2^{10}$ and $T=2^{40}$, it gives Theorem S a proof of $2^{46}$ bits, against $2^{50}$ for the trace. At this $T$ the folklore scheme is still shorter. With Micali proofs of $2^{20}$ bits and windows of $N$ steps, it takes $2^{20}T/N$ bits of proof and $Ns$ bits of space, which are equal at $\sqrt{2^{20}Ts}$. At $T=2^{64}$ that is $2^{47}$ bits, against an estimated $2^{53}$ for the tuned proof.

### Limits

The construction does not give a cost of $\mathrm{poly}(k,s,\log T)$, proofs whose length is independent of $s$, steps with witnesses, or merging. An attacker whose advice depends on $\mathcal O$ calls for a salt, as in the work of [Coretti, Dodis, Guo and Steinberger](https://eprint.iacr.org/2017/937), whose bounds are for classical queries and differ from ours. And Theorems A and B are theorems about the oracle. Once a concrete hash replaces it, a malicious $F$ may compute that hash, while the trace is never committed; compare the attack of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118).

## 8. Part II: merging proofs made apart

From here on, every letter except $B$, $\mathcal O$, $q$ and $v$ has a new meaning.

### Why a merge gives certificates

Suppose that we can merge proofs of $K$ statements, and that we want to convince a small circuit, which has no oracle, that a single statement $x$ is true. The natural certificate is the proof $\pi$ that an honest prover would write for $x$. The circuit has honest proofs of $K-1$ other statements wired in, with the oracle answers that they need. It merges them with $\pi$, making up any further answers at random, and runs the verifier V. But this can fail for a true $x$. The proof $\pi$ was made for the real oracle, and a merge that checks it against other answers will find it invalid.

So let the certificate supply the oracle's answers too. Now false statements can pass, since whoever chooses the answers chooses the Fiat–Shamir challenges.

The way out is to show the supplied answers to the merge and hide them from V. This is sound, because a real cheater can do the same: it is free to run the merge on any answers that it likes, and only V must use the real oracle. And it is complete whenever V happens to ask for none of them. For a small case, let each of 1,000 provers start all its queries with its own slot number, and let V make 10 queries. Then V touches the points of at most 10 slots. If $x$ is drawn from the same distribution as the other statements, and goes in a random slot, then V cannot tell which slot is ours. So if we supply answers only for that slot's points, V misses them at least 99 times in 100.

In general, points carry no labels, and a prover may ask far too many to list. We need only those that matter to the merge, and we find them by rehearsal: we merge $\pi$ again and again, with fresh partners, and record every answer. A rehearsal may meet new answers that are far from uniform given $\pi$, such as a hash that equals a Merkle root in it. But a proof of $p$ bits tells only about $p$ bits about the oracle, and each such surprise uses some of them up. So among many more than $p$ rehearsals, a typical one meets almost no surprise, and would go just as well with random answers at its new points. That is the merge that our circuit checks, and the certificate supplies the answers from the rehearsals before it.

Some of those points may have nothing to do with $\pi$, and V might ask them every time. So we first collect such points in *public* runs, which leave $\pi$ out, and wire in their true answers.

### The model

The oracle has a finite domain and answers of a fixed length. Fix a language $\mathcal L\subseteq B^n$ of *true* statements, and let $\mathrm{NSIZE}(\mathcal L)$ be the size of its smallest nondeterministic circuit. Each true $x$ has a fixed input $w(x)$, which may be empty or may be a long witness.

- For each *slot* $i\le K$, a *maker* computes a proof $\pi$ from $i$, its own statement $x$, the input $w(x)$ and its own randomness. It makes at most $m$ queries, and may take any time. Its *message* is $\mu=(x,\pi)$, where $|\pi|\le p$ and $p\ge 1$.
- The *glue* stands for all the merges together. It takes messages $\mu_1,\ldots,\mu_K$ and randomness $g$, and outputs a proof $`\pi^*`$.
- The public verifier V, with fresh randomness, asks at most $v$ points and judges $`(X,\pi^*)`$. The merged statement $X=X(x_1,\ldots,x_K)$ is computed without the oracle.

A *run* is the glue followed by V. One number $t\ge n+p$ bounds, in bits, the code and RAM time of the glue, $X$ and V together, each on any input and oracle. The soundness error $\varepsilon(q)$ bounds the probability that a classical prover, with $q$ queries and any running time, gets a false $X$ accepted. Here $X$ and the prover's advice are independent of $\mathcal O$.

### A budget of information

We will reveal data step by step, including a table tab of points with their real answers. By *divergence* we mean Kullback–Leibler divergence from uniform, in bits. Let $\Phi\ge 0$ be the divergence of $\mathcal O$ outside tab, given everything revealed. It measures what we know about the oracle without having asked. A *tree* is a decision tree that asks points outside tab, with at most $t$ bits on any path. We write $\tau_1\triangleright\tau_2$ for the oracle that answers from the table $\tau_1$ where it can, and otherwise from $\tau_2$.

**Lemma 9 (the budget).** Revealing data that is independent of $\mathcal O$, given the past, leaves $\Phi$ unchanged. Revealing a proof raises $\mathbb E\Phi$ by at most $p+1$. Running a revealed tree, and adding its points to tab, lowers $\mathbb E\Phi$ by the mean divergence of its answers.

*Proof.* The rise is the conditional mutual information between $\mathcal O$ and the new data, and a proof takes fewer than $2^{p+1}$ values. For a fixed tree, $\mathcal O$ outside tab is in bijection with the tree's answers and the rest of the oracle, and this takes uniform to uniform. Now use the chain rule. ∎

So proofs add to the budget, and trees *spend* it. The three statements are `Rev.Phi_indep`, `Rev.Phi_proof` and `Rev.Phi_run` in Lean.

### Frames

A frame organizes the rehearsals. Fix a distribution $\mathcal D$ on $\mathcal L$ and a slack $`0<\delta<1/5`$, and put $M=\lceil(p+1)/\delta^2\rceil$. A *frame* is a random choice of the following.

- A slot $j$, at most $S$ honest messages, and at most $2S$ strings of randomness for the glue.
- At most $S$ *public runs* on these.
- For each $x$, the *columns* $a=1,\ldots,M$, which are the rehearsals. Each is a run of one given slot-$`j`$ message on $x$, together with messages of the frame.

The slot, the statements and the glue's randomness are independent of $\mathcal O$. Which messages and randomness a run uses is computed from $(j,a,x)$ in time $t$, by code of at most $St$ bits that reads neither $\mathcal O$ nor any proof. For a false $x$, the $X$ of every column must be false.

A frame has two errors. Draw a fresh uniform $`a^*\le M`$, a fresh $x\sim\mathcal D$ and an honest message on $x$. Then column $`a^*`$ rejects with probability at most $\gamma$. And with probability at most $b$, its V asks a point that was asked in some column $`a<a^*`$ and in no public run. These are the points whose answers we will hide from V.

**Theorem C (certificates).** A frame with $S\ge M$ gives a distribution on strings $c$ of length $O(Spt/\delta^2)$, and an oracle-free randomized checker $\mathrm V'(c,x,u)$. Its certificates $u$ have length $O(p/\delta^2)$, and it takes time $\tilde O(pt/\delta^2)$ with lookups in $c$. Put $\mathrm{val}(x)=\mathbb E_c\max_u\Pr[\mathrm V'\text{ accepts}]$ and $q=4Sm+|c|+t$.

- (a) $`\mathbb E_{x\sim\mathcal D}\,\mathrm{val}(x)\ge 1-\gamma-b-5\delta`$.
- (b) For each false $x$, $\mathrm{val}(x)\le\varepsilon(q)+2\delta$. If $|w|$ and the makers' time are $\mathrm{poly}(m)$, then $\varepsilon(q)$ need only cover cheaters of size $\mathrm{poly}(q)$ with oracle-free SAT gates.
- (c) Let $\delta=1/72$, $\gamma+b\le 1/32+\delta$ and $\varepsilon(q)\le 1/16$. Then a nondeterministic circuit of size $\tilde O(n(Sp+n)t)$ accepts at least half of $\mathcal D$, and no false $x$.

The makers' work appears in what we ask of soundness, and nowhere in the size of the circuit.

*Proof.* We may take $t\ge 3$.

*The checker.* The string $c$ holds the frame, a table tab and a *draw*. A draw consists of $`a^*`$, V's randomness for the columns $`a<a^*`$, uniform $\sigma_0,\sigma_1\in\mathrm{GF}(2^{Mt})$, and $O(|u|/\delta^2)$ samples of the checker's own randomness, which fit in $c$ because $S\ge M$. A certificate is $u=(\pi,r)$, in which the short index $r$ names a long string of answers, $\sigma_0+r\sigma_1$. V′ reruns the columns $`a<a^*`$ on $(x,\pi)$, and reads each new answer outside tab from that string. These answers form a table $\tau$. With a fresh random oracle $G$, it then runs the glue of column $`a^*`$ under $\mathrm{tab}\triangleright\tau\triangleright G$, and accepts if V accepts under $\mathrm{tab}\triangleright G$.

The *attack* on $(c,x)$ takes the $u$ that does best on the samples, which is an NP search and loses at most $\delta$ in the mean. It then does what V′ does, with $\mathcal O$ for $G$. Given V's randomness, the attack is a tree.

*The process.* We need a tab outside which $\mathcal O$ looks fresh, both to an honest column and to the attack. So we run both many times, and stop at a random moment. Reveal the frame, statements first, and do the public runs. We always reveal the randomness of a run and put its points in tab, and never do so for a maker. Then take $SM$ steps, each of one of two kinds.

- With probability $1/M$, the step is a *row*. It reveals a fresh slot-$`j`$ message on $x\sim\mathcal D$, and runs columns $1,\ldots,M$ on it, each as a tree.
- Otherwise, it makes a draw and runs the attack, on the false $x$ for which the answers have the largest mean divergence at this step. The mean is over $\mathcal O$ and the past, so this $x$ does not depend on $\mathcal O$.

Cut the process before a uniformly chosen step, and make a fresh draw. This is $c$. On average at most $2S$ proofs are revealed, so by Lemma 9 all the steps together spend a mean divergence of at most $2S(p+1)$, and the step at the cut at most $2(p+1)/M$. Hence, at the cut, a row has mean divergence at most $2(p+1)$, its column $`a^*`$ at most $2\delta^2$, and the attack on any false $x$ at most $`2(p+1)/(M-1)<2.1\delta^2`$. If there are more than $3S$ rows, we stop, and let that $c$ reject everything. By Chernoff's bound, this has probability at most $\delta$.

*Part (b).* The cheater's advice is samples $(x,w(x))$ from $\mathcal D$, and the false statements that the steps choose. It runs the process on $\mathcal O$ until the cut or the stop, and then the attack. By the inequalities of Pinsker and Jensen, this last tree tells $\mathcal O$ from $G$ with advantage less than $\delta$. The search loses the other $\delta$.

*Part (a).* Run a row at the cut, on $\mu=(x,\pi)$ and with the randomness of the draw; its $x$ is independent of $c$. Let $\sigma$ be the new answers of the columns $`a<a^*`$, padded uniformly to $Mt$ bits. Except with probability $\gamma+b$, column $`a^*`$ accepts on $\mathcal O$ and its V misses their table $\tau$. Taking that column's new answers from $G$ changes its distribution by at most $`\sqrt{\delta^2\ln 2}<0.84\delta`$, and a V that misses $\tau$ then sees $\mathrm{tab}\triangleright G$. So V′ would usually accept if it were given $\sigma$.

It remains to replace $\sigma$ by a short index. Given the past and $\mu$, the divergence of $\sigma$ is at most $\kappa=2(p+1)/\delta$, except with probability $\delta$. Call a string of answers good if the probability that V′ accepts with it is at most $\delta$ below the mean over $\sigma$. Then $\sigma$ is good with probability at least $\delta$: if the mean $\bar a$ is below $\delta$, every string is good, and otherwise averaging gives at least $\delta/(1-\bar a+\delta)$. So a uniform string is good with probability at least $2^{-(\kappa+1)/\delta}$. Take $|r|=(\kappa+1)/\delta+\log_2(1/\delta)$, which is at most $Mt$ since $t\ge 3$. The strings $\sigma_0+r\sigma_1$ are pairwise independent, so one of them is good except with probability $\delta$. With the stop, the losses add up to $4.84\delta$.

*Part (c).* Now val is at least $3/4$ on half of $\mathcal D$, and below $1/8$ on every false $x$. By Hoeffding's inequality, we can fix $O(n)$ strings $c$ whose mean estimates every $\mathrm{val}(x)$. For each of them, we fix $O(n+p)$ choices of the checker's randomness, which estimate its probability of accepting every $(x,u)$. The circuit guesses one $u$ for each string, rebuilds each $\tau$ once, and accepts if the mean estimate is at least $1/2$. It also guesses the results of all lookups, and checks them by sorting. ∎

Lean proves the bounds on val in (a) and (b) for an exact search, with $t$ counting points and $q=4Sm+St+5SMt$ (`Frm.cut_cheat_bound`, `Frm.cut_soundness_bound`). It proves the loss of the sampled search (`search_loss`) and the thresholds $3/4$ and $1/8$ (`cut_constants`) as separate facts. The lengths, the cheater's size and the circuit are on paper.

### Lists

The simplest merged statement is the list of all the $x_i$. Its frame is a hybrid argument, which charges each point to the first slot whose rehearsals ask it. This takes the place of the slot numbers in the small case at the start of this section.

**Lemma 10 (lists).** Let every list of true statements be accepted except with probability $\gamma$, and let $X$ be false if some $x_i$ is. Then every $\mathcal D$ has a frame with $S=2KM$ and $b=v/K$. So if $\gamma+v/K\le 1/32$, and $\varepsilon(q)\le 1/16$ at $q=O(Kp(m+pt))$, then

```math
\mathrm{NSIZE}(\mathcal L)=\tilde O(n^2(Kp^2+n)t).
```

*Proof.* Take $j$ uniform, and make messages $\mu_i$ for $`i<j`$, and $`\nu_{i,a}`$ for all $i$ and $a$, each on a fresh statement from $\mathcal D$. Let $\mu_j$ be the given message. Run $(i,a)$ is on $`(\mu_{\le i},\nu_{>i,a})`$, with randomness $g_a$. The runs with $`i<j`$ are public, and those with $i=j$ are the columns.

To bound $b$, consider a world with real messages $\mu_1,\ldots,\mu_K$ and a real run on them, and let $U_i$ be the points of the runs $(i,a)$ with $`a<a^*`$. The sets $`U_i\setminus\bigcup_{k<i}U_k`$ are disjoint, and this world does not depend on $j$, so the real V meets the $`j`$th with probability at most $v/K$. Messages are independent given $\mathcal O$, so we may take column $`a^*`$ to be the real run.

Finally, we cover $\mathcal L$ by applying Theorem C(c) $n+1$ times, each time with $\mathcal D$ uniform on the true statements not yet accepted. ∎

In Lean, `Mrg.value_gap` builds this frame and gives the two bounds on val for it. A small scheme whose soundness rests on the oracle meets the hypotheses at the sizes of Section 9 (`value_gap_at_size`). The cover is on paper.

### Short statements

A list is long, and a verifier that has time to read $K$ statements may also make $K$ queries. For PCD we need $K$ statements with one short description, which still look unrelated to their makers. [Nisan and Wigderson](https://doi.org/10.1016/s0022-0000%2805%2980043-1)'s *designs* provide them. A design is a family of sets $I_1,\ldots,I_K$, each of $n$ positions, any two of which share at most $d$. A *seed* $Y$ assigns a bit to every position, and slot $i$ gets the piece $`x_i=Y|_{I_i}`$.

To build one, let $n_1\in[n,2n)$ be a power of 2, and let $I_i$ be the graph, on $n$ fixed arguments, of the $`i`$th polynomial of degree at most $d$ over $\mathrm{GF}(n_1)$. The seed then has fewer than $2n^2$ bits. The least $d$ with $K\le n_1^{d+1}$ has $2^d\le K^{1/\log_2n}$.

Our frame for designs works only for a uniform $x$, so we get a circuit for half of all inputs and cannot repeat the cover. For a polynomial of low degree, half is enough.

**Theorem D (designs).** Identify $B^n$ with $\mathbb F^{n'}$, and let $f:\mathbb F^{n'}\to\mathbb F$ have total degree below $(|\mathbb F|-1)/2$. Let $\mathcal L$ be the graph of $f$, so that the statement $(x_i,y_i)$ in slot $i$ is true if $y_i=f(x_i)$. Let $X=(Y,\sum_iy_i)$ be true exactly when the sum is $`\sum_if(Y|_{I_i})`$. Suppose that, for every seed $Y$, the true list with $`x_i=Y|_{I_i}`$ is accepted except with probability $\gamma$. If $\gamma+v/K\le 1/32$, and $\varepsilon(q)\le 1/16$ at $q=O(2^dK^3p^2t(m+pt))$, then

```math
\mathrm{NSIZE}(\mathcal L)=\tilde O(|\mathbb F|\,n\,2^dK^3p^3t^2).
```

*Proof.* Let $\mathcal D$ be the distribution of $(x,f(x))$ for a uniform $x$, and take $j$ uniform. Each other slot sees at most $d$ bits of $x$, so we can prepare a message for every case. For each $a\le M$, draw a uniform *rest* $Y_a$, a seed outside $I_j$. For each $k\ne j$ and each string $\xi$ on $I_j\cap I_k$, make a message on $`(\xi,Y_a|_{I_k})`$. Column $a$ chooses among these by reading $\xi$ off $x$.

The public runs must not depend on $x$, so they too cover every case. A *session* on $(k,\xi)$ is a slot-$`k`$ message on a uniform extension of $\xi$, with $M$ runs of it on fresh rests and fresh messages. The public runs are $N=\lceil KMt/\delta\rceil$ sessions for each $(k,\xi)$, so $S=2^{d+1}K^2NM$.

We claim that $b=v/K+\delta$. Consider a world with a uniform $Y$, real messages $\mu_i$ and a real run. Give each $\mu_i$ another $M$ runs on fresh rests, and let $U_i$ be their points. Given $(\mathcal O,\mu_j)$, the columns are independent and identically distributed, so we may take column $`a^*`$ to be the real run, and the earlier ones to ask inside $U_j$. The sets $`U_i\setminus\bigcup_{k\ne i}U_k`$ are disjoint, which gives $v/K$ as before.

That leaves the points that $U_j$ shares with some $U_k$, and the sessions catch these. Given $\mathcal O$ and $`\xi=Y|_{I_j\cap I_k}`$, the set $U_k$ is independent of $U_j$, and is distributed as one more session on $(k,\xi)$. If a session asks a given point with probability $\varpi$, then that point lies in $U_k$ and in no session with probability $`\varpi(1-\varpi)^N<1/(2.7N)`$. Summing over $k$ and the at most $Mt$ points of $U_j$ gives less than $\delta$.

A wrong $y_j$ makes $X$ false. So by Theorem C(c), some circuit accepts no wrong value of $f$, and accepts the right one for half of all $x$. Now take any $x$. The other inputs on a random line through it are uniform, so some line has more than $\deg f$ accepted inputs. Guess them and their values, and interpolate. ∎

Lean has the intersections of the design (`design`), this frame with its two bounds on val (`Mrg.design_frame_bound`, with an instance in `design_gap_at_size`) and the existence of the line (`line_step`). The circuit is on paper.

### Keys, beacons and redone work

A setup that takes any time and publishes $l$ bits counts as $l/p$ more messages, which we reveal first and condition on. So do the keys of a fast *indexer*, which preprocesses the relation to be proved.

**Late randomness (sketch).** The glue's randomness may also be drawn late and afresh for each run, as V's is, provided that the makers read no one's post and do not act after the draw. This covers beacons and bulletin boards, where any checks made at posting count in $v$.

**Redone work (sketch).** The bound of Lemma 10 is linear in $t$. So it does not bar a scheme that redoes a share $1/\mathrm{poly}(n,p,v)$ of the makers' work, as those of [Choudhuri et al.](https://eprint.iacr.org/2019/549) and of Part I do.

## 9. PCD and the edge of the barrier

In PCD, each node of a directed acyclic graph (DAG) outputs a message $z$, which plays the role of a statement in Section 8. The DAG is *compliant* if an oracle-free predicate $\varphi$ accepts every node's output, given its inputs and any local witness. The prover at a node turns proofs for the inputs into a proof for the output. We use Definition 3.14 of [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) for the syntax, with a public verifier and security parameter $\lambda$. The time bounds hold on every input and oracle, and the setup and indexer have the same cost bound as V.

We ask little of the errors. Honest DAGs are accepted except with probability $1/128$. If $z$ ends no compliant DAG of any size, and $(\varphi,z)$ is fixed before $\mathcal O$, then $\varepsilon(q)\le 1/16$. It is enough that this hold for provers of size $\mathrm{poly}(q)$ with SAT gates.

For succinctness we follow Definitions 5.3 and 5.9 of [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095). There $\varphi$ is a machine with code of length $|\varphi|$, which takes time $`t_\varphi`$ at this node and at most $W'$ at any. A scheme is *fully succinct* if one polynomial $p_0$ bounds its prover by $`p_0(\lambda+|\varphi|+t_\varphi+\log_2W')`$, its verifier by $p_0(\lambda+|\varphi|+|z|+\log_2W')$, and its proofs and setup by $p_0(\lambda+\log_2W')$.

With such a scheme, $K$ makers could each evaluate a very hard function, and a cheap merge could add up the values. Theorem D would then give that function a small circuit. We assume that not every such function has one, much as [Barak, Ong and Vadhan](https://eprint.iacr.org/2005/365) do, after [Miltersen and Vinodchandran](https://doi.org/10.1007/s00037-005-0197-7).

**Assumption (N).** Some function in $\mathbf E$, the class computable in time $2^{O(n)}$, has NSIZE $2^{\Omega(n)}$ for infinitely many $n$.

**Corollary 2 (PCD).** Consider one PCD scheme for all predicates, with the syntax and errors above. In (b) to (d), $\varphi$ is a circuit and $|\varphi|$ is its size, and the scheme's *cost* $C\ge|\varphi|$ is a bound on its code, its proofs, its verifier and its prover at a node.

- (a) *One level of merging.* Under (N), it cannot be fully succinct on two-level trees of all polynomial arities at once, and also sound for every polynomial $q$.
- (b) *Shared DAGs.* Let it have cost $C$ on DAGs of arity 2 and $T$ nodes, whose outputs may be reused, and be sound for $q=\mathrm{poly}(T)$. Under (N), $C\ge T^{\Omega(1)}$ for infinitely many $T$, even at $`|\varphi|=\mathrm{polylog}\,T`$.
- (c) *Exponential trees.* Let the scheme take a bound $D$ on the depth as a parameter. Let $C=\mathrm{poly}(\lambda,|\varphi|,D)$ on all trees of depth at most $D$ with up to $2^{\Theta(\lambda)}$ nodes, and let the soundness error be $`\mathrm{poly}(q)\,2^{O(D)-\lambda}`$. Then TQBF, the PSPACE-complete language of true quantified Boolean formulas, is in NP/poly.
- (d) *Polynomial trees.* Put $T=2^{2n_0+8}$. Let the scheme have cost $C\le 2^{n_0}$, keys included, on binary trees of at most $T$ nodes and depth $\log_2T$, at $`|\varphi|=\mathrm{polylog}\,T`$. Let it be sound for $q=\mathrm{poly}(T)$, at least for predicates whose compliant trees have at most $T$ nodes. Then the graph of the counting polynomial below has NSIZE $`\mathrm{poly}(n)\,C^{12}`$, which is $2^{o(n_0)}$ if $C=T^{o(1)}$.

For the *counting polynomial*, let $\vartheta_1,\ldots,\vartheta_n$ be the $n=n_0^{O(1)}$ conjunctions of bounded width on $n_0$ variables, take a prime $\ell\in(2n+1,4n+2)$, and put

```math
f(x)=\sum_{\beta\in B^{n_0}}\prod_i\big(1-x_i\vartheta_i(\beta)\big),\qquad x\in\mathrm{GF}(\ell)^n.
```

A Boolean $x$ picks a disjunction of the $\vartheta_i$, and $f$ counts its falsifying assignments modulo $\ell$. So (d) bars a cost of $T^{o(1)}$ if this graph needs NSIZE $2^{\Omega(n_0)}$, which is a nondeterministic, non-uniform form of the exponential time hypothesis for counting.

*Proof.* We give $\varphi$ two kinds of rule. The *lower* rules let $(x,y)$ end a compliant DAG exactly when $y=f(x)$. The *top* rules follow a fixed tree over the $K$ slots. Each of their messages names its node, and holds the seed on exactly the sets $I_i$ below it, with the sum of their values. A compliant DAG under the root unfolds to the full tree, so its $X$ is true. The makers prove the lower parts, the glue is the top, and we apply Theorem D with $v\le K/64$. In (b) to (d), each rule is checked in time $\mathrm{poly}(n_0)$, so $\varphi$ has a circuit of that size.

For (a) and (b), let $f_0$ be the function of (N) on $n_0$ bits. Let $f$ be its extension to a polynomial of degree $O(n_0^2)$ in $n_0/\log_2n_0$ variables, over a field of about $n_0^3$ elements. Then $n=O(n_0)$, $f$ takes time $W=2^{O(n_0)}$, and its graph decides $f_0$.

(a) Take one $\varphi$ for each constant $c'$, and pad messages to $\lambda$ bits, with $|\varphi|$ and $\log_2W'$ at most $\lambda$. Each leaf evaluates $f$ in time $W=\lambda^{c'}$, so $m=\mathrm{poly}(W)$, and the top is one node of arity $K=64p_0(4\lambda)$. Theorem D gives size $\lambda^{O(1)}$, with an exponent independent of $c'$, where (N) demands $\lambda^{\Omega(c')}$.

(b) The lower messages are $(x,\text{gate},\text{value})$, in a uniform circuit of $W=\sqrt T$ gates. The top is binary, with $K=64C$ and $t=O(KC)$, and one $\varphi$ serves all $K$, as in (d). Unless $C>\sqrt T/256$, this DAG fits, and $f_0$ has NSIZE at most $`\mathrm{poly}(n_0)\,C^{11}`$.

(c) Let $f$ be the multilinear extension of TQBF on $n_0$ bits, over a field of about $4n_0$ elements. A tree of depth $O(n_0)$ computes it, so $D=O(n_0)$ covers the binary top as well, and one $\varphi$ serves all $K$, as in (d). For $\lambda=O(n_0)$, the numbers $K$, $p$ and $t$ are $\mathrm{poly}(n_0)$. A maker's tree has $2^{O(n_0)}$ nodes whatever $\lambda$ is, so $q=2^{O(n_0)}\mathrm{poly}(\lambda)$, and a large enough multiple of $n_0$ for $\lambda$ brings the error below $1/16$.

(d) The counting polynomial has degree at most $`n<(\ell-1)/2`$. A lower message holds $x$, a prefix of $\beta$ and a partial sum. Theorem D holds by the same proof, with field elements for bits and $\ell^d\le K^2$ for $2^d$. One $\varphi$ serves every $\ell$ and every power of two $K\le 2^{n_0+6}$, if the messages name them and the design's polynomials are ordered by degree. Round $C$ up to a power of two, and put $K=64C$ and $t=O(KC)$. The tree fits, and the size is $\mathrm{poly}(n)K^5p^3t^2$. ∎

**Black-box constructions (sketch).** Part (a) also bars fully black-box constructions from one-way or collision-resistant functions. Its cheater makes only $\mathrm{poly}(\lambda)$ queries, and by Fatou's lemma it wins infinitely often on a constant share of oracles. With so few queries, no reduction can use it to invert a random oracle or find a collision.

### Merges that escape

The proof of Corollary 2 needs makers who see only their own piece of the seed. When the statements are partial sums of one low-degree polynomial that everybody knows, they can be merged. It is like sumcheck with challenges from a set so small that the provers can answer all of them in advance.

**Proposition 1 (related statements escape).** Let $H\subseteq H'\subseteq\mathbb F$, with $|H|=\Lambda$ dividing $|H'|=2D$. Let $f(y_1,\ldots,y_l)$ have degree at most $D$ in each variable, and cost $|f|$ to evaluate. Then the sums of $f$ over the subcubes of $H^l$ with a fixed prefix have unique proofs, with error $(q+v)2^{-\lambda}$, that merge along the $\Lambda$-ary tree of prefixes. A merge never evaluates $f$, and every node costs $\tilde O(\Lambda D\max(\lambda,2D/\Lambda)^l|f|)$.

*Proof.* Give each prefix $\bar y\in(H')^i$ a value, the sum of $f(\bar y,\cdot)$ over $H^{l-i}$. Its proof is the polynomial $\Psi$ through the values of its $2D$ children, with the proofs of $\lambda$ children drawn by $\mathcal O(f,\bar y,\Psi)$. V checks the degree of $\Psi$ and its sum over $H$, verifies the drawn children against $\Psi$, and evaluates $f$ at the leaves. A wrong $\Psi$ is right on at most half of $H'$, so a wrong value passes down to a leaf unless all $\lambda$ draws land there. Now argue as in Lemma 1.

To merge, interpolate the $2D$ children and keep $\lambda$ of their proofs. But a node of the tree has only $\Lambda$ children, so we map $H'$ evenly onto $H$, fixing $H$. The node at a prefix in $H^i$ carries the proofs of all $(2D/\Lambda)^i$ prefixes that map to it, each of size $O(D\lambda^{l-i})$. ∎

Lean proves that the honest proofs pass and that no other is found except with this error (`Sums.complete`, `Sums.base_sound`). The merge and its cost are on paper.

Take a sum of $T=\Lambda^l$ terms, of degree 2 in each bit of the index, so that $D=2\Lambda\log_2\Lambda$. For $\lambda=128$ and the best $l$, with the factors hidden in $\tilde O$ set to 1, [we compute](../../code/recursion/random-oracle-incremental-proofs/crossovers.py) that this cost first falls below $T|f|$ at $T=2^{68}$. At $T=\lambda^{c'}$ it is $\lambda^{O(\sqrt{c'})}|f|$, and whether one polynomial can serve every $c'$ is open.

**Announced lists and long keys (sketch).** If the list is announced in advance and needs no witnesses, then one maker can give a single Micali proof of all of it. Or let the glue have random access to a long key, a Merkle tree of all the values of $f$, where $|\mathbb F|>2K\deg f$. It can then send the restriction of $f$ to a polynomial curve through the $x_i$, and open the tree at random places on it.

### The barrier at real sizes

The process takes up to $SM$ steps, with up to $3S$ rows of $M$ columns, so $c$ has about $4SMt$ bits. At $\delta=1/72$ we have $M\approx 72^2p$. For lists $S=2KM$, which makes about $2^{28}Kp^2t$ bits, and for designs $S\approx 72\cdot 2^{d+1}K^3M^2t$, which makes about $2^{46+d}K^3p^3t^2$. These count in $q$. At $p=2^{20}$, $K=2^{18}$, $t=Kp$, $v\le 2^{12}$ and $\gamma\le 1/64$, Lemma 10 thus needs soundness against $2^{124}$ queries, and its circuit has more than $`n^2\,2^{124}`$ gates, far more than any real maker's work. And for an NP statement, the relation itself is already a nondeterministic circuit.

## 10. Part III: forgetting

We now turn to chains, where each prover reads what came before. For $j=1,\ldots,K$, *part* $j$ computes a message $\mu_j$ of at most $p$ bits from the state $`z_{j-1}`$ and an input $u_j$, with at most $m$ queries. Then *glue* $j$ computes $z_j$ from $`(z_{j-1},\mu_j)`$. In IVC, a part is a window of steps, its input is their witnesses, and its message is the state and proof at the end of the window.

The start $z_0$ is fixed, and all inputs and randomness are independent of each other and of $\mathcal O$. The last state is $z_K=(X,\pi)$, where $X$ is computed without $\mathcal O$. V asks at most $v$ points, and rejects the honest chain with probability $\gamma$. A *continuation* of $\mu_j$ runs from glue $j$ up to $z_K$, on inputs and randomness $\omega$. The whole chain, and a continuation of any message, each ask at most $t$ points, on any input and oracle.

We want to cut part $j$ off from the oracle, and run it on an imitation $Z$. Later parts may repeat some of its queries, to check its proof for instance, and they must get the same answers. But only $\mu_j$ may leave the part, so it cannot pass on a list of its queries. Instead we rehearse the future. A *decoy* is a continuation on a fresh $\omega$, and any point that the real continuation is likely to ask will probably turn up in one of $N\ge 1$ decoys. This gives an oracle-free scheme.

- The *setup* picks $j$ and samples $\mathcal O$ lazily. For each $`i<j`$, it runs part $i$, then $N$ decoys, then glue $i$, and it records every query and answer in tab. It outputs $`c=(j,z_{j-1},\mathrm{tab},Z,\omega_0,\ldots,\omega_N)`$, where $Z$ is an $(m+Nt)$-wise independent function.
- The *prover* runs part $j$ under $\mathrm{tab}\triangleright Z$, and sends its message $\mu$.
- The *verifier* $\mathrm V'(c,\mu)$ runs decoys on $\omega_1,\ldots,\omega_N$ under $\mathrm{tab}\triangleright Z$; let $U$ be the points that they ask. With a fresh $G$, it then runs the continuation on $\omega_0$ under $`\mathrm{tab}\triangleright Z|_U\triangleright G`$, and V under $\mathrm{tab}\triangleright G$.

**Lemma 11 (oracle removal).**

- (a) For uniform $j$, V′ rejects the prover with probability at most $\delta'=\gamma+v/K+m/(2.7N)$.
- (b) For any oracle-free prover P′, let $\mathcal A$ run the setup on $\mathcal O$, get $\mu=\mathrm P'(c)$, and run V′ with $\mathcal O$ for $G$ as far as $(X,\pi)$. Then $(c,\mu,X,\pi)$ and the verdict of V on $\mathcal O$ are distributed as under V′, and $\mathcal A$ asks $q\le(KN+1)t$ points.

*Proof.* Outside tab, $\mathcal O$ is uniform and independent of $(c,\mu)$, which gives (b). For (a), consider a world with one oracle $`\mathcal O^*`$, and $N$ decoys after every part. Let $S_j$ be the points of part $j$, $U_j$ those of its decoys, and $C_j$ all points asked before part $j$. The sets $(S_j\cup U_j)\setminus C_j$ are disjoint, so V meets the $`j`$th with probability at most $v/K$. Given $`\mathcal O^*`$ and part $j$, the real continuation and the decoys are independent and identically distributed. So each point of $S_j$ is asked by the real one alone with probability below $1/(2.7N)$.

Couple the two by $`\mathcal O^*=\mathrm{tab}\triangleright Z|_{S_j\cup U_j}\triangleright G`$, in which each point is uniform when first asked. Outside these two events, V′ sees the run of that world. ∎

Lean proves (a) as `Script.replay_indep`, and (b) as `Script.replay_equal` and `Script.adv_card`, for a finite domain, finite randomness and a deterministic P′.

So with the honest prover for P′, $\mathcal A$ is accepted on the real oracle except with probability $\delta'$, although the input of part $j$ reaches it only through $p$ bits.

**Theorem E (forgetting).**

- (i) *Knowledge.* Let the scheme be efficient, and its inputs efficiently samplable. Let each $u_j$ hold a uniform string $w$, such that any witness for $X$ yields either $w$ or, efficiently from the run's inputs, a collision of a hash in the step. Given collision resistance, there is a distribution on efficient provers $\mathcal A$ that are accepted except with probability $\delta'+\mathrm{negl}$. Every efficient black-box extractor, rewinding and programming at will, finds a witness for the $X$ that $\mathcal A$ outputs on $\mathcal O$ with probability at most $2^{p+1-|w|}+\mathrm{negl}$.
- (ii) *Soundness.* Let $u_j$ hold $(x_j,w(x_j))$, and let $\mu_j=(x_j,\pi_j)$, where now $|\pi_j|\le p$. Let $X$ be the list, false if some $x_j$ is, and let $t\ge|z_0|+|u_j|$ bound code and time, V's included. Suppose that every list of true statements is accepted except with probability $\gamma$, and that $\delta'\le 1/16$. Suppose that a false $X$ fixed before $\mathcal O$ is accepted with probability at most $1/16$, for provers with advice, $q=(KN+1)t$ queries and size $`2^p\,\mathrm{poly}(q,n)`$. Then $\mathcal L$ has circuits of that size.

*Proof.* (i) Let $\mathrm P'(c)$ be the honest prover, on an input drawn by a pseudorandom function of $c$. All other choices are wired into $\mathcal A$. The extractor sees only values of the map $c\mapsto\mu(c)$, and data that is independent of that function. If it changes $c$, it gets a message about an unrelated input. So all that it learns about the $w$ of the main run is one of $2^{p+1}$ strings.

(ii) Draw the $x_j$ from $\mathcal D$. By Lemma 11(a), $`\mathbb E_c\max_\pi\Pr[\mathrm V'\text{ accepts}]`$ is at least $7/8$ on half of $\mathcal D$. By (b), with a P′ that estimates this probability for every $\pi$, it is at most $1/8$ on a false $x$. Fix strings and randomness, and cover $\mathcal L$ as in Lemma 10. ∎

Lean formalizes one piece of this proof, the counting step that closes (i): if an output depends on $w$ only through one of $2^{p+1}$ strings, it equals $w$ with probability at most $2^{p+1-|w|}$ (`guess_bound`).

In succinct IVC or PCD, the number of steps can far exceed any fixed polynomial in $v$, $p$ and $\lambda$. So if the steps hash a witness into the state, take $N=\max(m,1)$, and $K=\max(2v,1)$ windows that each consume $p+\lambda$ bits. Then $\delta'\le\gamma+0.88$, so for small $\gamma$ the prover is accepted with constant probability, while the extractor almost never succeeds. Given collision resistance, the scheme is not black-box knowledge sound against provers as large as $\mathcal A$. The prover's statement is true, and an extractor that reads its code is outside the theorem. Appendix B turns to extracting just one block.

With $t$ about $Km$, $\mathcal A$ asks at most about $K^2m^2$ points. Its $Z$ must be about $Km^2$-wise independent, which is slow to evaluate as a polynomial. A pseudorandom function can stand for it, as in Proposition 3, at a negligible loss. Once the input of part $j$ is replaced by one independent of $c$, the honest prover and V′ use $Z$ as a black box, and Lemma 11(b) holds for any $Z$ independent of $\mathcal O$. Collision resistance gives a one-way function, and hence the pseudorandom functions that we use.

Item (ii) includes NP proofs that are made apart and merged with $v\le K/32$. It is vacuous unless $`p<\min(n,|w|)`$.

## 11. Possible, barred, open

| With the oracle alone | Answer | Source |
|-|-|-|
| A deterministic chain of known length $T$, with unique proofs, at overhead $2^{O(\log^{2/3}T)}$ | Possible | Corollary 1(b) |
| The same at polylogarithmic overhead, or with proofs that do not grow with the step | Open; known from LWE | Section 12 |
| Succinct proofs for general steps that call the oracle | Barred | [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) |
| Black-box extraction, with a small completeness error and $K\ge 2v$ parts that each hash more than $p+\lambda$ random witness bits | Barred, given collision resistance | Theorem E(i) |
| Soundness alone, for steps that consume witnesses | For lists, would give the statements circuits of size $2^p$ times a polynomial. With zero knowledge, barred given perfectly binding rerandomizable commitments. Otherwise open | Theorem E(ii); Theorem 1 of [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) |
| PCD for all predicates, fully succinct or at cost $T^{o(1)}$ on shared DAGs, against provers limited only to polynomially many queries | Barred under (N) | Corollary 2(a), (b) |
| Cheap PCD on trees for all predicates, against provers limited only in their queries | Would put TQBF in NP/poly, or give the counting polynomial nondeterministic circuits of size $2^{o(n_0)}$ | Corollary 2(c), (d) |
| Lists made apart, with short proofs, cheap merging and verifying, and $\gamma+\varepsilon$ noticeably below $1-v/K$ against provers limited only in their queries | Would give the statements small nondeterministic circuits | Corollary 3, in Appendix A |
| Fully succinct PCD against efficient provers | Barred under (N) if black-box from hashes (a sketch). LWE gives merging on trees for deterministic polynomial time | Section 9; [Paneth and Pass](https://eprint.iacr.org/2026/662) |
| Related or announced statements, long keys, or a state as long as the run | Possible in some cases | Proposition 1 and the sketches after it; Section 12 |
| Short proofs whose verifier makes more queries than these bounds allow | Open, apart from a conditional, asymptotic lower bound on the length for lists | [The lower bound on aggregation](../short-proofs/aggregation-proof-bits.md) |
| Makers who act after a beacon, a secret verifier, or quantum honest parties | Open | |

**A shielded ledger** merges strangers' proofs about hidden witnesses, which Part I cannot do. Theorems C, D and E(ii) are vacuous for it: its relation is already a small circuit, its proofs are longer than its statements, and validators can afford one query for each payment.

Theorem E(i) does apply to a ledger whose proofs use the oracle alone. If each payment hashes $w_1$ hidden random bits, net of what it publishes, then, given collision resistance, a proof that covers about $2v(p+\lambda)/w_1$ payments has no black-box extractor. For scale, take $p=81$ kB, the mergeable proof in one variant of [the recursive design](../systems/recursive-design-specification.md), and assume $v\ge 32$ and $w_1\le 300$ bytes. That makes at least $2\cdot 32\cdot 81{,}000/300\approx 17{,}000$ payments, against 910 in [a full block](../../conventions.md#working-values). But $v$ counts every point that the verifier asks, and verifying that proof takes [1,800 hash calls](../short-proofs/self-verifying-proof-coding.md#5-what-each-radius-costs). If each is a query, the same formula [gives](../../code/recursion/random-oracle-incremental-proofs/crossovers.out) about 970,000 payments, or over 1,000 full blocks. With $K=2v=3{,}600$ windows of, say, $2^{30}$ queries each, the prover $\mathcal A$ of Section 10 asks at most about $2^{84}$ points. So the theorem bears on proofs that are carried across many blocks.

## 12. Prior work, toys and Lean

### Interactive proofs

We return to the letters of Part I. For time $T$ and space about $s$, Theorem 5 of [Chen, Hong, Kalai and Xi](https://eprint.iacr.org/2026/1287) gives a prover of time $\mathrm{poly}(s,T,k)$ and a verifier of time $`2^{O(\sqrt{\log T})}\,\tilde O(s^2)\,\mathrm{poly}(k)`$. Theorem S adds unambiguity in this range, the bounds on the prover's time and space, and a verifier linear in $s$. Checksums, and folding after a random shuffle, come from Reingold, Rothblum and Rothblum (2016), [Rothblum and Rothblum](https://doi.org/10.1007/978-3-030-64378-2_5) (2020), and [Berger, Goyal, Hong and Kalai](https://arxiv.org/abs/2510.19075) (2025). Does the first of these protocols, recomputed depth-first, already give Theorems S and A at overhead $T^{o(1)}\mathrm{poly}(s)$, and Theorem B at $T^\gamma$ for each fixed $\gamma>0$? That is open.

### Incremental proofs

The table sets Theorem B beside other schemes, as their papers state them. Here $s$ stands for the space of the run.

| Scheme | Model | Cost | Every accepted proof extends |
|-|-|-|-|
| [Paneth and Pass](https://eprint.iacr.org/2023/1394) | LWE, hard for the time bound | $\mathrm{poly}(k,s,\log T)$; proof length independent of $s$ | Yes |
| [Chen, Freitag, Jin and Wichs](https://eprint.iacr.org/2025/1913) | LWE | The same | Yes, with unique proofs |
| [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) | LWE | $\mathrm{poly}(k,s,\log T)$ | Not treated |
| [Naor, Paneth and Rothblum](https://eprint.iacr.org/2019/1407) | Homomorphic encryption; designated verifier, or public if it is zero-testable | $`s\,\mathrm{poly}(k,\log T)`$; proof length independent of $s$ | No |
| [Choudhuri et al.](https://eprint.iacr.org/2019/549) | Random oracle | Polynomial, for self-reducible computations | Yes, with unique proofs |
| [Mour, Rosen and Rothblum](https://eprint.iacr.org/2025/1252) | Random oracle | $`\mathrm{poly}(k,s)\,T^\gamma`$, with a state longer than the run; allows witnesses | Yes, for the underlying PCP |
| Theorem B | Random oracle, also with quantum queries | $`\tilde O(s)\,\mathrm{poly}(k)\,2^{O(\log^{2/3}T)}`$ | Yes, with unique proofs |

In Paneth and Pass's terms, our scheme is *weakly efficient*: its costs are sublinear in $T$, rather than polylogarithmic. They credit the first nontrivial IVC from a falsifiable assumption to [Kalai, Paneth and Yang](https://eprint.iacr.org/2019/603), and it is of this kind. It uses bilinear groups, merges proofs in a tree whose fan-out exceeds $k$, and has proofs of length $2^{O(\sqrt{\log T\log k})}$. The same term appears in what Lemma 8 gives without closure (Section 7).

Mour, Rosen and Rothblum describe a hierarchy of proofs for blocks of growing length, due to Ostrovsky and Wichs, which is cheap on average if a single update may take time and space $T$. They point out that spreading its work over the updates lets one corrupt prover spoil the later proofs. Their setting is statistically sound, append-only proofs, and Theorem B solves the analogous problem here by uniqueness and the waiver rule.

The lower bounds of Barbara, Chiesa and Guan, and of [Guan, Riazanov and Yuan](https://eprint.iacr.org/2024/766) on delay functions, do not apply, since our step never calls the oracle. Nor does the bound of [Bangalore, Bhadauria, Hazay and Venkitasubramaniam](https://eprint.iacr.org/2022/1612) on encoding in small space, since the distance $\Delta$ of our syndromes is at most the prover's space.

### Barriers

Barbara, Chiesa and Guan leave open whether IVC and PCD for oracle-free steps can be ruled out in the random-oracle model. Corollary 2 bears on this only for schemes that use the oracle alone, and Theorem B only at a cost above polylogarithmic. [Chiesa and Yogev](https://eprint.iacr.org/2020/1427) and [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) study the limits of single arguments in this model, and [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) those of distributing a prover.

Learning the few points of an oracle that matter has a long history, in the work of [Unruh](https://eprint.iacr.org/2007/168), [Barak and Mahmoody](https://eprint.iacr.org/2008/032), [Canetti, Kalai and Paneth](https://eprint.iacr.org/2015/048), [Coretti, Dodis, Guo and Steinberger](https://eprint.iacr.org/2017/937), [Li, Li, Li and Liu](https://eprint.iacr.org/2024/830), and [Chen, Jin and Wichs](https://eprint.iacr.org/2026/184). The disjoint sets of new points are as in Hall-Andersen and Nielsen's Lemma 5, and the cover is as in [Arnon, Ben-David and Yogev](https://eprint.iacr.org/2024/1659), after [Fortnow and Santhanam](https://doi.org/10.1145/1374376.1374398). Designs, random lines and message compression are standard tools. Proposition 1 is related to the merges of Choudhuri et al. and of [Döttling, Lai and Malavolta](https://eprint.iacr.org/2019/650).

### Toys and Lean

[A toy implementation](../../code/recursion/random-oracle-incremental-proofs) runs Theorems S and B with $T\le 2^{12}$, and with $e$, $\Delta$ and $`a^*`$ shrunk so that cheating is common enough to count. Honest proofs [pass](../../code/recursion/random-oracle-incremental-proofs/toy/completeness.out), and its cheating provers succeed at [about the predicted rates](../../code/recursion/random-oracle-incremental-proofs/toy/cheats.out). The same folder [samples Lemma 11](../../code/recursion/random-oracle-incremental-proofs/checks/oracle_removal.out) on small schemes chosen to make it fail, and [a second folder](../../code/recursion/random-oracle-merging-limit) runs the steps of Theorems C, D and F and of Proposition 1 on small instances.

[The Lean development](../../lean/recursion/random-oracle-incremental-proofs) proves the parts named at each result, and its README lists them in one place. Corollaries 1 to 3, Theorem E apart from one count, and both appendices are on paper.

## Appendix A. The merge barrier at any error gap

Lemma 10 needs a verifier with at most $K/32$ queries. Yet in its frame the verifier misses the invented table with probability at least $1-v/K$, which is positive for every $`v<K`$. We show that this is enough. The barrier for lists holds whenever the completeness and soundness errors add up to less than $1-v/K$, and a gap $h$ costs only a power of $1/h$. The idea is to take the slack $\delta$ to be a small fraction of $h$, and to put the circuit's threshold inside the gap. The circuit then accepts a share $h/4$ of the true statements in place of a half, and we repeat until all are covered.

We use the model of Section 8, with two additions that will let a hash stand for the list.

- The makers and the glue read a *common string* $z_0$. The merged statement is $X=X(z_0,x_1,\ldots,x_K)$, and $t\ge n+p+|z_0|$. A frame chooses $z_0$ together with its slot $j$, independently of $\mathcal O$, and the code that selects a run's messages may read it.
- A frame may sometimes fail to make $X$ false. For each false $x$, the $X$ of column $`a^*`$ is true with probability at most $b_2$.

### The learner

Theorem C's process would be enough for any gap. We use a variant that guarantees more: once its string $c$ is fixed, the oracle outside tab looks fresh to every tree. [The lower bound on aggregation](../short-proofs/aggregation-proof-bits.md) builds on this.

The danger in Section 8 is that the revealed proofs say something about the oracle outside tab. The checker V′ uses fresh answers there, so it might accept where the real verifier would not. Suppose, for instance, that answers are single bits and that a proof gives away the XOR of two of them. Each answer alone is still uniform, but a verifier that asks for both catches a fresh oracle half the time. The cure is to ask for both ourselves and put them in tab. This spends the one bit of divergence that the proof brought in.

Theorem C does this only for the attacks that it needs. With unlimited computation we can do it for all trees at once, since working out the distribution of $\mathcal O$ given the revealed data takes time but no queries.

**(L) The learner.** While some deterministic tree has answers whose divergence from uniform, given everything revealed, exceeds $2\delta^2$, run that tree into tab.

Each round adds a point to tab, so the learner stops. Then, by Pinsker's inequality, no tree can tell $\mathcal O$ from $\mathrm{tab}\triangleright G$, for a fresh oracle $G$, with advantage above $`\sqrt{\delta^2\ln 2}<0.84\delta`$.

**Theorem F (certificates at any gap).** A frame with $S\ge M$ gives a distribution on strings $c$ of length $O(Spt/\delta^3)$, and an oracle-free randomized checker $\mathrm V'(c,x,u)$. Its certificates $u$ have length $O(p/\delta^2)$, and it takes time $\tilde O(pt/\delta^2)$ with lookups in $c$. Put $\mathrm{val}(x)=\mathbb E_c\max_u\Pr[\mathrm V'\text{ accepts}]$ and $q=2Sm+|c|+t$.

- (a) $`\mathbb E_{x\sim\mathcal D}\,\mathrm{val}(x)\ge 1-\gamma-b-5\delta`$.
- (b) For each false $x$, $\mathrm{val}(x)\le\varepsilon(q)+b_2+\delta$.
- (c) Let $h>0$ and $\delta=h/20$. Suppose that every distribution $\mathcal D$ on $\mathcal L$ has such a frame, with the same $S$ and with $\gamma+b+\varepsilon(q)+b_2\le 1-h$. Then $`\mathrm{NSIZE}(\mathcal L)=\tilde O(n^2(Sp+n)t)\,h^{-O(1)}`$. There is also a nondeterministic circuit for $\mathcal L$, of size $\mathrm{poly}(n,S,p,t,1/h)$, that guesses only $`O(np)\,h^{-O(1)}`$ bits.

*Proof.* As in the proof of Theorem C, reveal the frame and do the public runs. Then do the following $S$ times: run the learner, and then a row, which reveals a fresh message and runs all $M$ columns on it. Cut the process just before a uniformly chosen row, when the learner has stopped. The string $c$ holds everything revealed so far, with a fresh choice of $`a^*`$, $\sigma_0$, $\sigma_1$ and V's randomness for the columns $`a<a^*`$. The checker is that of Theorem C.

At most $2S$ proofs are revealed, so by Lemma 9 the rows and the learner together spend an expected divergence of at most $2S(p+1)$. Hence the row at the cut has mean divergence at most $2(p+1)$, and its column $`a^*`$ at most $2\delta^2$. Each round of the learner spends more than $2\delta^2$, so we expect at most $SM$ rounds in all. If more than $SM/\delta$ are needed, we stop, and let that $c$ reject everything. This has probability at most $\delta$, and it bounds $|c|$.

(a) The proof of Theorem C(a) uses only these two bounds on divergence, this loss of $\delta$, and the independence of $c$ from the statement in the row at the cut. So it applies unchanged.

(b) The cheater runs the process on $\mathcal O$ up to the cut, and takes the certificate $u$ that is best for $(c,x)$. It rebuilds the table $\tau$ as V′ does, and runs the glue of column $`a^*`$ under $\mathrm{tab}\triangleright\tau\triangleright\mathcal O$. Since $u$ is a function of $(c,x)$, it says nothing more about $\mathcal O$. Given V's randomness, the glue and V form a single tree, and the learner has stopped. So the probabilities that V and V′ accept differ by less than $0.84\delta$. The statement $X$ is independent of $\mathcal O$, and is false except with probability $b_2$.

(c) We cover $\mathcal L$ in stages. Let $\mathcal D$ be uniform on the true statements not yet covered, and put $\varepsilon'=\varepsilon(q)+b_2$. By (a), the mean of val over $\mathcal D$ is at least $\varepsilon'+3h/4$, so val is at least $\varepsilon'+h/2$ on a share $h/4$ of $\mathcal D$. By (b), it is at most $\varepsilon'+h/20$ on every false statement.

By Hoeffding's inequality, we can fix $O(n/h^2)$ strings $c$ whose mean gives every $\mathrm{val}(x)$ to within $h/20$. For each of them, we fix $O((n+|u|)/h^2)$ choices of the checker's randomness, which give its probability of accepting every $(x,u)$ to within $h/20$. The circuit guesses one $u$ for each string, rebuilds each $\tau$ once, and accepts if the mean estimate is at least $\varepsilon'+0.3h$. It accepts a share $h/4$ of $\mathcal D$ and nothing false, so $O(n/h)$ stages cover $\mathcal L$. For the first bound, it also guesses the results of all lookups in $c$, and checks them by sorting. ∎

The proof of (b) also covers a false $x$ chosen after $c$, provided that $\varepsilon(q)$ covers adaptively chosen statements and $b_2$ covers all false $x$ at once. The price is a cheater with unlimited computation. Part (c) need not pay it, since the same cover works with the process of Theorem C and its $q=4Sm+|c|+t$. For efficient makers, the cheater is then a circuit of size $\mathrm{poly}(q)$ with oracle-free SAT gates.

The learner can be run exactly on [a toy oracle of 15 points](../../code/recursion/random-oracle-merging-limit/learning_loop.py) ([output](../../code/recursion/random-oracle-merging-limit/learning_loop.out)). Without it, the probability that V′ accepts exceeds that of the real verifier by up to 0.333 in 120 trials. With it, at $2\delta^2=0.02$, the excess stays below 0.001, against Pinsker's bound of 0.083.

Part (c), with the frame of Lemma 10, gives the barrier for lists.

**Corollary 3 (lists at any gap).** Let every list of true statements be accepted except with probability $\gamma$, and let $X$ be false if some $x_i$ is. If $\gamma+\varepsilon(q)\le 1-v/K-h$ for some $h>0$, at $q=O(Kp(m+pt)/h^5)$, then $`\mathrm{NSIZE}(\mathcal L)=\tilde O(n^2(Kp^2+n)t)\,h^{-O(1)}`$.

At $v\ge K$ there is no gap left. The lower bound on aggregation carries the learner into that range, where it bounds the length of the merged proof under a stronger assumption than (N).

The corollary is as asymptotic as Lemma 10. The learner may add $SM/\delta$ trees of $t$ bits, so at $S=2KM$ and $\delta=h/20$ the string has about $2\cdot 20^5Kp^2t/h^5\approx 2^{23}Kp^2t/h^5$ bits, which count in $q$. At $p=2^{20}$, $K=2^{18}$ and $t=Kp$, that is about $2^{119}$ even when $h$ is near 1, against the $2^{124}$ of Section 9. The circuit also grows with $p$, even if the glue reads only a few bits of each proof. So it says nothing about proofs that are about as long as a maker's work, such as those that [Bünz et al.](https://eprint.iacr.org/2020/1618) merge by split accumulation.

### A hash in place of the list

Corollary 3 needs an $X$ that is false whenever some $x_i$ is, and the obvious choice, the whole list, is long. Theorem D has a short $X$, but only for values of a low-degree polynomial. For SAT, [Drucker](https://doi.org/10.1109/focs.2012.71) shows that a conjunction of many instances cannot be compressed to a short one unless the polynomial hierarchy collapses; [Bronfman and Rothblum](https://eprint.iacr.org/2021/842) discuss this, and study a computational form of compression. They credit instance compression to Harnik and Naor, and leave its computational form for conjunctions to future work.

So we hash the list, and let $X$ claim that the digest is the hash of some list of true statements. A digest has many preimages, so a false $x_i$ need not make this claim false. But a frame puts false statements only in slot $j$. It is enough that the digest determine this one entry, as long as the scheme cannot tell which entry that is. Such a hash is *somewhere statistically binding* (SSB), a notion of [Hubáček and Wichs](https://eprint.iacr.org/2014/669). We use a tree of two-to-one SSB hashes, as in Definition 3.1 of [Okamoto, Pietrzak, Waters and Wichs](https://eprint.iacr.org/2015/869).

**Assumption (SSB).** There is a tree of two-to-one hashes whose key is generated for a chosen leaf $j$, with two properties. Except with a negligible probability $`\varepsilon_{\mathrm{bind}}`$ over the key, any two lists with the same root agree at leaf $j$. And keys for different leaves are computationally indistinguishable, even to circuits.

**Lemma 12 (the hash frame).** Assume (SSB), and let $z_0$ be a key. Let $X$ consist of $z_0$ and the root of $(x_1,\ldots,x_K)$, and be true exactly when some list of true statements has that root. Suppose that, under every key, every list of true statements is accepted except with probability $\gamma$. Then every $\mathcal D$ has a frame with $S=2KM$, $b=v/K+\mathrm{Adv}$ and $`b_2=\varepsilon_{\mathrm{bind}}`$. Here $\mathrm{Adv}$ is the best advantage in telling the keys for two leaves apart, for a circuit large enough to make $S$ messages and do $S$ runs on a lazily sampled oracle.

*Proof.* Take the frame of Lemma 10, with a key generated for its slot $j$. If the key binds and $x$ is false, then every list with the root of a column has $x$ at leaf $j$, so $X$ is false.

The key now depends on $j$, so we must check that it does not steer V toward that slot. Fix a key $z$, and run the world in the proof of Lemma 10 with $z_0=z$. Let $P_i(z)$ be the probability that the real V asks a point of $`U_i\setminus\bigcup_{k<i}U_k`$. These sets are disjoint, so $\sum_iP_i(z)\le v$ for every $z$. As in that proof, we may take for $b$ the mean of $P_j(z)$, over a uniform $j$ and a key $z$ for leaf $j$.

Given $z$, a circuit can run this world and test the event for slot $j$, with its samples $(x,w(x))$ from $\mathcal D$ as advice. So replacing the key for leaf $j$ by a key for leaf 1 changes the mean of $P_j$ by at most $\mathrm{Adv}$. The key is then independent of $j$, and the mean is at most $v/K$. ∎

This circuit runs the makers, so the key must hide its leaf from circuits as large as their work. Hiding against circuits of polynomial size is enough when the makers, $S$ and $t$ are polynomial too.

The proof of Corollary 2 goes through Theorem D, and so it gets small circuits only for the values of a polynomial. The hash frame should give them for any language that PCD can prove.

**Conjecture (statements with witnesses).** Assume (SSB) against circuits of size $\mathrm{poly}(T)$, and take PCD for all predicates at cost $C$ on DAGs of $T$ nodes, as in Corollary 2(b). Let membership in $\mathcal L$ be shown by compliant DAGs of $W$ nodes, which may take witnesses. If $T$ is above a large constant times $CW$, then $\mathrm{NSIZE}(\mathcal L)=\tilde O(n^2C^5)$.

This is the size that Theorem F(c) gives for the hash frame at a constant gap, with $K=64C$, $p\le C$ and $t=O(KC)$. It is of interest only for $W$ above about $n^2C^4$, since a circuit of size $\tilde O(WC)$ can guess the DAG and check it. The predicate computes the hash and V reads its key, so the security parameter of the hash is at most $C$. Polynomial hardness is therefore enough only at $C=T^{\Omega(1)}$, and $C=\mathrm{polylog}\,T$ calls for subexponential hardness.

### Two variants of Corollary 2

In Corollary 2(a), a binary tree can replace the top node of arity $K$, so the barrier also holds for arity 2 and depth $O(\log\lambda)$. The messages in that tree are statements about deterministic polynomial time. So, under (N), at the same costs and against the same provers, it equally bars the *mergeable arguments* of [Paneth and Pass](https://eprint.iacr.org/2026/662), which combine proofs of any such statements along a tree. Their definition asks for an efficiently computable bound on the number of leaves below a statement, and each of our messages names its node, which gives that number. Their construction from LWE is sound against efficient provers, and is unaffected.

In Corollary 2(b), suppose that $C=\mathrm{poly}(\lambda,|\varphi|)$ on DAGs of up to $2^{\lambda^\eta}$ nodes, for a constant $\eta>0$, with error $\mathrm{poly}(q)2^{-\lambda}$. Then the same proof, without (N), puts EXP in NP/poly. Take $f_0$ in $\mathbf E$ and complete for EXP, and $\lambda=n_0^{c}$ with $c>\max(1,1/\eta)$. The DAG has $2^{O(n_0)}$ nodes and $q=2^{O(n_0)}$, so for large $n_0$ the DAG fits and the error is below $1/16$. The proof relies on sharing, since these DAGs unroll to far larger trees. Against efficient provers, [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) merge along any DAG of polynomial size, for languages that a trapdoor decides, from LWE or subexponential indistinguishability obfuscation. Corollary B3 of [the page on PCD from LWE](lwe-proof-carrying-data.md) limits the extraction of a faulty step at polynomial depth.

Like the corollary, both variants concern schemes that serve every predicate. They do not bar a scheme that only computes $f$, or one for predicates that carry the whole seed $Y$ in every message.

### Why the barrier for trees needs an assumption

Corollary 2(c) rules out cheap PCD for trees only if TQBF is not in NP/poly. Short of separating P from PSPACE, some such condition is needed, because a verifier with the power of PSPACE can search for the tree itself.

As in that part, the predicate $\varphi$ is an oracle-free Boolean circuit, so that $|\varphi|$ bounds the arity and the lengths of messages and witnesses. A tree is compliant if $\varphi(z,w,z_1,\ldots,z_k)=1$ at every node, where $z$ is the node's output, $w$ its witness, and $z_1,\ldots,z_k$ the outputs of its children. A leaf has $k=0$ and depth 1.

**Proposition 2 (PCD if P = PSPACE).** If P = PSPACE, there is a PCD scheme for all such $\varphi$ with no oracle, no setup and no randomness. It accepts every honestly proved compliant tree, and whatever the prover does, it accepts no $z$ that has no compliant tree. Its code, its proof length, and the times of its verifier and prover at a node of depth $D$ are polynomial in $|\varphi|$ and $D$. Hence an unconditional proof that no PCD has the costs of Corollary 2(c) would prove P ≠ PSPACE.

*Proof.* Let $\mathrm{Cp}$ be the set of $(\varphi,z,1^D)$ such that some compliant tree of depth at most $D$ has output $z$. To decide it, reject if $D=0$. Otherwise run through all $(k,w,z_1,\ldots,z_k)$ with $\varphi(z,w,z_1,\ldots,z_k)=1$, and accept if, for one of them, every $(\varphi,z_i,1^{D-1})$ is in $\mathrm{Cp}$. Each of the at most $D$ levels of this recursion keeps $\mathrm{poly}(|\varphi|)$ bits. So $\mathrm{Cp}$ is in PSPACE, and hence in P.

A proof is just a depth. The prover at a node receives proofs $1^{D_1},\ldots,1^{D_k}$ and outputs $1^D$, with $D=1+\max_iD_i$, or $D=1$ at a leaf. V accepts $(z,1^D)$ if $(\varphi,z,1^D)$ is in $\mathrm{Cp}$. If a cap on depth is fixed, V rejects longer strings unread, and completeness is for trees within the cap. The honest proof is the depth of a compliant tree, so it is accepted, and every accepted $z$ has a compliant tree. Both errors are 0. ∎

This verifier's time grows with the depth, and with the size of $\varphi$ as a circuit, so it does not meet the costs of Corollary 2(a) or (b). But if larger classes collapse to BPP, a randomized verifier meets them with empty proofs. For (b), we can decide whether $z$ ends a compliant DAG of any depth in time $2^{O(|\varphi|)}$, by listing every output that can be reached. For (a), where $\varphi$ is a machine and its time bound $W'$ is written in binary, we can decide in NEXP whether $z$ ends a compliant tree of at most $2^\lambda$ nodes, by guessing the tree. So an unconditional proof of (b) would show that BPP ≠ EXP, and one of (a) that BPP ≠ NEXP. Both separations are open.

## Appendix B. Efficient provers and extraction

### An efficient cheater, with a long string

The cheaters of Theorems C and F search for the best certificate, so those theorems say nothing about schemes that are sound only against efficient provers. We can still remove the oracle from such a scheme, if we let $c$ grow with the number $m$ of a maker's queries. We simply reveal everything that the frame's makers ask. Outside tab the oracle is then exactly uniform, and there is nothing to learn.

Take a frame, and let tab hold all the points of its makers and public runs. Put $c=(\text{frame},\mathrm{tab},Z)$, where $Z$ is an $(m+Mt)$-wise independent function. The honest prover runs the maker of slot $j$ under $\mathrm{tab}\triangleright Z$. Given $(x,\pi)$, the checker V′ picks $`a^*`$ and runs the columns $`a<a^*`$ under $\mathrm{tab}\triangleright Z$; let $U$ be the points that they ask. With a fresh oracle $G$, it then runs the glue of column $`a^*`$ under $`\mathrm{tab}\triangleright Z|_U\triangleright G`$, and V under $\mathrm{tab}\triangleright G$.

**Lemma 13 (a long string).** (a) For $x\sim\mathcal D$, V′ rejects the honest prover with probability at most $\delta'=\gamma+b+\delta$. (b) For any oracle-free prover P′, let $\mathcal A$ build $c$ on $\mathcal O$, get $(x,\pi)=\mathrm P'(c)$, and run V′ with $\mathcal O$ for $G$ until the glue outputs the merged proof. Then $x$ and the verdict of V on $\mathcal O$ have exactly the distribution that they have under V′.

*Proof.* Outside tab, $\mathcal O$ is uniform and independent of $c$, which gives (b). For (a), the maker and the columns ask at most $m+Mt$ points, so we may take $Z$ to be uniform, and $\mathrm{tab}\triangleright Z$ to be the real oracle. Then $\pi$ tells at most $p+1$ bits about it. By Lemma 9, the new answers of the $M$ columns have a total expected divergence of at most $p+1$, and those of column $`a^*`$ at most $\delta^2$. So taking the latter from $G$ changes the run by less than $\delta$. In the real run, V accepts and misses the points of $U$ outside tab, except with probability $\gamma+b$. ∎

The cheater $\mathcal A$ asks at most $S(m+t)+t$ points, which is $O(KM(m+t))$ for lists. For $Z$ we can take a random polynomial with $m+Mt$ coefficients, over a field wide enough to hold any point and any answer. Horner's rule then takes about that many multiplications for each value, and up to $Mt(m+Mt)$ for V′.

Lemma 11 bounds each of a part's $m$ points separately, and so uses a number of decoys proportional to $m$. Here Lemma 9's budget of $p+1$ bits does that job, so $M$ reruns are enough, however many queries the maker made.

For the rest of this appendix, a *list merge* is one that accepts every list of true statements except with probability $\gamma$, and whose $X$ is false if some $x_i$ is. The frame of Lemma 10 gives it $\delta'=\gamma+v/K+\delta$, which is small only when V makes far fewer than $K$ queries.

**Proposition 3 (an oracle-free argument; sketch).** Take a list merge with efficient makers, and with adaptive soundness against efficient provers. Let $(x,w(x))$ be efficiently samplable for $x\sim\mathcal D$. Given a pseudorandom function, $\mathcal L$ then has an oracle-free argument with adaptive soundness against efficient provers. It has proofs of $p$ bits, a reusable reference string that holds $O(KM(m+t))$ points, and a checker that takes time about $Mt$ with random access to that string. For $x\sim\mathcal D$, drawn independently of the string, its completeness error is $`\gamma+v/K+\delta+\mathrm{Adv}_{\mathrm{PRF}}`$.

*Proof sketch.* If P′ is efficient, then so is $\mathcal A$, and Lemma 13(b) carries soundness over, whatever $Z$ is. So we can make $Z$ a pseudorandom function, which is quick to evaluate. Its key is public, but the honest prover and the checker use it only as a black box. ∎

This is vacuous if the string could list every statement that $\mathcal D$ draws, if $Mt$ exceeds the time to decide $\mathcal L$, or if $w(x)$ is itself a witness of at most $p$ bits that can be checked in time $Mt$. At the sizes of Section 9, $`\delta<1/5`$ gives $M>25p$, so $Mt$ and the $KMp$ bits of the frame's proofs [both exceed](../../code/recursion/random-oracle-incremental-proofs/crossovers.out) $2^{62}$.

For comparison, [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808) build oracle-free succinct arguments for deterministic polynomial time from LWE. [Brakerski, Holmgren and Kalai](https://eprint.iacr.org/2016/459) (Section 6.1) observe a related step without an oracle. With a collision-resistant hash and their delegation scheme, an adaptively sound batch argument of knowledge gives a succinct argument of knowledge for NP, to which the barrier of [Gentry and Wichs](https://eprint.iacr.org/2010/610) applies.

### Extracting one block

Part III shows that a black-box extractor cannot recover a long forgotten witness. We might settle for one block of it, at a position that the extractor chooses in advance and hides from the prover. But a merge that allows this, with far fewer than $K$ verifier queries, already gives *private information retrieval* (PIR), in which a client fetches one block of a server's database without revealing which. [Di Crescenzo, Malkin and Ostrovsky](https://doi.org/10.1007/3-540-45539-6_10) show that nontrivial PIR implies oblivious transfer, a public-key primitive, so we should not expect it from hashes alone.

Let a statement be $x=(H(w_1),\ldots,H(w_W))$, for uniform blocks $w_i$ of $|w|$ bits. The hash $H$ is oracle-free and collision resistant, and its key is chosen independently of the extractor. A maker now gets the sampled blocks in place of a fixed $w(x)$; Lemma 13 and the frame of Lemma 10 need only that its input be independent of $\mathcal O$.

An efficient extractor $\mathrm E(j,i)$ sets the common string $z_0$ and plays the oracle, without rewinding, to an efficient prover that ends by running V. We ask that the prover's view, the verdict included, be $\varepsilon_1$-indistinguishable from a real one. We also ask that, except with probability $\kappa$, either V rejects or E outputs a preimage of hash $i$ in slot $j$. Both must hold for every $(j,i)$, for a prover that knows $j$ and is as large as the $\mathcal A$ of Lemma 13. Apart from the oracle and the block, this is the *somewhere argument of knowledge* of Choudhuri, Jain and Jin.

**Theorem G (extraction gives PIR; sketch).** Take a list merge for these statements, with efficient makers and such an extractor, and put $\delta'=\gamma+v/K+\delta$. Then there is an oracle-free one-round PIR for $W$ blocks, with a long request and a reply of $n+p$ bits. Its privacy error is $2\varepsilon_1$, and it fails with probability at most $`\mathrm{err}=\delta'+\kappa+\varepsilon_1+\mathrm{Adv}_{\mathrm{CR}}`$, where the last term is an advantage in finding collisions of $H$. If the views are statistically $\varepsilon_1$-close, then

```math
n+p+1\ge W\big((1-\mathrm{err}-\varepsilon_1)|w|-1\big).
```

*Proof sketch.* To fetch block $i$, the client draws $j$ uniformly, runs $\mathrm E(j,i)$ against the $\mathcal A$ of Lemma 13 until $c$ is built, and sends $c$ with the key of $H$ and a uniform pad. The server XORs the pad into its database, takes the result as its witness, and replies with the honest prover's $(x,\pi)$. The client finishes the run. E gives it a preimage of hash $i$, which is the padded block unless it is a collision. For every $i$, the request is within $\varepsilon_1$ of a real one. If that closeness is statistical, then a single reply must serve for all $W$ blocks, and Fano's inequality bounds its length. ∎

The PIR is nontrivial when $\mathrm{err}$ is small, and a statement and its proof are together shorter than the witness. This measures the reply alone: the request holds the pad, and so is longer than the database. With long blocks, small errors and statistically close views, the statement and proof cannot be much shorter than the witness. But the statement holds $W$ values of $H$, so the bound says nothing about $p$ unless $(1-\mathrm{err}-\varepsilon_1)|w|$ exceeds the length of one value by more than a bit.

Without an oracle, [Kalai, Vaikuntanathan and Zhang](https://eprint.iacr.org/2021/788) observe that a hash which is extractable at a hidden position is essentially a PIR. [Liu and Vaikuntanathan](https://eprint.iacr.org/2015/1061) count entropy in the same way, for databases of bits, to prove their Theorem 8. They too measure the reply alone, and they use the same pad for their Proposition 7.
