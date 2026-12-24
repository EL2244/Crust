# Fixed-size merging to a capped depth, from Ring-LWE and the soundness of single proofs

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, anyone can merge two proofs into one of the same size, and the result can be merged again. To trust a merged proof, we want to know that each payment it lists had a proof of its own. [The usual argument](../../07-recursion.md) assumes that a witness can be extracted from the top proof, then from the proofs inside that witness, and so on down. Can we assume only that each single proof is sound?

This page sketches a way, up to a depth $D$ fixed in advance. Each merged proof travels with a lattice digest of the proofs below it. The digest has a fixed size, so it cannot hold them all. But a reduction can plant a trapdoor in the public keys, unnoticed under Ring-LWE, and decrypt the one proof that it is after. Theorem 1, whose proof is a sketch, uses this to follow one listed payment down to its own proof. It assumes Ring-LWE, collision resistance and uniform keys, from a trusted string or an ideal expander. It also assumes that single proofs keep one size at all levels, can be verified in small pieces, and are sound on planted keys, even against a prover who holds the trapdoors. Theorem 2 proves that a merge with a fresh, long enough mask and randomized rounding shows nothing of its inputs beyond its own claim and level, if the keys are uniform and the proof system is witness indistinguishable.

The scheme is a design on paper, and its price is high. At depth 72, which our rule for levels needs, we estimate 1.3 MB for a merged proof with its digest, 6.5 s to prove a merge, and 5.2 GB of uniform keys. Each payment carries a short name, and a clash of names can block a merge. With $2^{16}$ possible names, the reduction loses 39 bits on the soundness of a single proof, which leaves 108 bits against a classical attacker, under the random-oracle heuristic for one level and for correct circuits of the sizes that we allow. These estimates are for a hash-based proof system that [a companion page](local-merge-verifier.md) lays out, also on paper. By comparison, our [recursive design](../../11-designs.md) merges hash-based proofs by assuming extraction, and its smaller variant takes 81 kB and [about 0.7 s](../systems/build-timings.md) for a merge.

## The idea

**A digest that can hold any one proof.** Start with a chain. A wallet makes a proof $\pi_0$, then $\pi_1$ proves that $\pi_0$ verifies, and so on. Give each level $l$ a public uniform matrix $K_l$, start from $E_0=0$, and let $\pi_l$ also prove that its digest is

```math
E_l=E_{l-1}+K_l\,(E_{l-1},\pi_{l-1}).
```

We ignore noise and rounding for now. Suppose that we hold $E_3$ and want $\pi_1$. Under Ring-LWE we can replace the keys by ones that look the same, but for which we know a short vector $\xi$ with $\xi^\top K_3\approx0$ and $\xi^\top K_2\approx(-\xi^\top,\mathrm{enc})$. Here enc is an encoding that survives noise. Then

```math
\xi^\top E_3\approx\xi^\top E_2\approx\xi^\top E_1-\xi^\top E_1+\mathrm{enc}\,\pi_1.
```

So level 2 wipes whatever $\xi$ saw before and loads $\pi_1$, and level 3 passes it up unchanged. We call $\xi$ a *reader* for level 2.

**Going down.** The reader for level 3 must find an accepted $\pi_2$ in $E_3$, or else $\pi_3$ proves something false. Likewise the reader for level 2 must find an accepted $\pi_1$ in $E_2$. But we hold only the top digest, so we also need to know that the levels above passed this reader's value up unchanged. We could plant a reader for every level and check every proof on the way. But each reader needs rows of $E$ for itself, and the digest would grow with the depth.

**Sentinels.** So the digest has room for just two readers, which leapfrog down the chain, and for a few narrow secret vectors called *sentinels*. In effect, each sentinel contains a hidden random multiple of a reader for every lower level. Each statement holds a short *fingerprint* of its digest, from which we can read the sentinels' values on that digest. Now compare the sentinels on the top digest with their values in the statement that we have reached. If they agree, then the next reader down very likely agrees too, since an attacker who does not know the multipliers cannot make the errors cancel.

Agreement is only up to noise, and we cannot afford a tolerance that grows by a factor at each level. But as the readers are mixed in one by one, the sentinels' offset takes a random walk in many dimensions, and such a walk seldom returns once it has left the origin. If it ends near the origin, it was probably near the origin all along. Readers, sentinels and the walk come from [merged sentinels](merged-sentinels.md). Here the multipliers are Gaussian ring elements, so three sentinels are enough at depth 72, where that page takes 54 at depth 64.

**From a chain to a merge.** A merge has two children, and the digest should follow the one that holds the reduction's target. The merger must not learn which that is. So each listed payment has a short *name*, and the planted keys encrypt the target's name. The merger evaluates, under encryption, a polynomial that is 1 on the names of one child and 0 on those of the other. The encrypted bit selects the child.

## 1. Assumptions and tools

### Objects

An *object* is a statement, a proof and a digest, $(\mathrm{st},\mathrm{pf},E)$. The statement $\mathrm{st}=(l,x,F)$ holds a level $l\le D$, a *claim* $x=(L,\mathrm{an})$ and the fingerprint $F=\mathrm{An}(E)$. The anchor $\mathrm{an}$ is the ledger state that the claim refers to. The list $L$ holds pairs $(w,\mathrm{nm})$, where the *item* $w$ is a hash that identifies what one wallet proved, and its name $\mathrm{nm}\in[M]$ is fixed when the item enters. Wallet proofs are the *leaves*, at level 0. We put $D'=D+1$.

The test $\mathrm{Parse}(\mathrm{st})$ checks that $L$ is strictly sorted by item between two end markers and has at most $n$ pairs, that every field is in range, and that $l$ follows the level rule of Section 4. The test $\mathrm{Edge}(x';x,\mathrm{adv})$ relates a parent's claim $x'$ to a child's claim $x$. Either the anchors are equal, or the advice $\mathrm{adv}$ shows that the parent's anchor extends the child's. So objects on different forks do not merge.

### The proof system

We take a complete argument system $\Pi$ whose reference string is a function of the circuit. Level $l$ has circuit $C_l$ and verification key $`\mathrm{vk}_l`$, and the verifier is $V$. We assume four things, the last for Theorem 2 only.

**Local form (LF).** A fingerprint is much shorter than a proof, so the reduction will only ever see a small piece of a child through it. A bad child must therefore be bad in some small piece. The child's *payload* $\pi\in R_p^t$ holds its statement, in fixed positions, its proof, and advice that the parent computes. The payload is cut into *units*. There are $\nu_V$ polynomial-time checks $`\mathrm{Loc}_k`$, each of which reads the parent's statement $\mathrm{st}'$ and a *window* $I_k$ of a few units. Every unit shows $l$, the checks tie these copies together, and any two neighbors in $L$ share a window.

If all checks pass, then $`V(\mathrm{vk}_l,\mathrm{st},\mathrm{pf})=1`$, Parse and Edge hold, and $`l<l'`$. For a leaf, its own verifier replaces $V$, and $F=\mathrm{An}(0)$. Conversely, if these conditions hold, some advice makes all checks pass.

**Closing size (CL).** One payload size, and one polynomial bound on $|C_l|$, serve all levels.

LF and CL hold if verification keys are short and $V$ runs in time $\mathrm{poly}(\lambda,|\mathrm{st}|,\log|C|)$. Take the values on the wires of $V$ as advice, and check each gate on three units. But if $V$ reads its whole circuit, then $|C_l|$ grows exponentially in $l$ and CL fails.

**Culpable soundness (CS).** It is hard to prove a false statement and also supply evidence that it is false (see Appendix J of [Fauzi and Lipmaa](https://eprint.iacr.org/2015/1112)). Our evidence is the reduction's trapdoors. For level $j$, the setup picks one of $n_j\le2(D'-j)\nu+(D'-j)^2$ games from Section 3, which also defines $\nu$, and plants that game's keys. It outputs $\mathrm{gk}$: the game, the keys, the lower verification keys and the secrets. Of this, $\Pi$ reads only the circuit $C_j$. The attacker sees all of it, and wins with an accepted proof of a statement that the game's efficient test finds *guilty*. Its probability of winning is $`\mathrm{CS}_j`$, so the games of level $j$ add up to $`n_j\mathrm{CS}_j`$. We write CS for the largest $`\mathrm{CS}_j`$.

Ordinary adaptive soundness for these planted circuits, with the trapdoors in the prover's hands, implies CS. Soundness on uniform keys does not, since there almost every $E$ has a witness. For a proof system on a real hash, CS is our own assumption.

**Witness indistinguishability (WI).** A non-uniform attacker tells apart proofs made from any two witnesses of one statement with advantage at most $e_W$.

### Rings and rounding

We use three rings, $R=\mathbb{Z}[X]/(X^N+1)\supset R_J\supset R'$, of power-of-two degrees $N$, $N_J$ and $d'$. An element of $R$ has $N/d'$ components in $R'$, and $\mathrm{Tr}$ takes component 0. A unit of the payload is a set of such components. The norm $|\cdot|$ is the Euclidean norm of the coefficients, $`|\cdot|_{\mathrm{op}}`$ is the operator norm of multiplication, $`[\cdot]_q`$ is the centered residue, and $D_s$ is the discrete Gaussian of width $s$.

There are three moduli too. Payloads live modulo a power of two $p$, digests modulo a prime $q\equiv1\pmod p$, and keys modulo a prime $Q=Pq+c_Q\equiv5\pmod8$, with $c_Qp\ll P$. We write $y=\mathrm{rnd}(v)$ if $y$ has coefficients of size at most $(q+1)/2$ and $v=Py+\mathrm{low}\bmod Q$ with $`|\mathrm{low}|_\infty\le P+c_Q`$.

A digest has a *header* row, two groups A and B of $t$ rows each for the two readers, and $2u$ *lanes*: $u$ for the sentinels and $u$ for the *helpers* that Section 3 mixes into them. The group rows are rounded with a coarser step $CP$, so that their coefficients are multiples of $C$, of size at most $q/2+C$, and $`|\mathrm{low}|_\infty\le CP+c_Q`$. A digest is *in range* if its group rows have this form and its other coefficients have size at most $(q+1)/2$. Of a lane we keep only Tr, and Proj is the map that drops the rest.

Only the security proof uses the encoding, $`\mathrm{enc}(m)=[2^{-(o+1)}(q-1)/p]_q\,m`$, where $o$ is a small integer from Lemma W. Decoding, Dec, first multiplies by $2^{o+1}$, and so does any test for nearness to a codeword. An error $\Delta$ is *large* if $`|[2^{o+1}\Delta]_q|_\infty>q/4p`$. We require $`2^{o+1}(3B_x+B_J)<q/4p`$, where $B_x$ bounds a reader's noise and $B_J$ a fingerprint's.

### The walk

The sentinels' offset is a vector $`y\in(R'_q)^u`$. One step takes it to $y+\rho\eta$, where the attacker influences $\eta$, and $\rho\in(R')^{u\times u}$ is drawn afterward with coefficients from $`D_\tau`$. Each step also adds noise of norm at most $B$ in each lane. We measure nearness to the origin by a potential that is 1 at the origin, falls off far away, and barely rises in expectation whatever $\eta$ is.

Over the complex numbers, we could use a smoothed Green's function, capped at 1:

```math
\mathrm{Gr}_r(Y)=2^{u-1}\left(1+|Y|^2/r^2\right)^{1-u}.
```

Modulo $q$ there is a second way back to the origin. Let $X'$ generate $R'$. The element $\varpi=1-X'$ has algebraic norm 2, with $(2)=(\varpi)^{d'}$, so it divides about half of all multipliers. A short element divided by $\varpi$ can look huge modulo $q$, and yet half of the multipliers make it short. We therefore clear such denominators by taking $`Y=[2^oy]_q`$, and count how many there were: $`k(Y)=od'-\min(od',\mathrm{ord}_\varpi Y)`$. Odd primes cause less trouble, because their least norm $N_0$ is large: 257 at $d'=64$.

With a smoothing error $\varepsilon$, put $c_0=(1+\varepsilon)^u(1+1/(2^u-2))$, $`b_w=2^o\sqrt u\,B`$ and $r_i=1.2(D+2-i)b_w$. The potential at level $i$ is

```math
g_i(y)=\min\left(1,\ \mathrm{Gr}_{r_i}(Y),\ c_0^{D+2-i}\,2^{-k(Y)}\right).
```

The radius $r_i$ grows only linearly on the way down. Write $\tilde g_i$ for $`g_{i+1}`$ with the intermediate radius $r_i-b_w$.

For target errors $\delta$ and $\delta_3$, put $\mu=(\delta/2)^{1/u}$, $\mu_3=\delta_3^{1/u}$ and $\alpha(m)=\sqrt{18/(md')}/\tau$. Let $R_1$ be the norm at which $`\mathrm{Gr}_{r_1}`$ falls to $\delta/2$, and put $R_r=R_1\alpha(\mu)$ and $R_2=R_r+2^oB$. The set Sm of *small steps* holds those $\eta$ with $`|[2^o\eta_b]_q|\le R_r`$ in every lane $b$.

**Lemma W (the walk over a ring).** Let $u\ge2$, and let $`\eta_{\mathrm{sm}}=\eta_\varepsilon(\mathbb{Z}^{ud'})`$ be the smoothing parameter. Assume that:

- the errors satisfy $\mu,\mu_3>(1+\varepsilon)/N_0$ and $2\cdot0.621^{d'}\le\varepsilon\le\delta/8u$;
- the width satisfies $`\tau\ge\eta_{\mathrm{sm}}\max\big(\sqrt{3/\mu},\sqrt{3/\mu_3},(2^{u+1}/\delta)^{1/2u}\big)`$ and $N_1:=(\tau/(0.7\sqrt{d'}))^{d'}\ge2^{od'}$;
- $od'\ge D'\log_2c_0+\log_2(4/(\delta\mu))$;
- the moduli satisfy $2R_2\alpha(\mu_3)\le q/4p$ and $`16u\tau\sqrt{d'}\max(R_1,R_2)<q`$, and $`\mathrm{Gr}_{r_1}`$ is at most $\varepsilon$ at norm $q/8$.

Let the lanes of $\chi$ have norm below $B$, and those of $\chi'$ below $B/5$. Then the following hold, up to an added $\varepsilon$.

- (W0) $`g_{i+1}(y+\chi')\le\tilde g_i(y)`$, and $g_i(\chi)=1$.
- (W1) If $\eta\in\mathrm{Sm}$, then $`\mathbb{E}\,\tilde g_i(y+\rho\eta)\le g_i(y+\chi)+\delta`$.
- (W2) Otherwise $`\mathbb{E}\,\tilde g_i(y+\rho\eta)\le\delta`$.
- (W3) If $\Delta$ is large, and the $\gamma_b$ have independent coefficients from $`D_\tau`$, then $`|[2^o(y_b+\mathrm{Tr}(\gamma_b\Delta))]_q|\le R_2`$ holds in all $u$ lanes with probability at most $\delta_3$.
- (W4) For uniform $`\mathrm{ph}\in(R'_q)^u`$, the probability that $\eta$ and $\eta-\mathrm{ph}+\chi$ both lie in Sm is at most $(6R_2/q)^{d'}$.

*Proof sketch.* The second appendix proves W4 in full. The rest follows Lemma 1 of [merged sentinels](merged-sentinels.md), with three facts about Gaussian multipliers.

(G0) A coset of an ideal $I$ has mass at most $`(1+\varepsilon)/\min(\mathrm{Nm}\,I,N_1)`$. Indeed $`\lambda_1(I^{-1})\ge(\mathrm{Nm}\,I)^{-1/d'}`$, so by [Banaszczyk](https://doi.org/10.1007/BF01445125)'s bound $I$ is smooth at width $`0.7\sqrt{d'}(\mathrm{Nm}\,I)^{1/d'}`$. If that width exceeds $\tau$, the Gaussian weight of $I$ at $\tau$ is at most its weight at that width.

(G1) The mean of $\exp(-\theta|A+\rho H|^2)$ is a Gaussian sum whose form has eigenvalues $\pi/\tau^2+\theta|H_v|^2$, over the complex embeddings $v$. Lower $\theta$ wherever this exceeds $`\pi/\eta_{\mathrm{sm}}^2`$, which still leaves a factor $`(\eta_{\mathrm{sm}}/\tau)^2`$ per lane. Poisson summation then bounds the mean by $1+\varepsilon$ times its continuous value.

(AC) If $\Pr[|A+\rho h|\le T]>m$, then $`|h|<T\alpha(m)`$, for $m=\mu$ or $\mu_3$. This is G1 at $\theta=T^{-2}$, with $\prod(1+x_v)\ge1+\sum x_v$ and $\sum_v|h_v|^2=d'|h|^2/2$.

An element of $R'$ with coefficients from $`D_\tau`$ is longer than $\tau\sqrt{d'}$ with probability at most $2^{-d'}$, and we leave such multipliers out of the sets below. In W3 this concerns one component of each $\gamma_b$, and costs $u2^{-d'}\le\varepsilon$. The reduction conditions $\rho$ on having none and on being invertible modulo $Q$, which by G0 costs $\varepsilon$.

For W0, use $(a+b)/(r+b)\le\max(1,a/r)$. Adding $2^o\chi$ does not change $k$ unless the sum wraps modulo $q$. In that case its norm exceeds $q/4$, so Gr is below $\varepsilon$.

For W1, steps are below $q/8$. If $`|Y|_\infty>q/4`$, the new point has norm above $q/8$, so the left side is at most $\varepsilon$. Otherwise nothing wraps, and the new point is $Y'=Y+\rho H$ with $`H=[2^o\eta]_q`$. Now Gr is a $\mathrm{Gamma}(u-1)$ mixture of the functions $\exp(-\theta|Y|^2/r^2)$. So G1 lets us compare with a continuous Gaussian step, independent across embeddings and isotropic in $\mathbb{C}^u$ at each. Along such a subspace $(r^2+|Y|^2)^{1-u}$ has nonpositive Laplacian, so its mean does not rise. The lowered values of $\theta$ add at most $\delta/4$. By G0, the order at $\varpi$ rises by $m$ with probability at most $((1+\varepsilon)2^{-m})^u$, so the mean of $2^{-k}$ grows by a factor of at most $c_0$.

For W2, fix a long $H_b$ and one lane. Let $Z$ be the set of multipliers of $H_b$ that give $|Y'|\le R_1$ and $k\le k_0=D'\log_2c_0+\log_2(2/\delta)$, and suppose that its mass exceeds $\mu$. Two members differ by some $d_1$, and their results by some $d_2$. Cross products of such pairs vanish modulo $q$ and are below $q/2$, so $d_2=d_1h$ for a single $h$ in the number field. Then $Z$ lies in a coset of the ideal $`\{a:ah\in\varpi^{od'-k_0}R'\}`$. By G0 this ideal is $(\varpi^m)$ with $2^m\le2/\mu$, so $h$ is integral. Also $Z$ lies in a coset of the annihilator of $H_b-h$ modulo $q$, so $h\equiv H_b$ by G0 again. By AC, $h$ is short, so $H_b=h$ has norm below $R_r$, a contradiction. The lanes are independent.

For W3, argue as for W2 on one large component. Now $2h$ is integral, equals $`[2^{o+1}\Delta]_q`$, and has norm below $2R_2\alpha(\mu_3)$. ∎

[The Lean beside this page](../../lean/recursion/capped-fixed-size-merging) proves variants of these clauses for one step at $o=1$. They are `RingWalk.ring_const_good` for the second half of W0 and, at $d'=64$, $u=3$ and $\tau=34$ as in Section 7, `Walk64.small_step` for W1, `Walk64.large_step` for W2 and `Walk64.large_error` for one lane of W3. The errors there are $1/50{,}000$ for W1 and W2, and $1/60$ for that lane. There the potential is the least of the values at the complex embeddings, with radii different from ours. In particular, the event for W3 is smaller. At the moduli of Section 7 its radius is $q/p=2^{54}$ at every embedding, whereas an element of norm $R_2=2^{54.4}$ can reach $2^{56.9}$ at one embedding. That radius is also below [the radius of small steps](../../code/recursion/capped-fixed-size-merging/params.out) that the variants of W1 and W2 need over 72 levels at our noise bound. Hence the Lean supports the method but does not prove the lemma as stated. Nothing else on this page is proved in Lean.

### Duals

Readers and sentinels are made of *duals*: short vectors $\psi=(-s,c)$ with a secret $s$ on the header, coefficient 1 on a *pivot* row, and lane coefficients in $R'$. A dual has *message* $f$ on a key column if $\psi^\top\mathrm{col}=f+e$ with a short noise $e$. We *plant* it by solving this equation for the column's pivot entry, taking rows in the order header, groups, helper lanes, sentinel lanes. It is *free* on the column if the pivot entry is uniform instead. Its *phase* on a digest is $`\varphi_\psi(E)=\mathrm{Tr}(\psi^\top E)`$. A sentinel is one dual, and a reader is $t$ of them, one for each row of its group. The proof changes keys in two ways.

**Step P.** Planting or freeing a dual that nothing else reads costs one Ring-LWE advantage, $e_K$. A message that is linear in $\psi$ itself, like the reader's $-\xi^\top$, is only a shift of the header entry.

**Step H.** We also need to free a dual $\psi$ after it has been mixed into the sentinels as $`\omega'_a=\omega_a+\gamma_a\psi`$, with secrets, noises and messages added alike. Each $`\omega'_a`$ is then a hint about $\psi$, blurred by the wider $\omega_a$. Let $`s_0\ge\sqrt2\,\eta_{\varepsilon'}(\mathbb{Z}^N)`$ with $\varepsilon'\le1/4$. Give the secret and noise of $\psi$ width $2s_0$, and let those of $\omega_a$ have an independent part $y_a$ of width at least $`2s_0|\sum_a\gamma_a^*\gamma_a|_{\mathrm{op}}^{1/2}`$. Solve the sentinels' pivots from $\omega'$. Then the pivot row of $\psi$ can be made uniform, at the cost of $e_K$ and a factor $1+2\varepsilon'$ for each ring entry of its secret and noise.

The first appendix proves this as Theorem H3 and Corollary H4, which list the exact conditions. The second checks them for Theorem 1. Its *tail clause* covers the rare multipliers that exceed the norm bound, so that these keep their product distribution throughout.

### The fingerprint

The fingerprint $\mathrm{An}(E)$ is $J\cdot\mathrm{dig}(E)$, rounded to nearest, where $J$ is a uniform matrix over $R_J$ modulo $q_J$ and dig splits $E$ into small digits. In a relation, $F=\mathrm{An}(E)$ allows any digits and rounding errors that are in range. Apart from one header row, rows are sent as components in $R'$.

A row of $J$ can be planted, with a secret of its own and at the cost of a Ring-LWE advantage $e_J$, so that it reveals a linear function of $E$. One row is too imprecise for a phase modulo $q$. So a *fingerprint lane* for $\psi$ is $`n_\ell`$ rows, or *limbs*, where limb $m$ reveals a value $`\mathrm{ph}_m(F)`$ near $`2^{\mathrm{wl}\cdot m}\varphi_\psi(E)/q`$ modulo 1. Each limb shows $\mathrm{wl}$ more bits. A tuple is *$`b`$-close to the limbs of* $f$ if it is within $b$ of $`(2^{\mathrm{wl}\cdot m}f)_m`$ in the sup norm. We reassemble any tuple from its top limb down, and $`\mathrm{Ph}_vF`$ is the result, scaled to modulus $q$, for the lanes $v$.

The reduction also reads a child's fingerprint out of the child's payload, and needs that reading to be linear. So we require a layout:

- (Lay) Each coefficient of $F$ fills the top bits of a payload coefficient. Then $`\mathrm{ph}_m(F)`$ is within $b'$ of $`\mathrm{Tr}(\Lambda^m\,\mathrm{enc}\,\pi)/q`$, for a vector $\Lambda^m$ supported on $\nu_F$ windows.

The second appendix defines the error $b'$. Put $`b^+=b'+|\Lambda|_1B_x/q`$ and $`B_J=\sqrt{d'}\,(qb^+2^{-\mathrm{wl}(n_\ell-1)}+1)`$. That appendix proves two facts about rows whose secrets and noises are short enough:

- (An1) If $F=\mathrm{An}(E)$, a lane for $\psi$ is $b'$-close to the limbs of $`\varphi_\psi(E)/q`$.
- (An2) Let $1\le k\le\min(2\nu_F+6,2^{\mathrm{wl}})$ and $`(2\nu_F+7)b^+<2^{-(\mathrm{wl}+1)}`$. A tuple that is $kb^+$-close to the limbs of $f$ has $|\mathrm{Ph}-qf|\le kB_J$.

A fingerprint has three *banks* of $u$ lanes, with $u\ge3$. It also has enough rows to reveal one window of what a reader sees, and these have their own $b'$ and $B_J$.

### The selector

The selector, Sel, is a relation that turns two lists $A_1,A_2$ into a Ring-LWE ciphertext $(\mathrm{sa},\mathrm{sb})$. When its keys are planted at a *target name* $\beta$ that occurs in one of the lists, the ciphertext says which: for a secret $\mathrm{sig}$, the value $\mathrm{sb}-\mathrm{sig}\cdot\mathrm{sa}$ is near $P$ if $\beta$ is in $A_1$, and near 0 otherwise.

The prover picks a polynomial Bz over $`\mathbb{F}_Q`$ that is 1 on the names of $A_1$ and 0 on those of $A_2$. The planted keys encrypt the powers of $\beta$, packed $n_1$ to a ring element in reverse order. Multiplying them by blocks of coefficients of Bz puts $\mathrm{Bz}(\beta)$ in the constant term, with garbage at the exponents $`0<|k|<n_1`$. One key switch removes the garbage. This is leveled homomorphic encryption, and its cost grows with the length of the list and not with the number of names.

In the details, letters are local. Identify names with distinct elements of $`\mathbb{F}_Q`$, so $M\le Q$. Let $n\le n_1n_2$ with $n_1\mid N$, and $R''=\mathbb{Z}[X^{n_1}]\subseteq R$. Each $y\in R$ is $`\sum_{c<n_1}X^cy_c`$ with unique $y_c\in R''$, and we put $\mathrm{Cl}(y)=y_0$. Fix gadgets $`(g_\iota)_{\iota<\ell}`$ and $`(g'_\iota)_{\iota<\ell'}`$ that express every residue modulo $Q$ with digits of size at most $\Delta$ and $\Delta'$. Section 2 multiplies the encrypted bit by a vector that is cut into $m$ pieces with public weights $`h_1,\ldots,h_m\in\mathbb{F}_Q`$. So the ciphertext has one body $`\mathrm{sb}_j`$ and one secret for each piece $j$. The description above is the case $m=1$, $h_1=1$.

*Keys.* These are uniform in $R_Q$: headers $`a_{i\iota}`$ with bodies $`b_{i\iota}^j`$, for $`i<n_2`$ and $`\iota<\ell`$, and switch headers $`\bar a_{c\iota}`$ with bodies $`\bar b_{c\iota}^j`$, for $`c<n_1`$ and $`\iota<\ell'`$. That is $(m+1)(n_2\ell+n_1\ell')$ ring elements.

*Relation.* The witness holds integers $`|d_{i\iota k}|\le\Delta`$, for $`k<n_1`$, and elements $`\bar D_{c\iota}\in R''`$ with coefficients of size at most $\Delta'$. Put

```math
D_{i\iota}=\sum_kd_{i\iota k}X^k,\quad\mathrm{Bz}(Y)=\sum_{i,\iota,k}g_\iota d_{i\iota k}Y^{n_1i+k},\quad a'=\sum D_{i\iota}a_{i\iota},\quad b'_j=\sum D_{i\iota}b_{i\iota}^j.
```

The relation tests, modulo $Q$, that Bz is 1 on the names of $A_1$ and 0 on those of $A_2$, and that

```math
a'=\sum_{c,\iota}X^cg'_\iota\bar D_{c\iota},\quad\mathrm{sa}=\sum\bar D_{c\iota}\bar a_{c\iota},\quad\mathrm{sb}_j=\mathrm{Cl}(b'_j)+\sum\bar D_{c\iota}\bar b_{c\iota}^j.
```

*Planting at $\beta$.* Draw secrets $`s_j,\mathrm{sig}_j`$ and noises $`e_{i\iota}^j,\bar e_{c\iota}^j`$ independently from $D_s$, where $s^2$ is rational and at least $`2\eta_{\varepsilon'}(\mathbb{Z}^N)^2`$, so that Lemma H2 can sample them. Set

```math
b_{i\iota}^j=s_ja_{i\iota}+e_{i\iota}^j+Ph_jg_\iota\,\beta^{n_1i}\sum_{k<n_1}\beta^kX^{-k},\qquad\bar b_{c\iota}^j=\mathrm{sig}_j\bar a_{c\iota}+\bar e_{c\iota}^j-g'_\iota\,\mathrm{Cl}(X^cs_j).
```

Redraw unless $`\sum_{i,\iota}|v(e_{i\iota}^j)|\le T_1`$ and $`\sum_{c,\iota}|v(\bar e_{c\iota}^j)|\le T_2`$ for all $j$ and all complex embeddings $v$ of $R$. Let $\varepsilon_t$ be the probability that one draw fails this test.

**Lemma (selector).** (a) For all keys, if $A_1$ and $A_2$ have disjoint names, at most $n$ in all, then a witness can be found in polynomial time.

(b) Let the keys be planted at $\beta$. For every witness, each $j$ and each pair $(w,\beta)$ in $A_1$ or $A_2$,

```math
\mathrm{sb}_j-\mathrm{sig}_j\,\mathrm{sa}=Ph_j\,[(w,\beta)\in A_1]+e_j\bmod Q,\qquad|e_j|_{\mathrm{op}}\le B_s=n_1\Delta T_1+(N/n_1)\Delta'T_2.
```

(c) Draw $\beta$ from any efficient distribution. A test that is given $\beta$ and the keys, but no secret or noise, tells planted keys from uniform ones with advantage at most $`e_S=m(\mathrm{Adv}_{1,n_2\ell,s}+\mathrm{Adv}_{1,n_1\ell',s})+\varepsilon_t`$. Here $`\mathrm{Adv}_{1,k,s}`$ is the Ring-LWE advantage with $k$ samples at width $s$, sampling error included, and is the largest over $m$ straight-line reductions that run the test once.

*Proof.* (a) Interpolate Bz, of degree below $n\le n_1n_2$. Write its coefficients, and then those of the components $`a'_c`$, in digits, and compute $\mathrm{sa}$ and $`\mathrm{sb}_j`$.

(b) The map Cl is $R''$-linear. It is the mean of the $n_1$ automorphisms $X\mapsto X^{1+2Nf/n_1}$, $`f<n_1`$, because these multiply $X^c$ by the powers of $X^{2Nc/n_1}$, which sum to zero unless $n_1\mid c$. Automorphisms permute the embeddings and $`|y|_{\mathrm{op}}=\max_v|v(y)|`$, so Cl does not increase this norm. For $`k,k'<n_1`$ we have $\mathrm{Cl}(X^{k-k'})=[k=k']$. Hence, with $`e'=\sum D_{i\iota}e_{i\iota}^j`$,

```math
\mathrm{Cl}(b'_j-s_ja')=Ph_j\,\mathrm{Bz}(\beta)+\mathrm{Cl}(e').
```

The test on $a'$ gives $`\mathrm{Cl}(s_ja')=\sum g'_\iota\bar D_{c\iota}\mathrm{Cl}(X^cs_j)`$. So $`\mathrm{sb}_j-\mathrm{sig}_j\,\mathrm{sa}=\mathrm{Cl}(b'_j-s_ja')+e''`$, with $`e''=\sum\bar D_{c\iota}\bar e_{c\iota}^j`$. By the first test, $\mathrm{Bz}(\beta)$ is 1 if $(w,\beta)$ lies in $A_1$, and 0 if it lies in $A_2$. At each embedding $`|v(D_{i\iota})|\le n_1\Delta`$ and $`|v(\bar D_{c\iota})|\le(N/n_1)\Delta'`$, which bounds $e_j=\mathrm{Cl}(e')+e''$ whichever digits the prover chose.

(c) Drop the redraw, at cost $\varepsilon_t$. Starting from uniform keys, plant the bodies $b^j$ for $j=1,\ldots,m$ in turn. The reduction takes the headers and $b^j$, less its message, from its challenge, and makes the earlier bodies with secrets of its own. Nothing else reads $s_j$, since the switch bodies are still uniform. Then plant the $\bar b^j$ in turn. Now the reduction holds every $s_j$, so it knows the messages, and nothing else reads $`\mathrm{sig}_j`$. ∎

## 2. The scheme

The public keys are $J$, the selector's keys, and these matrices modulo $Q$: a key $K_l$ and a column $\kappa_l$ for each level, a key $`K_{\mathrm{sig}}`$ for multiplying by the selector's bit, and a masking key $A_0$. All are uniform. They must be a trusted string, or come from an expander modeled as ideal, since whoever chose them could plant trapdoors. An identifier of the parameters and the network goes into every key and verification key.

We model the expander as a random function, with uniform values modulo $Q$ or $q_J$, that is separate from the hash of $\Pi$ and that no circuit computes. For an identifier fixed in advance, the reductions set the expander's values before the run, which adds no term, even against quantum queries. A choice among several identifiers multiplies the bounds by their number.

The column $\kappa_l$ is added whenever a path passes through level $l$. Paths may skip levels, and these marks will tell the sentinels which levels were visited. We write $\hat\kappa_l=\mathrm{round}(\kappa_l/P)$.

**The circuit $C_l$.** A witness for $\mathrm{st}$ holds two children $(\pi_c,E_c)$ for $c=1,2$, a split of $L$ into $A_1$ and $A_2$, a selector witness, a mask $\mathbf r$, and $E$. Write $`\mathrm{In}_c`$ for $E_c$ without its lanes and with its group rows divided by $C$, followed by $\pi_c$ with centered coefficients. The circuit checks that all values are in range, and that:

1. Both children pass every $`\mathrm{Loc}_k`$, and $F_c=\mathrm{An}(E_c)$, with $E_c=0$ for a leaf.
2. Each $A_c$ is contained in the child's list $L_c$. A leaf's item may take any name.
3. Sel holds on $A_1,A_2,\mathrm{sa},\mathrm{sb}$.
4. $F=\mathrm{An}(E)$, where

```math
\mathrm{Df}=\mathrm{Proj}\,\mathrm{rnd}\big(P(E_1-E_2)+K_l(\mathrm{In}_1-\mathrm{In}_2)\big),
```

```math
E=\mathrm{Proj}\,\mathrm{rnd}\big(PE_2+\kappa_l+K_l\mathrm{In}_2+\mathrm{sb}\cdot\mathrm{Un}\,\mathrm{Df}+K_{\mathrm{sig}}(\mathrm{dig}\,\mathrm{sa}\otimes\mathrm{Df})+A_0\mathbf r\big).
```

In words, $E$ is the digest that child 2 alone would give, plus the encrypted bit times the difference Df between the children, plus a mask. Every row of Df is rounded with the fine step $P$, and Un unpacks its lanes into rows. With several pieces, the circuit writes $`\mathrm{Df}=\sum_jh_j\mathrm{Df}_j\bmod Q`$, with coefficients of size at most $\beta_D$, a range wide enough for every Df. Then $`\mathrm{sb}\cdot\mathrm{Un}\,\mathrm{Df}`$ means $`\sum_j\mathrm{sb}_j\,\mathrm{Un}\,\mathrm{Df}_j`$, and $`K_{\mathrm{sig}}`$ has a block for each piece. The circuit holds $`\mathrm{vk}_0,\ldots,\mathrm{vk}_{l-1}`$, but no other level's $K_l$ or $\kappa_l$.

**Check** accepts an object if Parse and $V$ accept, $E$ is in range, and $F=\mathrm{An}(E)$.

**A move** is one proof of $C_l$, and anyone can make it. With two children it is a merge. With the same child twice, it can *cut* items from the list, *lift* the claim to a newer anchor, or just rerandomize. The maps above are defined on all inputs. So a move succeeds on any accepted children, provided that $`l_c<l\le D`$, Edge holds, $|L|\le n$, and $L$ has a split whose two sides share no name.

The next lemma says that under planted keys a true statement behaves like a link in our chain. We write $`K_{\mathrm{sig}}=A_s-\mathrm{sig}\,(\mathrm{Un}\otimes g)`$, block by block, where $g$ is the gadget that undoes dig. This only names $A_s$, which is uniform given all of the selector's secrets. The message LOAD is $`(-P\xi^\top,P\,\mathrm{enc})`$, with a further factor $C$ on the columns for group rows. The *norm test* on $\mathrm{gk}$ checks that the planted secrets and noises are short enough for the noise terms in the proof to total at most $B_x$ for a reader that loads, and at most a bound $B_K$ for a dual that passes its value up, on all values in range. We spell it out after the lemma.

**Lemma N (one move).** Let Sel be planted at $\beta$, let $`(w^*,\beta)\in L`$, and let the duals pass the norm test. Take any witness of $C_l$, and let $`c^*`$ be the side of its split that holds $`w^*`$.

- A dual $\psi$ with message 0 on $K_l$, $A_s$ and $A_0$ has $`|\varphi_\psi(E-E_{c^*}-\hat\kappa_l)|\le B_K`$.
- A reader $\xi$ with LOAD on $K_l$ and 0 on $\kappa_l$, $A_s$ and $A_0$ has $`|\xi^\top E-\mathrm{enc}\,\pi_{c^*}|_\infty\le B_x`$.

*Proof.* Apply the dual to the argument of rnd. Up to its noise on $A_s$, the two selector terms give

```math
\sum_j(\mathrm{sb}_j-\mathrm{sig}_j\,\mathrm{sa})\,\psi^\top\mathrm{Un}\,\mathrm{Df}_j=P\,[c^*=1]\,\psi^\top\mathrm{Un}\,\mathrm{Df}+\sum_je_j\,\psi^\top\mathrm{Un}\,\mathrm{Df}_j.
```

So, up to noise and rounding errors, the dual sees $`PE_{c^*}+\kappa_l+K_l\mathrm{In}_{c^*}`$. With message 0 the last term vanishes. With LOAD it cancels the first and leaves $`P\,\mathrm{enc}\,\pi_{c^*}`$. Now divide by $P$. Each noise term is a product of short secret vectors with values in range. We bound it by $`|\mathrm{Tr}(c\cdot y)|\le\Vert c\Vert_*|y|`$. Here $`\Vert c\Vert_*^2`$ is the largest, over the roots $\zeta'$ of $X^{\prime d'}+1$, of the mean of $|c(\zeta)|^2$ over the $N/d'$ roots $\zeta$ of $X^N+1$ with $\zeta^{N/d'}=\zeta'$. The bound is the Cauchy–Schwarz inequality, since $\mathrm{Tr}(c\cdot y)(\zeta')$ is the mean of $c(\zeta)\cdot y(\zeta)$ over those roots.

The noise $e$ on $A_s$ meets products of two values in range. Let $M_s$ bound $|e(\zeta)|$ at every root, and let $a=\mathrm{dig}\,\mathrm{sa}$ and $b$ be the vector of all pieces of Df. At $\zeta'$ the term is at most $M_s$ times the mean of $`|a(\zeta)|\,|b(\zeta)|`$. The mean squares of $a$ and of $b$ sum, over all $\zeta'$, to $d'|a|^2$ and $d'|b|^2$, and conjugate roots have equal values, so that of $a$ is at most $d'|a|^2/2$ at each $\zeta'$. Hence the term has norm at most $`\sqrt{d'/2}\,M_s|a|\,|b|`$. For a reader, each coefficient of the term is at most $`M_s|a|\,|b|`$. ∎

[A small program](../../code/recursion/capped-fixed-size-merging/move.py) runs such moves at degree 64. In [its trials](../../code/recursion/capped-fixed-size-merging/move.out) the reader decodes the payload of the child that holds the target, and the sentinel's phase is small on that child only.

**The norm test.** Put $V=\tau^2/2\pi$. Section 3 builds sentinels whose secrets and noises have deviation $\sigma_\omega$, and whose coefficients on the groups have deviation $\sigma_G$:

```math
\sigma_\omega=\frac{2s_0}{\sqrt{2\pi}}\,V\sqrt{d'N(2utD'+73u^2)},\qquad\sigma_G=V\sqrt{ud'D'}.
```

The test allows these a margin, or *spread*, $\mathrm{sp}$ and $`\mathrm{sp}_G`$. We count noise in units of $`\mathrm{un}=\mathrm{sp}\,\sigma_\omega N`$, and put $`\mathrm{un}_G=2t\,\mathrm{sp}_G\sigma_GN`$. For a sentinel in a world whose reader is for level $j$, the test has three parts.

- The secret has $`\Vert\cdot\Vert_*\le\mathrm{un}/\sqrt N`$. The noise on a block of $k$ columns has $`\Vert\cdot\Vert_*\le\mathrm{un}\sqrt{k/N}`$. The blocks are the header column of $K_j$, its $2t$ group columns, its $t$ payload columns, and the $n_r$ columns of $A_0$ together with the first planted column $\kappa_l$.
- The $2t$ coefficients on the groups have $`\Vert\cdot\Vert_*\le\mathrm{un}_G/\sqrt{2tN}`$.
- The noise on $A_s$ has $|e(\zeta)|\le M_s$ at every root.

Let $\beta_r$ bound the coefficients of the mask. Term by term, the proof of Lemma N then gives

```math
PB_K=\mathrm{un}\Big(\frac{5P}2+\frac q2+\frac{tq}C+\frac{tp}2+\beta_r\sqrt{n_r(n_r+1)}\Big)+\mathrm{un}_G\Big(C+\frac32\Big)P+mB_s\beta_D(\mathrm{un}+\mathrm{un}_G)+\sqrt{d'/2}\,M_s|a|\,|b|,
```

up to far smaller terms in $c_Q$ and in the coefficients on lanes. A sentinel with message 0 on $\kappa_l$ also has $`|\varphi_\omega(\hat\kappa_l)|\le B_\kappa`$, where $`B_\kappa=(\mathrm{un}+\mathrm{un}_G)/2`$ up to such terms. For a reader the test bounds the 1-norms of its secret and noises, and its noise on $A_s$ at every root, which gives $B_x$ in the same way.

**The noise budget.** The walk's noise bound $B$ must cover one move, the rounding of one more column $\kappa_l$, and the errors in reading fingerprints. Errors in reading are also multiplied by $\rho$, and by $\gamma_I$, the part of a multiplier on one window. The first stretches them by at most $`\Vert\rho\Vert=\max_a\sum_b|\rho_{ab}|_{\mathrm{op}}`$, and the second by at most $\Vert\gamma_I\Vert$, the sum of the operator norms of its components in $R'$. We require the following, and the norm test also checks the two conditions on multipliers:

```math
B_K+(2\nu_F+12)B_J+B_\kappa\le B,\qquad(2+\Vert\rho\Vert)B_J<B/5,\qquad(2+\Vert\gamma_I\Vert)B_J<B.
```

In the last, $B_J$ is the larger of its values for the lanes and for a window.

[A script](../../code/recursion/capped-fixed-size-merging) evaluates these terms and checks every condition on parameters. The table has [its values](../../code/recursion/capped-fixed-size-merging/params.out) for the parameters of Section 7, where $\mathrm{sp}=1.9$, $`\mathrm{sp}_G=1.63`$ and $\mathrm{un}=2^{40.4}$.

| Source of noise | Units |
|-|-|
| Rounding the headers of Df and $E$ | 2 |
| Rounding two columns $\kappa_l$ | 1 |
| Rounding the other rows | 13.05 |
| Noise on $K_l$, on $A_0$ and on $A_s$ | 4, 0.04 and 0.33 |
| Noise in the selector's bit, times Df | 0.17 |
| Reading fingerprints, $(2\nu_F+12)B_J$ | below 0.01 |
| The bound $B$ of Lemma W | 20.78 |

So $B=2^{44.8}$, which is the most that the condition $2R_2\alpha(\mu_3)\le q/4p$ allows, and the terms use all but 0.01 bit of it. Most of the budget goes to the coarse step, $C=2^{13}$, since each bit of $C$ shortens four of the five wide rows. The reader's noise is $B_x=2^{19.8}$, far below what decoding needs.

Let $e_N$ bound the probability that planted duals fail the norm test. The second appendix bounds it, and at these spreads $`e_N<2^{-147}`$. The spread $\mathrm{sp}$ is the least multiple of 0.05 that keeps the part for the secret and the header column below $2^{-149}$.

## 3. Following one item down to its leaf

The reduction may carry a property of claims down the path, such as "this anchor is on the real chain". Let Good be an efficient test such that $\mathrm{Good}(x')$ and $\mathrm{Edge}(x';x,\mathrm{adv})$ imply $\mathrm{Good}(x)$, except with the probability $e_C$ of finding a hash collision. Let $`n_\theta`$ be the number of rows of $J$ for a window. One round of planting and freeing costs at most

```math
e_h=12(u+t)\,e_K+(14un_\ell+2n_\theta)\,e_J+2e_N,
```

where $e_N$ is taken to cover the error of W4 as well. Fix the number of games per step, and the errors of the walk, by

```math
\nu=\nu_V+u(\nu_F+1)+1,\qquad\delta+3\varepsilon=\frac1{4D^2+8D},\qquad\delta_3=\frac1{8D(1+u\nu_F)},\qquad16D'^2(1+u\nu_F)\,\varepsilon\le1.
```

**Theorem 1 (a listed item has a leaf).** Assume LF, CL and the conditions on parameters in Sections 1 and 2 and the second appendix. Let an attacker, given uniform keys, output with probability $p_0$ an accepted object at a level $l\ge1$, whose claim is Good and lists an item $`w^*`$. Here $`w^*`$ is picked by any efficient rule that reads no secret of these keys. Then there is a way to plant the keys, with one reader, such that

```math
\frac{p_0}{M}\le e_S+2D(1+\delta)\,p_1+\Big(D'^2\nu+\frac{D'^3}{3}\Big)\mathrm{CS}+D'^2\big((\nu+1)e_h+e_C\big),
```

where $p_1$ is the probability that the reader decodes, from the attacker's digest, an accepted leaf for $`w^*`$ with a Good claim.

The reductions run the attacker once, without rewinding. So the argument covers quantum attackers if the assumptions hold against them.

*Proof sketch.* The argument takes the rest of this section.

### Worlds

Pick a uniform name $\beta$, and plant Sel at $\beta$ while $`K_{\mathrm{sig}}`$ is still uniform. Let $`A^*`$ be the event that the attacker succeeds and $`w^*`$ is named $\beta$. Its probability is $a_0\ge p_0/M-e_S$, the same in all worlds below up to $e_h$. Say that $`\mathrm{valid}_j(\pi)`$ holds if the payload $\pi$ is accepted by $V$ and Parse, has a level below $j$ and a Good claim, and lists $`(w^*,\beta)`$. A leaf must instead pass its own verifier, have $F=\mathrm{An}(0)$ and hold $`w^*`$.

*World* $(G;j,i)$, for a group $`G\in\{\mathrm A,\mathrm B\}`$ and $`1\le j<i\le D+1`$, has a reader $\xi$ for level $j$ with its pivots in $G$, and $u$ sentinels $\omega$. Fingerprint lanes $v$ for $\omega$ are in bank $i\bmod2$. The sentinels' secrets, noises and other coefficients are their own parts $y_a$ plus $i$ independent *increments*

```math
\sum_b\rho_b\,(\gamma_b^{\mathrm A}x^{\mathrm A}+\gamma_b^{\mathrm B}x^{\mathrm B}+x_b^z).
```

Here $\rho_b$ is column $b$ of that increment's $\rho$, and the $\gamma$ have coefficients from $`D_\tau`$. The *dummies* $x^{\mathrm A},x^{\mathrm B}$ are distributed like readers on the two groups, and $x_b^z$ is the own part of a helper on lane $b$. So an increment looks the same whether or not a real reader went into it.

All duals have message 0 on $A_s$ and $A_0$. The first two rows of the table give the other messages, and the rest are for the two steps below. A column $\kappa_l$ that is not listed follows $K_l$, and ph is a uniform message known to the reduction.

| Dual | $K_l$, $`l<j`$ | $K_j$ | $`j<l<i`$ | $K_i$ | $l>i$ | $\kappa_j$ | $\kappa_i$ | $`\kappa_{i+1}`$ |
|-|-|-|-|-|-|-|-|-|
| $\xi$ | free | LOAD | 0 | 0 | 0 | 0 | 0 | 0 |
| $\omega$ | free | 0 | free | 0 | 0 | free | free | 0 |
| Stay: $z$ | free | 0 | free | ph | 0 | free | free | ph |
| Stay: $\omega'$ | free | 0 | free | free | 0 | free | free | free |
| Exit: $\xi'$ | free | free | free | LOAD | 0 | free | 0 | 0 |
| Exit: $z$ | free | ph | free | 0 | 0 | free | free | ph |
| Exit: $\omega'$ | free | free | free | 0 | 0 | free | free | free |

Let $`\pi^*=\mathrm{Dec}(\xi^\top E)`$ be what the reader finds in the top digest, with level $`l^*`$ and fingerprint $`F^*`$. For $`\sigma\in\{0,1\}`$, define the sentinels' offset and the world's score:

```math
\mathrm{off}^\sigma=\varphi_\omega(E-\hat\kappa_j-\sigma\hat\kappa_i)-\mathrm{Ph}_vF^*,\qquad\Phi^\sigma=\mathbb{E}\big[A^*\cdot\mathrm{valid}_j(\pi^*)\cdot g_i(\mathrm{off}^\sigma)\big].
```

For an honest object, $\mathrm{off}^\sigma$ is small when the target's path has a node at level $j$, none strictly between $j$ and $i$, and $\sigma$ nodes at level $i$. Otherwise a stray $\kappa_l$ makes it uniform. Put $\Phi=\Phi^0+\Phi^1$, with $\Phi^1=0$ at $i=D+1$.

### Three inequalities

We push the score down from the top, one level at a time. Either the path skips level $i$ and the reader stays, or it has a node there and the reader for that level hands over to a lower one. Write $G'$ for the other group, and "game" for the attacker's success in one game of culpable soundness. Let $`a_{ij}=\Pr[A^*,\mathrm{valid}_i,l^*=j]`$ in world $(G';i,i+1)$, and let $`\Phi[l^*=j]`$ be the part of the score with that level.

- (Top) $`\Pr[A^*,l=j]\le\Phi^0(G;j,D+1)+\nu(\text{game}+e_h)+e_C`$.
- (Stay) $\Phi(G;j,i+1)\le\Phi^0(G;j,i)+2\delta a_0+j\cdot\text{game}+e_h$.
- (Exit) $`\Phi(G';i,i+1)[l^*=j]\le\Phi^1(G;j,i)+\big(2\delta+2(1+u\nu_F)\delta_3\big)a_{ij}+\nu(\text{game}+e_h)+e_C`$.

Chaining Stay and then applying the other two gives, up to errors,

```math
\Phi(G;j,j+1)\ge\sum_{i>j}\Phi^1(G;j,i)+\Phi^0(G;j,D+1)\ge\sum_{i>j}\Phi(G';i,i+1)[l^*=j]+\Pr[A^*,l=j].
```

Sum over $j\ge1$ and both groups. Every part with $`l^*\ge1`$ cancels, which leaves $`\sum_{G,i}\Phi(G;i,i+1)[l^*=0]\ge2a_0`$, up to errors.

The errors of the walk are proportional to $a_0$, so they need not be negligible. That is why a few sentinels are enough. Lemma W and the tail clause add at most $5\varepsilon$ to each $2\delta$, and $\varepsilon$ to each $\delta_3$. There are $D(D-1)$ uses of Stay, and $`\sum_ja_{ij}\le a_0`$ in each of at most $2D$ worlds. So the terms in $\delta$ total at most $2(\delta+3\varepsilon)(D^2+D)a_0=a_0(D+1)/(2D+4)$, and those in $\delta_3$ at most $a_0/2$. That leaves $a_0/(2D+4)$ for $4D(1+u\nu_F)\varepsilon a_0$, which the condition on $\varepsilon$ covers. The total is at most $a_0$.

Finally, in world $(G;i,i+1)$ the two offsets differ by $`\varphi_\omega(\hat\kappa_{i+1})`$, which is nearly uniform. The potential exceeds $\delta/2$ only at norm $R_1$ or less, and the proof of W4, with $R_1$ for $R_2$, shows that both offsets are that short with probability at most $(6R_1/q)^{d'}$. So $`\Phi[l^*=0]`$ is at most $1+\delta/2$ times the probability that the reader finds a valid leaf, up to that error. Planting one of the $2D$ worlds $(G;i,i+1)$ at random gives the theorem. Top is used $2D$ times, and Stay and Exit $D(D-1)$ times each, which gives the counts of CS, $e_h$ and $e_C$.

It remains to prove the three inequalities. They use five tests of guilt, Gu1 to Gu5. Each reads only a statement, $`w^*`$ and the secrets. Each also checks the statement's level, and that $\mathrm{gk}$ is planted as described and passes the norm test. Gu2 to Gu5 check that the statement lists $`(w^*,\beta)`$.

### Stay

Start in $(G;j,i)$. Plant helpers $z_b$, each with its pivot in helper lane $b$, coefficients $\gamma_b^{\mathrm A},\gamma_b^{\mathrm B}$ on the groups, and the dummies' multiples in its secret and noise. Plant fingerprint lanes $v^z$ for them. The score $\Phi^0$ reads none of this. Run the attacker, and only then draw $\rho$ and set $\omega'=\omega+\rho z$. Whatever the attacker did, the new offset is one step of the walk:

```math
\varphi_{\omega'}(E-\hat\kappa_j-\sigma\hat\kappa_{i+1})-(\mathrm{Ph}_v+\rho\,\mathrm{Ph}_{v^z})F^*=y^\sigma+\rho\eta^\sigma,
```

with $y^\sigma$ within $B$ of $\mathrm{off}^0$. By W4, at most one of $\eta^0,\eta^1$ is in Sm. So by W1 and W2, the two values of $\tilde g_i$ have means that sum to at most $g_i(\mathrm{off}^0)+2\delta$.

Next we *switch the fingerprint*. Plant lanes $v'$ for $\omega'$ in the spare bank, which nothing has read so far.

- (Gu1) On the statement's fingerprint, $`|\mathrm{Ph}_{v'}-\mathrm{Ph}_v-\rho\,\mathrm{Ph}_{v^z}|>B/5`$ in some lane.

By An1, An2 and linearity, no true statement is guilty of this. Applying it to $`F^*`$ costs one game for each level $`l^*<j`$, and none for a leaf. Then W0 passes from $\tilde g_i$ to $`g_{i+1}`$ read on $v'$, and we can free $v$ and $v^z$. Step H frees each $z_b$. The message ph survives only as $`\rho\,\mathrm{ph}`$, which is uniform, so $\omega'$ is free on $K_i$ and $`\kappa_{i+1}`$. This is world $(G;j,i+1)$.

### Exit

Start again in $(G;j,i)$. Plant a second reader $\xi'$ for level $i$ in $G'$, and helpers $z_b$ with coefficients and a dummy on $G'$ only. The real reader takes the place of the other dummy: put $x_b=\gamma_b\xi+z_b$, and plant lanes $v^x$ for these. After the run, draw $\rho$ and set $\omega'=\omega+\sum_b\rho_bx_b$. Let $\pi'$ be what $\xi'$ finds, with statement $\mathrm{st}'$, level $l'$ and fingerprint $F'$. The new offset is $y^\sigma+\rho\eta^\sigma$, where

```math
y^\sigma=\varphi_\omega(E-\hat\kappa_i-\sigma\hat\kappa_{i+1})-\mathrm{Ph}_vF',
```

and $\eta^\sigma$ is the same expression in the $x_b$ and $v^x$. Let $U^\sigma$ be the event $`[A^*,\mathrm{valid}_i(\pi'),l'=j,\eta^\sigma\in\mathrm{Sm}]`$. The handover *fails* if $U^\sigma$ holds and yet (a) $`\mathrm{valid}_j(\pi^*)`$ is false, or (b) $y^\sigma$ is not within $B$ of $\mathrm{off}^1$.

If it does not fail, we continue as in Stay, with $\Phi^1$. Switch the fingerprint, using Gu1 at level $j$ with $v^x$ for $v^z$. Free the $z_b$ by step H, which masks $K_j$ and $`\kappa_{i+1}`$. Then free $\xi$ by step H, with multipliers $\rho\gamma$, so that it becomes a dummy. This is world $(G';i,i+1)$, whatever $j$ was. We bound the failures before $\rho$ is drawn, with the same games for both values of $\sigma$.

**The window step.** We would like to blame a bad $`\pi^*`$ on the proof in $\pi'$. But $`\pi^*`$ was read from the top digest, so it is no evidence against $\mathrm{st}'$. Only $F'$ can be that. So for a window $I$, plant fingerprint rows $\theta$ for the units $I$ of $\xi^\top E$. In the spare bank, plant lanes $`v^-_b`$ for $x_b$ less its part $`\gamma_{b,I}\xi`$ on that window. From here on, Ph is applied to $F'$ unless shown.

- (Gu2) $`\mathrm{Ph}_\theta`$ is more than $B_x+B_J$ from a codeword, or $`|\mathrm{Ph}_{v^x}-\mathrm{Ph}_{v^-}-\mathrm{Tr}(\gamma_I\mathrm{Ph}_\theta)|>B`$.

By Lemma N and An1, a true statement is not guilty of this, and for it $`\mathrm{Dec}\,\mathrm{Ph}_\theta`$ is the window $I$ of $`\pi_{c^*}`$. Say that the window *differs* if Gu2 does not hold and $`\mathrm{Dec}\,\mathrm{Ph}_\theta`$ is not the window $I$ of $`\pi^*`$. For any event Ev that does not read $v^x$, $\gamma$ or the spare bank,

```math
\Pr[U^\sigma,\mathrm{Ev},\text{the window differs}]\le\delta_3\Pr[A^*,\mathrm{valid}_i,l'=j,\mathrm{Ev}]+e_h.
```

Indeed $`\Delta=\xi^\top(E-\hat\kappa_i-\sigma\hat\kappa_{i+1})|_I-\mathrm{Ph}_\theta`$ is then large. Yet $`\eta_b^-+\mathrm{Tr}(\gamma_{b,I}\Delta)`$ passes the test of W3 in every lane, where $\eta^-$ is the offset for $v^-$. This test does not read $v^x$, so we free those lanes. Now $\gamma_I$ occurs nowhere in the keys, and W3 applies.

**(a) The child is not valid.** By LF, and up to $e_C$, there are two cases. Some first check $`\mathrm{Loc}_k`$ fails on $\mathrm{st}'$ and $`\pi^*`$. Or all pass, and some window shows that $`(w^*,\beta)`$ is missing: it has neighbors in the list on both sides of that pair, or a leaf without $`w^*`$. These events are disjoint and read only $\xi$ and $\xi'$. For each, plant its window.

- (Gu3) $`\mathrm{Dec}\,\mathrm{Ph}_\theta`$ fails $`\mathrm{Loc}_k`$, or shows that $`(w^*,\beta)`$ is missing.

A true statement is not guilty of this, since $`\pi_{c^*}`$ passes the checks, is sorted and holds the pair. So in each event, Gu2 or Gu3 holds or the window differs. After freeing $\theta$ and $v^-$, the terms in $\delta_3$ add up to $`\delta_3a_{ij}`$.

**(b) The offset drifts.** Take a union bound over the $u$ lanes, and free the fingerprint lanes of the other sentinels. The drift in the chosen lane is

```math
y^\sigma-\mathrm{off}^1=\varphi_\omega(\hat\kappa_j)+\mathrm{Ph}_vF^*-\mathrm{Ph}_vF'-\sigma\varphi_\omega(\hat\kappa_{i+1}).
```

The difficulty is that $`F^*`$ spans $\nu_F$ windows, and $F'$ shows only one at a time. But by (Lay) its limbs are sums over those windows, so we can follow partial sums. Let $\Lambda_k^m$ be the part of $\Lambda^m$ on window $k$, and $`\Lambda^m_{>k}`$ the part on later windows. Let $`\mathrm{ze}_k`$ be $`n_\ell`$ fingerprint rows planted for $`\mathrm{Tr}(\Lambda^m_{>k}\xi^\top E)/q`$. These alternate between two of the freed lanes, which is why we need $u\ge3$.

- (Gu4) The values of $`\mathrm{ze}_0`$ are not $3b^+$-close to the limbs of anything, or $`|\mathrm{Ph}_{\mathrm{ze}_0}-\mathrm{Ph}_v+\varphi_\omega(\hat\kappa_j)|>B_K+4B_J`$.
- (Gu5) A row of $`\mathrm{ze}_{k-1}-\mathrm{ze}_k`$ is more than $2b^+$ from $`\mathrm{Tr}(\Lambda^m_k\,\mathrm{enc}\,\mathrm{Dec}\,\mathrm{Ph}_\theta)/q`$, or $k=\nu_F$ and a row of $`\mathrm{ze}_k`$ is more than $b^+$ from 0.

For a true statement, $`\mathrm{ze}_0`$ is within $b^+$ of $`\mathrm{Tr}(\Lambda\,\mathrm{enc}\,\pi_{c^*})/q`$ by Lemma N. That is within $b^+$ of the limbs read from $`F_{c^*}`$ by (Lay), and these are $b'$-close to the limbs of $`\varphi_\omega(E_{c^*})/q`$. Lemma N for $\omega$ then rules out Gu4. Lemma N and two uses of An1 rule out Gu5.

Say that step $k$ is *off* if a row of $`\mathrm{ze}_k`$ is more than $(2(\nu_F-k)+1)b^+$ from $`\mathrm{Tr}(\Lambda^m_{>k}\,\mathrm{enc}\,\pi^*)/q`$. If step 0 is not off and Gu4 does not hold, the limbs read from $`F^*`$ are within $(2\nu_F+2)b^+$ of $`\mathrm{ze}_0`$, and so $(2\nu_F+5)b^+$-close to the limbs of the same value. By An2 the drift is then at most $`B_K+(2\nu_F+12)B_J+B_\kappa\le B`$. If step 0 is off, there is a $k$ such that step $k-1$ is off, and step $k$ is not off or is the last. For that $k$, Gu2 or Gu5 holds or window $k$ differs.

### Top

Here $\pi'$ is the attacker's own object, and Check has tested $F'=\mathrm{An}(E)$ directly. So no window can differ, and W3 is not needed. Run (a) and (b) with $\mathrm{off}^0$, and finish with W0.

### The cost of changing keys

It remains to count $e_h$. Stay plants $u$ helpers and $`un_\ell`$ rows of $J$ under the single test $\Phi^0$. From then on the score is a sum of two tests, so each change counts twice: planting $v'$, freeing $v$ and $v^z$, and the tail clause of the second appendix. That makes $`(11u+2t)e_K+13un_\ell e_J`$. Exit also plants $\xi'$, at $te_K$, and Top plants one world. A game in Exit or Top changes only rows of $J$, at most $`4un_\ell+n_\theta`$ of them, and these count once, because $U^0$ and $U^1$ are disjoint by W4. The walk's errors multiply probabilities in the world at hand, and passing to $a_0$ or $`a_{ij}`$ frees and plants each dual and row once more. But these costs carry a factor of at most $1/6$, and the rest of $e_h$ covers them. A world whose duals fail the norm test is charged in full, at $2e_N$. ∎

## 4. Hiding, levels and clashes

**Theorem 2 (a move hides its inputs).** Assume WI and uniform keys. Let each move draw a fresh uniform mask $\mathbf r$, whose coefficients range over an interval of at most $\sqrt{Q/2}$ integers. Let it round $v$ to $`\lfloor[v+d]_Q/P\rfloor`$, with $d$ uniform in $[0,P)$, and likewise for the coarser step. Let $\mathbf r$ have $2\lambda$ more bits than $E$, counting $\log_2(Q/\text{step})$ bits for each coefficient that Proj keeps. Then the outputs of any two moves on accepted inputs, with the same claim $x$ and level $l$, can be told apart with advantage at most $2e_L+e_W$. Here $e_L=2^{-\lambda}$ on average over the keys, and $e_L=2^{k-\lambda}$ for all but a fraction $2^{-k}$ of them.

*Proof.* We follow Lemma Hide of [lattice digests inside a binary-field proof](lattice-digest-link.md). Since $Q\equiv5\pmod8$, a nonzero difference of two entries of masks is a unit, by Corollary 1.2 of [Lyubashevsky and Seiler](https://eprint.iacr.org/2017/523). Consider the map $(\mathbf r,d)\mapsto\mathrm{Proj}(A_0\mathbf r+d)$ modulo $Q$, with $d$ on the kept coefficients only. Two inputs with different masks collide with probability one over the size of the range, because $A_0(\mathbf r-\mathbf r')$ is uniform. Two with the same mask and different $d$ do not collide. The pairs $(\mathbf r,d)$ outnumber the range by a factor $2^{2\lambda}$, so by the leftover hash lemma the map's value is within $e_L$ of uniform. The inputs only shift this value, and $E$ is a function of the shifted value. So $E$ is within $e_L$ of one fixed distribution. Now fix the keys, $E$ and both witnesses as non-uniform advice. The two moves prove the same statement for the same circuit, and WI applies. ∎

The mask must be fresh, since a reused one cancels in the difference of two digests. The level is visible, so leaves and the outputs of levels 1 and 2 (see Ad2 in Section 6) can be recognized as such. For the proof system of Section 7, WI rests on Theorem Z and Corollary W of [the page on lattice digests](lattice-digest-link.md), carried over in Section 3 of [the local verifier](local-merge-verifier.md), for a prover with true randomness and for circuits that meet the conditions (Z), (Z′) and (C) of those results: the circuits do not read the zone that holds the base proof's masks, no constraint reads a mask except as described there, and honest provers compute as stated and satisfy the circuits.

At [the shapes of Section 7](../../code/recursion/local-merge-verifier/cost.out), Corollary W puts $e_W$ at about $2^{-117}$ for a merge and $2^{-116}$ for a leaf step, times the square root of the number of attempts, and $e_L$ is far smaller. The salts alone take 120 and 520 MB of true randomness. A prover that expands a seed for these, for $\mathbf r$ and for $d$ hides only computationally, as in Theorem S of the page on lattice digests.

### Choosing levels

Soundness needs only that levels rise strictly, so every cut, lift or rerandomization uses one up. Leaving $l$ to the prover has two drawbacks. The choice is visible, and a prover who picks $l=D$ makes an object that can never be merged. Here is a sketch of a rule that takes levels from the clock.

An object's level is the 10-second *tick* at which it is made, and Check refuses a tick ahead of the local clock. Tick $l$ uses key $l\bmod2T_0$, with $T_0=32$. The claim gains an *era* $\mathrm{ta}$, and Parse requires $`\mathrm{ta}\cdot T_0\le l<(\mathrm{ta}+2)T_0`$. Edge requires that a child's era is no earlier than its parent's, and Good that it is no earlier than the top object's. So the ticks under one object fall in a span of 64, and have distinct keys. Levels 1 and 2 have no era and lie below all ticks. Six levels for block provers lie above all ticks, keep one era among themselves, and take only ticks below $(\mathrm{ta}+2)T_0$. These eight levels have keys of their own, so $D=72$, the depth that Section 7 prices.

The reduction must guess the parity of the top era, which doubles $M$ in Theorem 1. If circuits hold verification keys, these now form a cycle. So their Merkle root becomes a field of the statement, which Edge keeps equal and which Check and Good compare with the true root, at the cost of another $e_C$. An object shows its tick and era. It lives for 5 to 11 minutes, counted from its oldest member, and then its items must enter again from their leaves.

### Clashing names

Short names keep the loss $M$ small, but they clash. At $M=2^{16}$, a merge of 512 items with 512 others meets four clashes on average, and at least one 98% of the time. If names were free, an attacker could cause a clash at no cost. So Check requires $\mathrm{nm}=\mathrm{hash}(w,\mathrm{ix})\bmod M$ for a small public counter $\mathrm{ix}$. Soundness does not use this test. A chosen clash then costs $2^{16}$ hashes and a fee.

The merger resolves a clash by dropping the larger item and taking its leaf again under $\mathrm{ix}+1$. That is sound, but it needs the leaf, so someone who holds only the two objects cannot merge them in full. With Ad2 it also takes three more proofs, which our prices do not count. It fails at the level cap, and if the counter is capped at $I$, an attacker can exhaust it with $I$ items ground at about $I\cdot2^{17}$ hashes.

A raised counter is visible, and marks the item that lost a clash: about 0.8% of a list of 1,024, or any item that an attacker pays to clash with. Theorem 2 does not hide this, since names are part of the claim.

## 5. Merging without names

A merge can be refused because of its names. [Merging without names](nameless-fixed-size-merging.md) removes them. There the reduction hides a coin toss in the keys of each level and follows the coins, and the loss $M$ gives way to the largest of the public weights that steer them. With fair coins that costs one bit per level, and with biased coins, dropping payments or merging overlapping lists uses levels up quickly.

## 6. Three optimizations

The prices use three changes to the scheme. We sketch how each alters the proof of Theorem 1.

**Ad1: lists as polynomials.** A list in the statement is also in the parent's payload, which makes the digest larger. So let the list travel beside the statement, with distinct names, and bind it only through the fingerprint, which now also reads two polynomials over $`\mathbb{F}_Q`$: $Z_L=\prod(Y-\mathrm{nm})$, and $f_L$, whose value at each name is that item, in two halves. Check parses the list and interpolates them. The circuit states, with degrees at most $n$, that

```math
Z=Z_1'Z_2',\qquad Z_c'\mid Z_c,\qquad f\equiv f_c\bmod Z_c',\qquad Z_2'\mid\mathrm{Bz},\qquad Z_1'\mid1-\mathrm{Bz}.
```

Leaves keep their items in the clear, and the circuit of Ad2 builds the first polynomials from them.

One more fingerprint lane, over the subring of degree 4, is planted in all worlds for $(Z_L,f_L)(\beta)/Q$, at a further $e_J$. Its top limb must separate multiples of $1/Q$ by more than $(2\nu_F+6)b^+$. "The list holds $`(w^*,\beta)`$" now means that this lane is $(2\nu_F+5)b^+$-close to the limbs of $`(0,w^*)/Q`$. For a true statement this fixes both values, and the identities at $\beta$ pass them to child $`c^*`$. Case (b) carries them to $`\pi^*`$, in two batches of limbs, with Gu4 asking whether $`\mathrm{ze}_0`$ is more than $3b^+$ from that target. So $u+2$ replaces $u$ in $\nu$, in $\delta_3$ and in the bound on $\varepsilon$ beside them. The two batches use the $`un_\ell`$ rows of the sentinels' bank, which this case does not read, so the lane may have up to $`un_\ell`$ limbs.

**Ad2: a leaf step.** Leaves enter at level 1 only, up to $k$ at once, and need no selector. The circuit $C_1$ has $k$ slots. It runs Loc on the filled ones, checks that each $(w,\mathrm{nm})$ of $L$ sits in the filled slot $\mathrm{nm}\bmod k$, and sets $`E=\mathrm{Proj}\,\mathrm{rnd}(\kappa_1+K_1(\pi_1,\ldots,\pi_k)+A_0\mathbf r)`$ and $F=\mathrm{An}(E)$. The reader loads slot $\beta\bmod k$, and we take $`\mathrm{Ph}_vF^*=0`$ at $j=1$. At higher levels, Loc and validity require $l_c\ge1$. The move at level 2, which verifies leaf steps, is the *adapter*. Since a leaf can now be found only at level 1, the factor $2D$ on $p_1$ becomes 2. Leaves in one step need distinct slots, and an attacker can aim at a slot with about $k$ hashes.

**Ad3: leaves in halves.** At the bottom of the path both readers are available, so a leaf can be twice as large as the payload. The reader in group $G$ loads half $G$. One more lane, of $d'\log_2p$ bits (528 bytes in Section 7), loads an interface that holds $`w^*`$, the claim, and a hash of any block that both halves need, which is copied into each. For this we extend LF: a leaf's checks each read the interface and units of one half only, and if all pass, the leaf is accepted unless the two copies collide under the hash. The interface counts as a window. Validity checks the interface and one half, and does not read $\mathrm{st}'$.

The new lane comes after the groups in the order of rows. A reader for level 1 gains one dual $\iota$, with coefficient 1 on that lane and the reader's messages, except that it loads the interface. Each increment gains a coefficient $\gamma_b^\iota\in R'$ on the lane and a dummy for $\iota$, whose place $\iota$ takes in Exit at $j=1$. The end of the second appendix checks step H for it.

Halve $\delta+3\varepsilon$, $\delta_3$ and the bound on $\varepsilon$. Then $\Phi(\mathrm A;1,2)+\Phi(\mathrm B;1,2)\ge3a_0/2$, up to errors. Drop the potentials, at a factor $1+\delta/2$, and plant both readers with one $\iota$. Both halves are then valid with probability at least $a_0(1-\delta)/(2+\delta)$, up to errors and one more $e_C$. So $p_0$ is at most $2M(1+3\delta)p_1$ plus $2M$ times the other terms. A slot can hold both proofs that [the one-proof ledger](../systems/one-proof-ledger.md) needs for a *group* of four actions, one for value and one for spend authority, and LOAD picks between them.

## 7. What it costs

We price the scheme with Ad1 to Ad3 and the levels of Section 4, so at $D=72$, with lists of up to $n=1{,}024$ items and $k=16$ slots. We fix $t=2$, $d'=64$, $u=3$, $\nu_V=300$ and $\nu_F=10$. The leaves take [259 and 142 kB](../../code/systems/one-proof-ledger/price.out), and we allow each 15% and 14 kB more for advice.

The ring degrees come from the 192-bit classical rows of Table 5.2 in the homomorphic encryption guidelines of [Bossuat et al.](https://eprint.iacr.org/2024/463), for Gaussian secrets. The least degree that admits our $Q$ is $N=16{,}384$, which allows up to 299 bits. For the fingerprint, $N_J=4{,}096$ allows $q_J=2^{75}$. The reduction loses at least 47 bits on Ring-LWE, so with the 128-bit rows that term would be the weakest in the bound. At width 8, the [core-SVP estimate](../../conventions.md#block-sizes) gives [block sizes](../../code/recursion/capped-fixed-size-merging/params.out) of 769 for the keys and 575 for the fingerprint, against 624 for ML-DSA-65. So the weaker instance costs $2^{168}$ classical or $2^{152}$ quantum operations, before the loss.

A payload must hold a child's proof, statement and advice, which takes a modulus $p$ of 66 bits. [The script](../../code/recursion/capped-fixed-size-merging) searches for the rest, and among the sets that meet all conditions takes the one with the least product of object size and key size. [It finds](../../code/recursion/capped-fixed-size-merging/params.out) $\tau=34$, $o=1$, and moduli $q$ and $Q$ of 120 and 237 bits. The selector has $m=3$, $n_1=n_2=32$, $\ell=\ell'=5$ and four digits of sa. The fingerprint has $`n_\ell=6`$ limbs with $\mathrm{wl}=15$. It takes 41 kB of a payload, but need not be sent, since Check recomputes it.

For $\Pi$ we take [our hash-based proof](self-verifying-proof-format.md), extended to [check lattice relations](lattice-digest-link.md). [The local verifier](local-merge-verifier.md) lays it out to meet LF and CL, with one circuit for all levels from 3 up, whose children are at level 2 or more, and for leaves that use the same hash-based proof. Theorem $`\mathrm{X}_Q`$ there shows it sound as an interactive oracle proof at these sizes, assuming that correct circuits of these sizes exist. The digest and keys below are counted by our script. The proof's size and the times are estimates from [that page's cost model](../../code/recursion/local-merge-verifier), which takes the script's counts of operations ([output](../../code/recursion/local-merge-verifier/cost.out)). The times are for one core with AVX-512 IFMA. They leave out the filling of the proof's table, and assume about 3 GB more for keys kept in transformed form.

| Quantity | Estimate |
|-|-|
| Object | 1.3 MB: a digest of 1.13 MB and a proof of 169 kB, with 33 kB more for the list |
| Keys | 5.2 GB |
| Move | 5.6 s at level 8, 6.5 s at level 72 |
| Check | 0.8 s at level 8, 1.4 s at level 72 |

A merger must also Check both inputs. Moves and Checks read the keys of all levels up to their own. Under the clock of Section 4 the ticks below an object can use any of their 64 keys, so the higher figures apply. A leaf step on 16 groups of four actions takes 12 s. Merging a full list in a balanced tree comes to 1.2 core-seconds per group, if every leaf step fills its 16 slots. Names fix the slots, so a given 1,024 groups need [78.5 leaf steps](../../code/recursion/capped-fixed-size-merging/params.out) on average in place of 64, and about 1.5 core-seconds per group, unless counters are raised to even the slots out.

The table below gives the losses in Theorem 1, in bits, with the factors of 2 for eras and for Ad3.

| Names $M$ | Loss on CS | On Ring-LWE | On $e_C$ | Bits left |
|-|-|-|-|-|
| $2^{16}$ | 39 | 47 | 30 | 108 |
| $2^{22}$ | 45 | 53 | 36 | 102 |

The last column lists $\log_2$ of the number of queries at which our bound for a classical attacker climbs to 1. For CS, the bound draws on the proof's round-by-round error. That step leans on the random-oracle heuristic for one level, as circuits at higher levels contain the verifier's hash. For a loss of $\ell$ bits on CS, the entry is, to within a bit, the lesser of two terms:

- $147-\ell$, since Theorem $`\mathrm{X}_Q`$ gives every round an error of at most $2^{-147}$, for true hints and with grinding counted;
- $(256-\ell)/2$, from collisions in the proof's own 256-bit hash, which fall under CS.

The error $e_N$ of the norm test picks up the same loss and a factor 2 on top, which explains why Section 2 keeps it below $2^{-147}$. Holding on to [profile P1](../../conventions.md#security-bounds), a round error of $2^{-128}$, once 39 bits are lost would call for 167-bit rounds and 296-bit hashes, something our proof system does not offer. For a quantum attacker we have an estimate, not a bound. Generic search, counted as in [the one-proof ledger](../systems/one-proof-ledger.md), turns the two terms into $(147-\ell)/2$ and $(256-\ell)/3$. That leaves 54 and 51 bits, where P1 aims at about 64.

The losses on $p_1$ and on $e_S$ are smaller: 18 bits at $M=2^{16}$ and 24 at $2^{22}$. The loss on $p_1$ falls on the soundness of the leaf's own proof, so leaves with the round error of P1 keep 110 and 104 bits, more than the last column. For $e_S$, the script takes $s=8$ and sets $T_1$ and $T_2$ so that $\varepsilon_t\le2^{-150}$.

A fixed size pays off only for deep merging. The simpler merging of [the one-proof ledger](../systems/one-proof-ledger.md), which also asks only that each merge proof is sound, lets its digest grow at each level. At depth 5 we estimate that [a variant of it](lattice-digest-link.md) holds 512 groups in 1.7 MB, merges in 4.3 s and checks in 0.17 s, on the guidelines' 128-bit parameters. It loses 11 bits where we lose 39, and it needs no names. So the scheme here improves on it only past depth 5.

## 8. Use in a ledger, barriers and related work

**Use in a ledger.** Theorem 1 finds the proof behind just one payment, but a ledger can be designed so that one is enough. In [the one-proof ledger](../systems/one-proof-ledger.md), each payment travels with its witness encrypted, under a key whose secret exists only inside the reduction. The reduction decrypts every witness, picks the first faulty payment, and needs only that payment's proof.

Theorem U there takes any merging scheme that can deliver this proof, which it calls a *carrier*. Let $p_0$ be the probability that an attacker, given uniform keys, outputs an accepted object that lists the chosen item. A carrier has a procedure, Plant, that plants its keys so that the reduction reads an accepted leaf for the item with a probability $p_1$, where $p_0\le\mathrm{ce}+Wp_1$. Theorem 1 has this shape, with Good carrying the ledger's condition on anchors. The loss and the error are

```math
W=2DM(1+\delta),\qquad\mathrm{ce}=M\Big(e_S+\big(D'^2\nu+D'^3/3\big)\mathrm{CS}+D'^2\big((\nu+1)e_h+e_C\big)\Big).
```

Plant draws the target name $\beta$ and plants one of the $2D$ worlds $(G;i,i+1)$ at random, using none of the ledger's secrets. With Ad2 and Ad3 it plants both readers for level 1 instead. The loss is then $W=2M(1+3\delta)$, and $2M$ replaces $M$ in ce. The event $`A^*`$ may read the ledger's decryption key and the log of queries to its random oracle, since neither is a secret of our keys.

**Barriers.** [Gentry and Wichs](https://eprint.iacr.org/2010/610) give a barrier to basing adaptively sound succinct arguments on falsifiable assumptions by black-box reductions. [Chen and Jin](https://eprint.iacr.org/2026/1144) give barriers for non-adaptive soundness with a short reference string, one of them for proofs that are updated step by step. These results need proofs that are shorter than the statement and witness (for updated proofs, those of a single step), and claims whose truth the reduction cannot decide. Theorem 1 lies outside their setting on both counts. The digest is large enough to hold a whole child or leaf, and the reduction can evaluate Good and the rule that picks $`w^*`$.

**Related work.** The closest construction is [merged sentinels](merged-sentinels.md). Besides the sentinels and the walk, we take four techniques from it: drawing $\rho$ after the attacker has run, treating a sentinel as a hint, counting errors in proportion to the attacker's success, and splitting a failure by its first fault. Our windows and helpers come from its Theorem 4, where the helpers are called refresh chains.

That theorem merges proofs without an oracle, for languages that a trapdoor decides. It assumes LWE, a batch argument, hashes and leveled homomorphic encryption. We assume Ring-LWE, collision resistance and the soundness of a succinct proof system $\Pi$. Asymptotically, that theorem does better with depth. If we read its cap on weight as $D$, its loss is linear in $D$ and it needs only about $\log_2D$ layers of keys. We have keys for all $D$ levels, and besides the factor $M$ we lose $D^2$ on Ring-LWE and up to $D^3$ on CS. The two starting points are related: Section 1.2 of [Nassar](https://eprint.iacr.org/2026/1785) describes the folklore construction of a batch argument from an adaptively sound succinct argument and a somewhere-extractable hash. Such hashes go back to [Hubáček and Wichs](https://eprint.iacr.org/2014/669), whose key encrypts a path and whose tree selects a child homomorphically at each node, as our selector does.

The multi-hop batch argument of [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) also extracts a single leaf, from LWE alone. The path to that leaf is fixed at setup, the verifier reads the tree of merges, and the proof grows by $\mathrm{poly}(\lambda)$ bits at each level. Our cuts have a counterpart in the mutable batch arguments of [Goyal](https://eprint.iacr.org/2024/737), which can delete instances from a proof. [Afshar, Cheng and Goyal](https://eprint.iacr.org/2024/931) build homomorphic signatures, from standard assumptions, that can be combined repeatedly and hide their inputs, at a size polynomial in the depth.

## First appendix. Module-LWE with Gaussian hints

Step H needs LWE samples to look uniform even to someone who sees *hints* $h_j=\gamma_jx+y_j$ about their secret and noise $x$. The multipliers $\gamma_j$ are known, and the $y_j$ are Gaussian, but need not be wide enough to hide $x$ statistically.

Take a single hint $h=x+y$, with $x$ and $y$ both of width $2s_0$. Given $h$, the secret $x$ is still Gaussian, with center $h/2$ and squared width $2s_0^2$. If $s_0$ is not too small, that is very nearly the sum of two independent Gaussians of width $s_0$, one centered at 0 and the other at $h/2$. So a reduction can make up the hint, sample the second part itself, and let an ordinary LWE challenge supply the first.

This is the method of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623). We prove it in the form that we need, in which the statistical error can be counted as a factor, and the samples can carry planted messages. Letters are local to this appendix, and only Corollary H4 uses anything from the rest of the page.

### Discrete Gaussians

For a positive definite $\Sigma$, put $`\rho_\Sigma(v)=\exp(-\pi v^\top\Sigma^{-1}v)`$. For a center $c\in\mathbb{R}^n$, let $`D_{\Sigma,c}`$ be the distribution on $\mathbb{Z}^n$ with mass proportional to $`\rho_\Sigma(v-c)`$. Width $s$ means $\Sigma=s^2I$ and $c=0$, and is written $D_s$.

A discrete Gaussian behaves like a continuous one when the following sum is small:

```math
\theta(\Sigma)=\sum_{k\in\mathbb{Z}^n\setminus0}\exp(-\pi k^\top\Sigma k).
```

It does not grow when $\Sigma$ grows in the positive semidefinite order. The *smoothing parameter* $`\eta=\eta_\varepsilon(\mathbb{Z}^n)`$ is the least $s$ with $\theta(s^2I)\le\varepsilon$. Put $\delta=\varepsilon^2/(2n)$. We use two facts throughout.

- (P) Poisson summation gives the total weight as $`\rho_\Sigma(\mathbb{Z}^n-c)=\sqrt{\det\Sigma}\;g_\Sigma(c)`$, with $`g_\Sigma(c)=\sum_k\exp(-\pi k^\top\Sigma k)\cos(2\pi k^\top c)`$. Hence $`1-\theta(\Sigma)\le g_\Sigma(c)\le g_\Sigma(0)=1+\theta(\Sigma)`$.
- (S) If $\Sigma\succeq2\eta^2I$, then $\theta(\Sigma)\le\delta$. Indeed the $2n$ vectors $\pm e_i$ give $`2n\,e^{-\pi\eta^2}\le\varepsilon`$, and $e^{-2\pi\eta^2|k|^2}\le e^{-\pi\eta^2}e^{-\pi\eta^2|k|^2}$ for $k\ne0$. For $\varepsilon\le1/4$, the first inequality also gives $2\eta^2\ge2\ln8/\pi>1$.

The first lemma says that a sum of two wide enough discrete Gaussians is nearly a discrete Gaussian, as in Theorem 3.1 of [Peikert](https://eprint.iacr.org/2010/088). Part (b) compares the two point by point, which is what lets us count the error as a factor.

**Lemma H1 (convolution).** Let $\Sigma_1,\Sigma_2$ be positive definite, with $\Sigma=\Sigma_1+\Sigma_2$ and $\Sigma_3^{-1}=\Sigma_1^{-1}+\Sigma_2^{-1}$, and let $c\in\mathbb{R}^n$. Let $P$ be the distribution of $x_1+x_2$ for independent $`x_1\gets D_{\Sigma_1,0}`$ and $`x_2\gets D_{\Sigma_2,c}`$, and let $`P'=D_{\Sigma,c}`$.

(a) If $\theta(\Sigma_3)\le\varepsilon\le1/2$, the statistical distance between $P$ and $P'$ is at most $\varepsilon$.

(b) If $\Sigma_1,\Sigma_2\succeq2\eta^2I$ and $\varepsilon\le1/4$, then (a) applies, and $P(v)\le(1+2\varepsilon)P'(v)$ and $P'(v)\le(1+2\varepsilon)P(v)$ for all $v\in\mathbb{Z}^n$.

*Proof.* We have $\Sigma_3=\Sigma_2\Sigma^{-1}\Sigma_1$, so $\det\Sigma_3=\det\Sigma_1\det\Sigma_2/\det\Sigma$ and $\Sigma_2^{-1}-\Sigma_2^{-1}\Sigma_3\Sigma_2^{-1}=\Sigma^{-1}$. Completing the square in $u$ gives

```math
\rho_{\Sigma_1}(u)\,\rho_{\Sigma_2}(v-u-c)=\rho_\Sigma(v-c)\,\rho_{\Sigma_3}(u-c_v),\qquad c_v=\Sigma_3\Sigma_2^{-1}(v-c).
```

Sum over $u\in\mathbb{Z}^n$, and apply (P) to this sum and to the three normalizers. The determinants cancel, which leaves

```math
P(v)=P'(v)f(v)/\mu,\qquad f(v)=g_{\Sigma_3}(c_v),\qquad\mu=g_{\Sigma_1}(0)\,g_{\Sigma_2}(c)/g_\Sigma(c).
```

Summing over $v$ shows that $\mu$ is the mean of $f$ under $P'$.

(a) The function $f$ lies in $[1-\varepsilon,1+\varepsilon]$, so its variance is at most $\varepsilon^2$ and $\mathbb{E}|f-\mu|\le\varepsilon$. The distance is $\mathbb{E}|f-\mu|/(2\mu)\le\varepsilon/(2(1-\varepsilon))\le\varepsilon$.

(b) Here $\Sigma_3^{-1}\preceq\eta^{-2}I$, so $\theta(\Sigma_3)\le\varepsilon$. By (S) and (P), both $\mu$ and $1/\mu$ are at most $(1+\delta)^2/(1-\delta)\le1+4\delta\le1+\varepsilon/2$. So $P/P'\le(1+\varepsilon)(1+\varepsilon/2)$ and $P'/P\le(1+\varepsilon/2)/(1-\varepsilon)$. For $\varepsilon\le1/4$, both are at most $1+2\varepsilon$. ∎

The reduction must also sample its part, whose shape depends on the multipliers. We sample one coordinate at a time, as [Gentry, Peikert and Vaikuntanathan](https://eprint.iacr.org/2007/432) do, and then remove the small bias with one rejection step.

**Lemma H2 (sampling).** Let $\varepsilon\le1/4$, and let $\Sigma\succeq2\eta^2I$ and $c$ have rational entries. For every $\kappa\ge1$, a distribution within $2^{-\kappa}$ of $`D_{\Sigma,c}`$ can be sampled in time polynomial in $\kappa$ and the bit length of $(\Sigma,c)$.

*Proof.* Write $`\Sigma=L\,\mathrm{diag}(s_1^2,\ldots,s_n^2)L^\top`$, where $L$ is lower triangular with unit diagonal. Let $r_i$ be row $i$ of $L^{-1}$. It has an entry 1, so $s_i^2=r_i^\top\Sigma r_i\ge2\eta^2>1$. Also $`r_i^\top(v-c)=v_i-c'_i`$, where $`c'_i`$ is a function of $`v_1,\ldots,v_{i-1}`$, and $`\rho_\Sigma(v-c)=\prod_i\rho_{s_i^2}(v_i-c'_i)`$.

Draw the integers $`v_i\gets D_{s_i^2,c'_i}`$ in turn. Accept with probability $`\prod_ig_{s_i^2}(c'_i)/g_{s_i^2}(0)`$, which is at most 1 by (P), and otherwise start again. We draw and accept $v$ with probability $`\rho_\Sigma(v-c)/\prod_i\rho_{s_i^2}(\mathbb{Z})`$, so the output has distribution $`D_{\Sigma,c}`$. Each one-dimensional $\theta(s_i^2)$ is at most a partial sum of $\theta(2\eta^2I)\le\delta$, so we accept with probability at least $(1-2\delta)^n\ge1-\varepsilon^2$.

It remains to sample in one dimension, at a width $s\ge1$. For some $t\ge1$, pick a uniform integer within $s\sqrt t$ of the center, and accept it with probability equal to its weight. The total weight is at least $s/2$ by (P), and the weight outside this range is at most $3se^{-\pi t}$. So we miss a share of at most $6e^{-\pi t}\le1/2$, and accept with probability at least $1/(12\sqrt t)$. Take $t$, the caps on repetitions and the bits of precision to be polynomial in $\kappa+\log n$ and the input length. Then the errors sum to at most $2^{-\kappa}$. ∎

### The reduction

Let $R=\mathbb{Z}[X]/(X^n+1)$, identified with $\mathbb{Z}^n$ by coefficients, and $R_Q=R/QR$. For $\gamma\in R$, let $\Gamma$ be the integer matrix of multiplication by $\gamma$, and $`|\gamma|_{\mathrm{op}}=\Vert\Gamma\Vert_2`$. How much the hints reveal depends on the *joint norm* of their multipliers, $\Vert\sum_j\Gamma_j^\top\Gamma_j\Vert_2$, which is at most $`\sum_j|\gamma_j|_{\mathrm{op}}^2`$.

The Module-LWE advantage $`\mathrm{Adv}_{d,m,s}(\mathcal B)`$ is the advantage of $\mathcal B$ in telling $(A,As'+e')$ from $(A,u)$, for uniform $A\in R_Q^{m\times d}$ and $u\in R_Q^m$, and $(s',e')\gets D_s^{d+m}$. Ring-LWE is the case $d=1$. Squares of widths are rational, and so is the bound $B$ below.

**Theorem H3 (hints).** Let $\varepsilon\le1/4$, $`s_0\ge\sqrt2\,\eta_\varepsilon(\mathbb{Z}^n)`$, $B\ge1$ and $\sigma_1^{-2}+B\sigma_2^{-2}\le1/(2s_0^2)$. For instance, take $\sigma_1=2s_0$ and $\sigma_2\ge2s_0\sqrt B$.

Draw a uniform $A$, and let an algorithm $\mathcal S(A)$ output multipliers $`\gamma_1,\ldots,\gamma_\ell`$ and a classical string aux. Then draw $`x=(s,e)\gets D_{\sigma_1}^{d+m}`$ and $`y_j\gets D_{\sigma_2}^{d+m}`$ independently, and put $h_j=\gamma_jx+y_j\in R^{d+m}$. Let $\mathcal T$ be a classical or quantum test on $(A,b,\gamma,h,\mathrm{aux})$, with output in $[0,1]$, that outputs 0 unless the joint norm of the $\gamma_j$ is at most $B$. Let $p_1$ be its mean output for $b=As+e$, and $p_0$ its mean output for a uniform, independent $b$.

For every $\kappa$ there is a straight-line reduction $\mathcal B$, which runs $\mathcal S$ and $\mathcal T$ once each with extra time polynomial in $\kappa$ and the input length, such that

```math
p_1\le K(p_0+a),\qquad p_0\le Kp_1+a,\qquad|p_1-p_0|\le a+(d+m)\varepsilon,
```

where $`a=\mathrm{Adv}_{d,m,s_0}(\mathcal B)+2^{1-\kappa}`$ and $K=(1+2\varepsilon)^{d+m}$.

*Proof.* Fix $(A,\gamma,\mathrm{aux})$ with joint norm at most $B$. Other values add 0 to every mean below.

*What the hints leave of $x$.* The $d+m$ ring entries $x_i$ are independent. The joint mass of $x_i=v$ and its hints $`h_{j,i}=w_j`$ is proportional to

```math
\exp\Big(-\pi\Big(|v|^2/\sigma_1^2+\sum_j|w_j-\Gamma_jv|^2/\sigma_2^2\Big)\Big).
```

This holds for every $v\in\mathbb{Z}^n$, since $w_j-\Gamma_jv$ is integral. Completing the square in $v$ shows that, given $h$, the $x_i$ are independent with distributions $`D_{\Sigma,c_i}`$, where

```math
\Sigma^{-1}=\sigma_1^{-2}I+\sigma_2^{-2}\sum_j\Gamma_j^\top\Gamma_j,\qquad c_i=\sigma_2^{-2}\,\Sigma\sum_j\Gamma_j^\top h_{j,i}.
```

The hypotheses give $\Sigma\succeq2s_0^2I$. So we can split it as $\Sigma_1=s_0^2I$ and $\Sigma_2=\Sigma-s_0^2I$, with $\Sigma_1,\Sigma_2\succeq2\eta^2I$.

*The reduction.* On a challenge $(A,b')$, run $\mathcal S(A)$, and output 0 if the joint norm exceeds $B$. (That is a test of whether a rational matrix is positive semidefinite.) Draw $`x^*`$ and the $`y_j^*`$ at widths $\sigma_1$ and $\sigma_2$, put $`h_j=\gamma_jx^*+y_j^*`$, and keep only these hints. Draw $`t_i\gets D_{\Sigma_2,c_i}`$, and split $t=(t_s,t_e)$. Run $\mathcal T$ on $b=b'+At_s+t_e$, and output 1 with probability equal to its output.

Call this $`\mathcal B^*`$ when the draws are exact. Since $\sigma_1^2\ge2s_0^2$ and $\sigma_2^2\ge2Bs_0^2\ge2s_0^2$, Lemma H2 covers all $(\ell+2)(d+m)$ draws. The reduction $\mathcal B$ makes them with total error $2^{-\kappa}$, so the advantage of $`\mathcal B^*`$ is at most $a$.

*The two cases.* If $b'$ is uniform, then $b$ is uniform and independent of the rest, and the mean output is $p_0$. If $b'=As'+e'$, then $b=A(s'+t_s)+(e'+t_e)$. Call the mean output in this case $`p^*`$, so that $`|p^*-p_0|\le a`$. The hints are distributed as in the game for $p_1$. Given $(A,\gamma,\mathrm{aux},h)$, the entries of $(s',e')+t$ are independent with the distribution $P$ of Lemma H1 at center $c_i$, while in that game the entries of $x$ have distribution $P'$.

Outputs are nonnegative, so multiplying Lemma H1(b) over the entries gives $`p_1\le Kp^*`$ and $`p^*\le Kp_1`$. Adding Lemma H1(a) over the entries gives $`|p_1-p^*|\le(d+m)\varepsilon`$. ∎

### Freeing a row of the keys

Recall from Section 1 that planting a dual $\xi$ means solving each column's entry in its pivot row, so that $\xi^\top\mathrm{col}$ is a chosen message plus noise. Up to known terms, that row is then a vector of LWE samples. The next result says that it looks uniform, provided that the dual's secret and noise appear elsewhere only through sums $\omega_j+\gamma_j\xi$ with wide enough duals $\omega_j$.

**Corollary H4 (freeing a pivot row).** Let $\varepsilon,s_0,B,a$ and $K$ be as in Theorem H3. Take $m$ key columns over $R_Q$. Column $k$ has $d$ uniform header entries $a_k$, an entry $`o_{0,k}`$ in the pivot row of a dual $\xi$, entries $`o_{j,k}`$ in the pivot rows of duals $`\omega_1,\ldots,\omega_\ell`$, and further entries.

Draw $`x\gets D_{2s_0}^{d+m}`$ and $`y_j\gets D_{\sigma_2}^{d+m}`$ independently, with $\sigma_2\ge2s_0\sqrt B$. Independently of these, let an algorithm draw *side data*. It starts with vectors $\lambda_k\in R_Q^d$, which are also independent of the header. Then it draws the $\gamma_j$, shifts $`w_0,\ldots,w_\ell\in R^{d+m}`$, all coefficients of the duals off the header, elements $f_k$, the entries of the rows solved before the pivot row of $\xi$, and any further data, such as the secrets and noises of other duals. Suppose that three conditions hold.

1. *The dual to free.* The secret and noise of $\xi$ are $(s^\xi,e^\xi)=x+w_0$. Its coefficients are $-s^\xi$ on the header, 1 on its pivot row, and 0 on all later rows. Each $`o_{0,k}`$ is solved from $`\xi^\top\mathrm{col}_k=f_k+\lambda_k^\top s^\xi+e_k^\xi`$.
2. *The hints.* The secret and noise of $\omega_j$ are $y_j+w_j$. Its coefficients are minus its secret on the header, 1 on its pivot row, which comes after that of $\xi$, and 0 on later rows. Put $`\omega'_j=\omega_j+\gamma_j\xi`$, with secrets, noises and messages added alike. Each $`o_{j,k}`$ is either uniform, or solved so that $`\omega_j^\top\mathrm{col}_k`$ is the message of $\omega_j$ plus its noise. In the second case, the message of $`\omega'_j`$ is computed from the side data and the secrets and noises of the $\omega'$.
3. *Everything else.* Every other entry is computed from earlier rows, the side data, the secrets and noises of the $\omega'$, and fresh randomness. After the last row, a test computes an output in $[0,1]$ from the same things. It outputs 0 unless the joint norm of the $\gamma_j$ is at most $B$.

Let $p_1$ be the test's mean output. Let $p_0$ be its mean output when the $`o_{0,k}`$ are uniform instead, the solved $`o_{j,k}`$ are solved from the equations of the $`\omega'_j`$, and the $`\omega'_j`$ keep their distribution. Then the three bounds of Theorem H3 hold.

*Proof.* Let $A$ have rows $A_k=a_k+\lambda_k$. It is uniform and independent of $\lambda$, so $\mathcal S(A)$ can draw $\lambda$, set $a_k=A_k-\lambda_k$, and draw the remaining side data. The equation of $\xi$ reads

```math
o_{0,k}=A_k^\top s^\xi+e_k^\xi+f_k-(\text{terms in earlier rows})=b_k+\beta_k,
```

where $b=As+e$ for $x=(s,e)$, and $\beta$ is computed from $A$ and the side data. The secret and noise of $`\omega'_j`$ are $h_j+\gamma_jw_0+w_j$, with $h_j=\gamma_jx+y_j$.

While the equation of $\xi$ holds on column $k$, adding $\gamma_j$ times it turns the equation of $\omega_j$ into that of $`\omega'_j`$, which still has coefficient 1 at $`o_{j,k}`$ and 0 on later rows. So both equations give the same $`o_{j,k}`$. Thus everything that the test sees is the same function of $(A,b,\gamma,h,\mathrm{aux})$ and fresh randomness in both games. In the first $b=As+e$, and in the second the $`b_k=o_{0,k}-\beta_k`$ are uniform. Apply Theorem H3 with $\sigma_1=2s_0$. ∎

The same proof allows $x$ any width of at least $2s_0$, since the hypothesis of Theorem H3 still holds. If several duals are mixed into the same $`\omega'_j`$, we free them one at a time, and put the contributions of the others in the shifts $w_j$. Columns on which $\xi$ and the $\omega_j$ are all free count among the other entries.

## Second appendix. W4, the fingerprint, step H and the norm test

This appendix proves four things that Sections 2 and 3 rely on: clause W4 of Lemma W, the facts An1 and An2 about the fingerprint, that each use of step H meets the conditions of Corollary H4, and a bound on the failure of the norm test. Letters defined here are local, and the others are those of Sections 1 to 3.

We assume $d'\ge2$, $B\ge1$, $0\le5c_Q\le P$ and $\delta\le1$. Then $R_2\ge1$. Also $\tau\ge1$, because the $2ud'$ vectors $\pm e_i$ give $`2ud'\exp(-\pi\eta_{\mathrm{sm}}^2)\le\varepsilon\le1/16`$. Norms are taken on coefficients, and on centered residues when we work modulo $q$ or 1. A product of ring elements, or an inner product of vectors of them, satisfies $`|c\cdot y|_\infty\le|c|_1|y|_\infty`$.

### Clause W4

In Stay and Exit, the step of the walk comes in two versions, $\eta^0$ and $\eta^1$, according to whether the path visits level $i+1$. If both were small, the score could count one run twice. But they differ by a nearly uniform value, which the keys fix before the attacker runs, and small steps are so few that almost certainly no two of them differ by that value.

**Lemma (two small phases; W4).** Let $`\mathrm{ph}\in(R'_q)^u`$ have a lane $b$ that takes each value with probability at most $(6/(5q))^{d'}$. Except with probability $(6R_2/q)^{d'}$ over ph, there are no $\eta$ and $\chi$ with $|\chi_b|\le B$ such that $\eta$ and $\eta-\mathrm{ph}+\chi$ both lie in Sm. At $d'=64$, this probability is below $2^{-346}$.

The hypothesis holds if $`\mathrm{ph}_b`$ is uniform. It also holds if $`\mathrm{ph}_b=\mathrm{Tr}\,\mathrm{round}(k/P)+c`$, where $k$ is uniform in $R_Q$ and $c$ is independent of $k$.

*Proof.* If both lie in Sm, then

```math
2^o\mathrm{ph}_b=2^o\eta_b-2^o(\eta_b-\mathrm{ph}_b+\chi_b)+2^o\chi_b
```

is congruent modulo $q$ to an element of $R'$ of norm at most $2R_r+2^oB\le2R_2$. At most $(4R_2+1)^{d'}\le(5R_2)^{d'}$ elements are that short, and $2^o$ is a unit modulo $q$. So $`\mathrm{ph}_b`$ lies in a fixed set of that size. Lemma W's conditions on the moduli give $6R_2/q\le3/(8u\tau\sqrt{d'})$, which is at most $3/128$ at $d'=64$.

The map $x\mapsto\mathrm{round}(x/P)\bmod q$ on $\mathbb{Z}$ has period $Pq$, and takes each value $P$ times in a period. So on $Q=Pq+c_Q$ consecutive integers it takes each value at most $P+c_Q$ times, a share of at most $(1+c_Q/P)/q\le6/(5q)$. Finally, Tr keeps $d'$ independent coefficients. ∎

In Stay, lane $b$ of $\eta^0-\eta^1$ is $`\varphi_{z_b}(\hat\kappa_{i+1})`$, and in Exit it is the same with $x_b$ for $z_b$. This is $`\mathrm{Tr}\,\mathrm{round}(k/P)`$, for the entry $k$ of $`\kappa_{i+1}`$ in the pivot row of $z_b$, plus terms in the header and group rows. The message of $z_b$ on that column is uniform, so $k$ is uniform and independent of those terms. The lemma therefore applies, with $\chi=0$, to all of the attacker's possible outputs at once. At $d'=64$ its error is far below the last term of $e_h$, which absorbs it. At $i=D$ there is no $`\kappa_{i+1}`$, so only $\sigma=0$ occurs and W4 is not needed.

### Reading the fingerprint

A planted row of $J$, together with the header row, is a Ring-LWE encryption of the coefficients of a linear function. Multiplying by the digits of $E$ evaluates that function under encryption, and the row's secret decrypts the result from $F$, up to a small error. We need this for whichever digits and rounding errors a malicious prover picks.

**Digits.** The ring $R_J$ is generated by $X_J=X^{N/N_J}$. Let $`\mathrm{Tr}_J`$ take component 0 of $R$ over $R_J$. It is $R_J$-linear, and $`\mathrm{Tr}=\mathrm{Tr}\circ\mathrm{Tr}_J`$. A *digit vector* of $E$ is an $a\in R_J^{n_a}$ from which $E$ is recovered as follows, with public integers $g_k$ and $c_k$. A header or group row is $\sum_kg_kX^{c_k}a_k\bmod q$, summed over its own digits. Lanes are packed, at most $N_J/d'$ to an element, as $`\sum_cX_J^c\,\mathrm{lane}_c=\sum_kg_ka_k\bmod q`$.

**The relation.** Let $J_0$ be the header row of $J$, and $J_1$ any other row. For public steps $P_0$ and $P_1$, the relation $F=\mathrm{An}(E)$ says that some digit vector $a$ of $E$ satisfies

```math
J_0\cdot a=P_0F_0+\ell_0\ \text{ in }R_J,\qquad\mathrm{Tr}(J_1\cdot a)=P_1F_1+\ell_1\ \text{ in }R',
```

both modulo $q_J$. The digits and the rounding errors $\ell_i$ must be *in range*, which means $`|a-\bar a|_\infty\le\beta_a`$ and $`|\ell_i-\bar\ell_i|_\infty\le\beta_i`$ for public centers $\bar a$ and $\bar\ell_i$.

**Planting.** The row $J_1$ is *planted for* $\mu\in(R_J\otimes\mathbb{Q})^{n_a}$ if $J_1=sJ_0+e+\mathrm{round}(q_J\mu)\bmod q_J$, with a secret $s$ and a noise $e$. Write $\mathrm{round}(q_J\mu)=q_J\mu+r$. The row's *phase* is defined for every $F$, and subtracts the known contribution of the centers:

```math
\mathrm{ph}(F)=\frac{P_1F_1-\mathrm{Tr}(sP_0F_0)-\mathrm{cen}}{q_J}\bmod1,\qquad\mathrm{cen}=\mathrm{Tr}\big((e+r)\cdot\bar a+s\bar\ell_0\big)-\bar\ell_1.
```

The error $b'$ of Section 1 is the bound in the norm test, which asks of each planted row that

```math
|e+r|_1\beta_a+|s|_1\beta_0+\beta_1\le q_Jb'.
```

We also take $b'$ to be at least the error in (Lay), with the constant $\mathrm{cen}/q_J$ included.

**Lemma (fingerprint rows; An1).** (a) Let $\psi$ have lane coefficients in $R'$. It need not be short. From $\psi$ we can compute a $`\mu_\psi`$ such that $`\mathrm{Tr}(\mu_\psi\cdot a)=\varphi_\psi(E)/q\bmod1`$ for every $E$ and every digit vector $a$ of $E$.

(b) Let $F=\mathrm{An}(E)$, with any digits and rounding errors in range. A row that is planted for $\mu$ and passes the norm test has $`|\mathrm{ph}(F)-\mathrm{Tr}(\mu\cdot a)|_\infty\le b'`$. So a fingerprint lane of such rows, with row $m$ planted for $`2^{\mathrm{wl}\cdot m}\mu_\psi`$, is $b'$-close to the limbs of $`\varphi_\psi(E)/q`$.

(c) Let $s$ and $e$ have width $s_J$, and let $q_Jb'\ge n_aN_J(s_J/\sqrt\pi+1/2)\beta_a+N_Js_J\beta_0/\sqrt\pi+\beta_1$. Then a row fails the norm test with probability at most $2e^{-0.15N_J}$.

*Proof.* (a) Take a header or group row on which $\psi$ has coefficient $`\psi_*`$. On its digit $k$, let $`\mu_\psi`$ be $`g_k\mathrm{Tr}_J(\psi_*X^{c_k})/q`$. This works because $`\mathrm{Tr}(\psi_*X^{c_k}a_k)=\mathrm{Tr}(\mathrm{Tr}_J(\psi_*X^{c_k})a_k)`$. On a digit of packed lanes, let $`\mu_\psi`$ be $g_k\sum_c\psi_cX_J^{-c}/q$. This works because Tr is $R'$-linear, and $`\mathrm{Tr}\,X_J^{c'-c}=[c=c']`$ for $`0\le c,c'<N_J/d'`$.

(b) Modulo $q_J$, we have $P_1F_1-\mathrm{Tr}(sP_0F_0)=\mathrm{Tr}((J_1-sJ_0)\cdot a)+\mathrm{Tr}(s\ell_0)-\ell_1$. Subtract cen and divide by $q_J$:

```math
\mathrm{ph}(F)=\mathrm{Tr}(\mu\cdot a)+\frac{\mathrm{Tr}\big((e+r)\cdot(a-\bar a)+s(\ell_0-\bar\ell_0)\big)-(\ell_1-\bar\ell_1)}{q_J}.
```

The norm test bounds the last term by $b'$.

(c) By Lemma 4 of [merged sentinels](merged-sentinels.md), $n'$ coefficients of width $s_J$ have Euclidean norm at most $s_J\sqrt{n'/\pi}$, and so $`|\cdot|_1\le s_Jn'/\sqrt\pi`$, except with probability $e^{-0.15n'}$. Apply this to $s$ and to $e$, and use $`|r|_\infty\le1/2`$. ∎

**From limbs to a value.** Each limb is imprecise, but each corrects the one below it. In base 10, the limbs of $f=0.3719$ are $0.3719$, $0.719$ and $0.19$. Suppose that we read them as $0.36$, $0.73$ and $0.20$. Of the ten solutions of $10t=0.20$ modulo 1, the nearest to $0.73$ is $0.72$. Of the solutions of $10t=0.72$, the nearest to $0.36$ is $0.372$. The top limb's error of $0.01$ has become $0.0001$.

In general, put $`t_{n_\ell-1}=\mathrm{ph}_{n_\ell-1}`$. Going down, and for each coefficient separately, let $t_m$ be the solution of $`2^{\mathrm{wl}}t_m=t_{m+1}\bmod1`$ that is nearest to $`\mathrm{ph}_m`$. Then $\mathrm{Ph}=\mathrm{round}(qt_0)\bmod q$.

**Lemma (limb decoding; An2).** Let $1\le k\le\min(2\nu_F+6,2^{\mathrm{wl}})$ and $`(2\nu_F+7)b^+<2^{-(\mathrm{wl}+1)}`$. Let a tuple be $b$-close to the limbs of $f$, for some $b\le kb^+$.

(a) Then $`|t_0-f|_\infty\le b\,2^{-\mathrm{wl}(n_\ell-1)}`$ and $|\mathrm{Ph}-qf|\le kB_J$. In particular, since $b'\le b^+$, a lane $v$ as in An1(b) has $`|\mathrm{Ph}_vF-\varphi_\psi(E)|\le B_J`$.

(b) If the tuple is also $\tilde b$-close to the limbs of $\tilde f$, with $\tilde b\le kb^+$, then $`|f-\tilde f|_\infty\le(b+\tilde b)\,2^{-\mathrm{wl}(n_\ell-1)}`$.

(c) For such a $b$, we can decide in polynomial time whether a given tuple is $b$-close to the limbs of anything.

*Proof.* (a) Fix a coefficient. We show by descending induction that $t_m=2^{\mathrm{wl}\cdot m}f+\Delta_m\bmod1$, with $`|\Delta_m|\le b\,2^{-\mathrm{wl}(n_\ell-1-m)}`$. At the top this is the hypothesis. Given it at $m+1$, the number $`2^{\mathrm{wl}\cdot m}f+2^{-\mathrm{wl}}\Delta_{m+1}`$ is one of the solutions, and its distance from $`\mathrm{ph}_m`$ is at most $b+2^{-\mathrm{wl}}b\le(k+1)b^+$. That is less than half of the spacing $2^{-\mathrm{wl}}$ of the solutions, so it is the nearest. Each of the $d'$ coefficients of $\mathrm{Ph}-qf$ then has size at most $`kqb^+2^{-\mathrm{wl}(n_\ell-1)}+1/2`$.

(b) Apply (a) twice, since $t_0$ depends only on the tuple.

(c) By (a), the only candidates are $f=t_0-\Delta$ with $`|\Delta|\le b\,2^{-\mathrm{wl}(n_\ell-1)}`$ in each coefficient. Then $2^{\mathrm{wl}\cdot m}f=t_m-2^{\mathrm{wl}\cdot m}\Delta$, where $|2^{\mathrm{wl}\cdot m}\Delta|\le b\le1/4$ and $t_m$ is within $1/4$ of $`\mathrm{ph}_m`$. So nothing wraps, and each limb confines $\Delta$ to one interval. Intersect these. ∎

Part (c) is what makes the test Gu4 efficient. Section 3 and Ad1 use the lemma at $k=2\nu_F+5$, so we require $2\nu_F+5\le2^{\mathrm{wl}}$, along with the bound on $b^+$.

**Windows and partial sums.** For row $\xi_r$ of a reader, component $c$ of $\xi_r^\top E$ over $R'$ is $\mathrm{Tr}(X^{-c}\xi_r^\top E)$. So a window is the case $\psi=X^{-c}\xi_r$. A row of $J$ that is sent in several components is read with $`\mathrm{Tr}(X_J^{-c}\,\cdot)`$ in place of Tr, with the same bound. For the rows of $`\mathrm{ze}_k`$, we apply An1(b) to one row at a time.

**The lane of Ad1.** This lane evaluates the list's polynomials at the target name $\beta$. There are three of them: $Z_L$ and the two halves of $f_L$. Take their coefficients in blocks of $N_J/4$, and let $i_0$ be the first index of a block. Replace $R'$ by the subring of degree 4. One element $\zeta_i$ of it holds the digit of weight $g$ of coefficient $i_0+i$ from each polynomial, and its fourth coefficient is 0. An entry of the digit vector packs these as $\sum_iX_J^i\zeta_i$, for $`0\le i<N_J/4`$. On that entry let $\mu$ be $g\sum_i\beta^{i_0+i}X_J^{-i}/Q$, and on the digits of $E$ let it be 0. All other planted rows have $\mu=0$ on these entries.

By An1(b), the lane is $b'$-close to the limbs of $(Z_L,f_L)(\beta)/Q$. Suppose that it is also $(2\nu_F+5)b^+$-close to the limbs of a second multiple of $1/Q$. By An2(b) the two are equal, provided that the top limb's step $`2^{\mathrm{wl}(n_\ell-1)}/Q`$ exceeds $(2\nu_F+6)b^+$.

### The uses of step H

Stay and Exit end by freeing duals that have been mixed into the sentinels. For that, the sentinels' own parts $y_a$ must be wide enough to blur the hints. A helper is multiplied by a column of $\rho$, which is always short enough. But in Exit the reader is multiplied by a product $\rho\gamma$, which can be too long.

At the parameters of Section 7, our bound on the probability of that is $2^{-31}$. This is too much to add as an error, given the reduction's loss, and conditioning it away would spoil the independence that W3 needs. But under Ring-LWE the keys hide $\rho$ and $\gamma$, so the attacker cannot concentrate its successes on these cases. The tail clause turns this into an error proportional to its probability of success.

**Keys and duals.** The digest keys are $m$ columns over $R_Q$: those of $K_l$ and $\kappa_l$ for $l\le D$, of $A_s$, and of $A_0$. The key $`K_{\mathrm{sig}}`$ is computed from $A_s$ and sig. The header is one row, so a dual's secret and noise lie in $R^{1+m}$. The noise on free columns is unused.

- Row $\xi_r$ of a reader, for $r\le t$, has coefficient 1 on row $r$ of its group, and 0 on the other rows off the header. Its secret and noise have width $2s_0$, as do those of each of the $t$ rows of a dummy.
- The helper $z_b$ has coefficient 1 on helper lane $b$, and 0 on the other lanes. The own part $x_b^z$ of its secret and noise has width $2s_0$.
- The sentinel $\omega_a$ has coefficient 1 on sentinel lane $a$, and 0 on the other sentinel lanes. Its own part $y_a$ has width $\sigma_y\ge2s_0\sqrt{B_H}$.

Here $B_H\ge1$ is our bound on the joint norm of the multipliers:

```math
B_H=\vartheta^2u^2d'NV^2,\qquad V=\tau^2/2\pi,\qquad\vartheta\ge1,\qquad\vartheta^2u\ge40.
```

We take $B_H$ and the squares of widths to be rational. Up to this rounding, the deviation $`\sigma_\omega`$ of Section 2 has $\vartheta^2=73$.

Each $\gamma_b\in R^t$ has independent coefficients from $`D_\tau`$. As in Lemma W, each $\rho$ is conditioned on having entries of norm at most $\tau\sqrt{d'}$ and on being invertible modulo $Q$. That lemma charges $\varepsilon$ for the conditioning, and in this subsection we assume only that the event has probability at least $1/2$.

**Costs and tests.** Put $K=(1+2\varepsilon')^{1+m}$. Let $e_K$ bound the $a$ of Theorem H3, and the advantage $`\mathrm{Adv}_{1,m,s}`$ at $s=2s_0$ and at $s=\sigma_y$, each with the error of sampling the side data. A *test* gets all the keys, builds the circuits, runs the attacker, and outputs a value in $[0,1]$. It reads only the secrets that we name, and whatever Good and the rule that picks $`w^*`$ read.

Step P is Corollary H4 with no hint, $\gamma_j=0$. It plants or frees a row whose $x$ is read neither by the test nor by the other entries, and it has no condition on norms. The proof then reduces directly to Ring-LWE at the width of $x$, so the step costs $e_K$.

**Lemma (norm tail).** The joint norm of $`(\gamma_a)_a`$ is the largest $\sum_a|\gamma_a(\zeta)|^2$ over the roots $\zeta$ of $X^N+1$.

(a) For each $b$, the joint norm of $`(\rho_{ab})_{a\le u}`$ is at most $B_H$.

(b) Let Bad be the event that, for some $r\le t$, the joint norm of $`(\sum_b\rho_{ab}\gamma_{b,r})_{a\le u}`$ exceeds $B_H$. Then $\Pr[\mathrm{Bad}]\le\varepsilon_T=tN(\vartheta e^{1-\vartheta})^{2u}$. At $\vartheta^2=73$, $t=2$ and $N=2^{14}$, this is below $2^{-31}$, $2^{-47}$ and $2^{-62}$ for $u=3$, 4 and 5.

*Proof.* The vectors $`(\zeta^k)_k/\sqrt N`$ are orthonormal and diagonalize all the matrices of multiplication, which gives the first claim. An element of $R'$ is evaluated at $\zeta'=\zeta^{N/d'}$, a root of $X^{\prime d'}+1$.

(a) We have $`|\rho_{ab}(\zeta')|\le|\rho_{ab}|_1\le\tau d'`$. And $u\tau^2d^{\prime2}\le B_H$, since $d'\le N$, $\tau\ge1$ and $\vartheta^2u\ge4\pi^2$.

(b) At one root, the sum of squares is a product of two factors, and we show that each has tails like a sum of $u$ exponential variables. Take $\rho$ unconditioned at first.

Call a complex variable $Z$ *$`v`$-subgaussian* if $`\mathbb{E}\,e^{\mathrm{Re}(hZ)}\le e^{v|h|^2/4}`$ for all $h\in\mathbb{C}$. Then $`\mathbb{E}\,e^{\theta|Z|^2/v}\le1/(1-\theta)`$ for $\theta\in[0,1)$. To see this, take $`h=\sqrt{2\theta/v}\,(n_1+in_2)`$ with independent standard normal $n_1,n_2$, and average both sides over $h$. A coefficient $`g\gets D_\tau`$ has $`\mathbb{E}\,e^{cg}\le e^{c^2V/2}`$, by the proof of Lemma 4 of [merged sentinels](merged-sentinels.md). And a root $\zeta$ of $X^n+1$, with $n\ge2$, has $`\sum_{k<n}\mathrm{Re}(h\zeta^k)^2=n|h|^2/2`$, because $`\sum_{k<n}\zeta^{2k}=0`$. So a polynomial with $n$ independent such coefficients is $nV$-subgaussian at $\zeta$.

Fix $r$ and $\zeta$. The entries of $`\alpha=(\gamma_{b,r}(\zeta))_b`$ are independent and $NV$-subgaussian. Given $\alpha\ne0$, those of $\rho(\zeta')\alpha$ are independent and $d'V|\alpha|^2$-subgaussian. The two factors are

```math
S'=\frac{|\alpha|^2}{NV},\qquad S=\frac{|\rho(\zeta')\alpha|^2}{d'V|\alpha|^2},
```

with $S=0$ if $\alpha=0$, and they satisfy $`\mathbb{E}\,e^{\theta(S+S')}\le(1-\theta)^{-2u}`$. If $|\rho(\zeta')\alpha|^2\ge B_H$, then $SS'\ge\vartheta^2u^2$, and so $S+S'\ge2\vartheta u$. Markov's inequality at $\theta=1-1/\vartheta$ bounds the probability of this by $(\vartheta e^{1-\vartheta})^{2u}$. There are $t$ rows and $N/2$ conjugate pairs of roots, and conditioning $\rho$ at most doubles the probability. ∎

Now we name the two worlds that step H connects. The *joint world* is the one that Stay or Exit reaches after switching the fingerprint. In it the reader $\xi$, the sentinels $\omega$ of $(G;j,i)$, the helpers $z_b$ and, in Exit, the reader $\xi'$ are planted as in the table of Section 3. In $J$, only the lanes $v'$ for $\omega'$ are planted. The *upper world* is $(G;j,i+1)$ for Stay and $(G';i,i+1)$ for Exit. It has sentinels $\omega'$, lanes $v'$, and a reader $\xi^+$, which is $\xi$ in Stay and $\xi'$ in Exit.

Between the two we free $n_H$ duals, where $n_H=u$ in Stay and $n_H=u+t$ in Exit. In Exit, Bad refers to the last increment's $\rho$ and its $\gamma$ on group $G$. In Stay, Bad is empty.

**Lemma (freeing the duals).** Let a test read $\beta$, sig, $\xi^+$, the coefficients and noise of $\omega'$, the lanes $v'$, and the $\rho$ and $\gamma$ of the increments. Let it output 0 on Bad. Then its means in the two worlds satisfy

```math
p_{\mathrm{up}}\le K^{n_H}(p_{\mathrm{joint}}+n_He_K).
```

*Proof.* Let $\mathcal C$ be the set of columns on which $\omega$ is planted: those of $K_j$, of $K_l$ for $l\ge i$, of $\kappa_l$ for $l\ge i+1$, and of $A_s$ and $A_0$. By the table, the $z_b$ are planted exactly on $\mathcal C$, and $\xi$ is planted there too. So in the joint world we may solve the sentinel lanes on $\mathcal C$ from the equations of $\omega'$, with the summed messages.

Each hop below frees one dual $\psi$, whose multiplier in $`\omega'_a`$ we call $\gamma_a$. It applies Corollary H4 with $d=1$, $\ell=u$ and $B=B_H$, and with $`\omega'_a-\gamma_a\psi`$ for the corollary's $\omega_j$. While the equation of $\psi$ holds on a column, the equations of $`\omega'_a`$ and of $`\omega'_a-\gamma_a\psi`$ give the same pivot entry. The secret and noise of $`\omega'_a-\gamma_a\psi`$ are $y_a$ plus terms that involve neither the $y$ nor the $x$ of $\psi$, and those terms are the shift $w_a$. The entries of $x$ and $y_a$ on columns outside a hop are independent of the rest, and count as side data. The rows of $v'$ are computed from $\omega'$ and fresh randomness.

*Free the helpers.* Take $z_1,\ldots,z_u$ in turn, on the columns $\mathcal C$. Here $x=x_b^z$ and $`\gamma_a=\rho_{ab}`$. The side data are $\lambda=0$, every $\rho$ and $\gamma$, the dummies, the readers with their secrets, noises and rows, the other $x^z$, the older increments, and ph. We check the three conditions.

1. The shift $w_0$ is the dummies' part of $z_b$, and $f_k$ is ph or 0.
2. In Stay, the message of $\omega'$ is $`\rho\,\mathrm{ph}`$ on $K_i$ and $`\kappa_{i+1}`$. In Exit, it is $`\rho(\gamma\,\mathrm{LOAD}+\mathrm{ph})`$ on $K_j$, and $`\rho\,\mathrm{ph}`$ on $`\kappa_{i+1}`$. On the rest of $\mathcal C$ it is 0. All of these are computed from the side data.
3. Later helper lanes are solved from the header, the group rows and the side data. Outside $\mathcal C$, all lanes are uniform. The joint norm is at most $B_H$ by part (a) of the last lemma.

*Use the masks.* Now a column's vector $\mathrm{ph}\in R_Q^u$ occurs only as $`\rho\,\mathrm{ph}`$, added to the sentinel lanes of that column. Since $\rho$ is invertible modulo $Q$, these entries are uniform and independent of the rest. In Stay, this leaves $\omega'$ with message 0 on $K_j$, on $K_l$ for $l\ge i+1$, on $\kappa_l$ for $l\ge i+2$, and on $A_s$ and $A_0$. The messages of $\xi$ do not depend on $i$, and $\rho z$ is one more increment. So we have reached $(G;j,i+1)$.

*In Exit, free the old reader.* Take $\xi_1,\ldots,\xi_t$ in turn, on the columns of $K_l$ and $\kappa_l$ for $l\ge j$, and of $A_s$ and $A_0$. Here $x$ is the secret and noise of $\xi_r$, and $`\gamma_a=\sum_b\rho_{ab}\gamma_{b,r}`$.

1. The shift $w_0$ is 0. On the column of $K_j$ that meets the header of $E_c$, LOAD is $P$ times the reader's own secret. So $\lambda_k=P$ there and 0 elsewhere. On the other columns of $K_j$, LOAD is a constant $f_k$.
2. The sentinel lanes are solved with message 0 for $\omega'$ on $K_l$ for $l\ge i$, on $\kappa_l$ for $l\ge i+2$, and on $A_s$ and $A_0$. Elsewhere they are uniform.
3. The other rows of the readers are uniform, or are computed from the header and their own secrets and noises, which are side data. The helper lanes are uniform. Outside Bad, the joint norm is at most $B_H$.

At the end, the secret and noise of $\xi$ occur only in $\omega'$, as the dummy on group $G$ of the increment $\sum_b\rho_bx_b$. The messages of $\xi'$ and $\omega'$ are those of $(G';i,i+1)$.

Each of the $n_H$ hops gives $p_0\le Kp_1+e_K$ in the notation of Corollary H4, and chaining them gives the bound. ∎

It remains to pay for Bad. A world's score reads the sentinels, so it could be correlated with Bad. But it is bounded by a test that does not read them, such as whether the attacker succeeds. For that test we can free the sentinels, and then Bad is independent of everything that the attacker sees.

**Lemma (tail clause).** Let $4\varepsilon_T+4(u+t)(1+m)\varepsilon'\le\varepsilon$. Let $T$ be a test that reads only $\beta$, sig and $\xi^+$. Let $T'\le T$ be a test on the same run that also reads $\omega'$ and $v'$. Then

```math
\mathbb{E}_{\mathrm{up}}T'\le\mathbb{E}_{\mathrm{joint}}T'+\frac\varepsilon2\,\mathbb{E}_{\mathrm{up}}T+(5u+t)e_K+3u\,n_\ell\,e_J.
```

*Proof.* Bad is decided from $(\rho,\gamma)$ alone, in polynomial time. So the last lemma applies to the test that is $T'$ outside Bad and 0 on it. It gives

```math
p_{\mathrm{up}}\le p_{\mathrm{joint}}+n_He_K+(1-K^{-n_H})\,p_{\mathrm{up}},
```

where $1-K^{-n_H}\le2(u+t)(1+m)\varepsilon'$ and $`p_{\mathrm{up}}\le\mathbb{E}_{\mathrm{up}}T`$.

The rest of $`\mathbb{E}_{\mathrm{up}}T'`$ is at most $`\mathbb{E}_{\mathrm{up}}[T\cdot\mathrm{Bad}]`$. For the tests $T\cdot\mathrm{Bad}$ and $T$, free the $`u\,n_\ell`$ rows of $v'$, at $e_J$ each. Then free each $`\omega'_a`$ by Corollary H4 with no hint, with $x=y_a$ and the increments as $w_0$. Mark the resulting world by $\circ$. In it $(\rho,\gamma)$ is independent of the keys and of $T$, so $`\mathbb{E}_\circ[T\cdot\mathrm{Bad}]\le\varepsilon_T\,\mathbb{E}_\circ T`$. The first two bounds of Theorem H3 take us there and back:

```math
\mathbb{E}_{\mathrm{up}}[T\cdot\mathrm{Bad}]\le u\,n_\ell e_J+K^u(\varepsilon_T\,\mathbb{E}_\circ T+ue_K),\qquad\mathbb{E}_\circ T\le K^u(\mathbb{E}_{\mathrm{up}}T+u\,n_\ell e_J+ue_K).
```

The hypothesis gives $K^{2u}\le e^\varepsilon\le2$, so $`\mathbb{E}_{\mathrm{up}}[T\cdot\mathrm{Bad}]\le2\varepsilon_T\,\mathbb{E}_{\mathrm{up}}T+4ue_K+3u\,n_\ell e_J`$. Add the two parts. ∎

In Section 3, $T'$ is the test whose mean is the upper world's $\Phi^\sigma$, restricted to $`l^*=j`$ in Exit. We take $`T=[A^*]`$ in Stay, and $`T=[A^*,\mathrm{valid}_i,l^*=j]`$ in Exit. The two values of $\sigma$ together then cost $\varepsilon a_0+e_h$ in Stay and $`\varepsilon a_{ij}+e_h`$ in Exit, and $\gamma$ keeps its product distribution in every world.

The hypothesis is easy to meet. The width $s_0=8$ admits $\varepsilon'=2^{-130}$ at $N=2^{14}$. Take $\vartheta^2=73$, $t=2$ and any $m\le2^{40}$. At $u=3$ the hypothesis then holds for $\varepsilon\ge2^{-29.7}$, and [our script](../../code/recursion/capped-fixed-size-merging/params.out) takes the least such value. The conditions of Lemma W and Theorem 1 would allow $2^{-24}$ at the parameters of Section 7. At $u=4$ or 5, it holds for every $\varepsilon$ that Lemma W admits at $d'=64$.

The last two lemmas also hold with the optimizations of Section 6. Ad1 adds a lane of $J$ that is computed from $\beta$ and its own randomness, and tests may read it. Ad2 changes only the columns of $K_1$ and their constants $f_k$ and $\lambda_k$, as functions of $\beta$. Ad3 adds the dual $\iota$, whose secret and noise have width $2s_0$. In Exit at $j=1$ we free it after the rows $\xi_r$, by one more hop of the same kind: $\lambda=0$, the constants $f_k$ depend on $\beta$ only, and the multipliers are $`\sum_b\rho_{ab}\gamma_b^\iota`$. These lie in $R'$, so the proof of Lemma (norm tail) applies with $d'$ for $N$ and $\vartheta\sqrt{N/d'}$ for $\vartheta$. At our parameters that adds less than $2^{-1000}$ to $\varepsilon_T$. In the tail clause $t+1$ replaces $t$, which $e_h$ has room for.

### The norm test

A sentinel's noise is a sum of products of three Gaussian factors, $\rho$, $\gamma$ and a dummy, so its tails are heavier than Gaussian. We bound them by conditioning on the multipliers, one layer at a time.

Fix a sentinel $\omega_a$, a root $\zeta'$ of $X^{\prime d'}+1$, and the $n=N/d'$ roots $\zeta$ above it. Let $c$ be a block of $k$ entries of the sentinel's secret and noise, with $\sigma_y=2s_0\sqrt{B_H}$, and measure $|c(\zeta)|^2$ in units of $`(2s_0^2/\pi)\,d'N^2V^2`$. For the increments $l\le D'$, with a missing one counted as 0, put

```math
a_l=\frac{\sum_b|\rho^l_{ab}(\zeta')|^2}{d'V},\qquad X_l(\zeta)=\frac{\sum_{r\le2t}|\sum_b\rho^l_{ab}\gamma^l_{b,r}(\zeta)|^2}{a_l\,d'NV^2}+\frac1{NV},\qquad v(\zeta)=v_0+\sum_la_lX_l(\zeta),
```

with $v_0=\vartheta^2u^2$ and $n_x=2t+1/(NV)$. For a cap $A$ and $`0\le\lambda<1/A`$, let $\mathrm{rt}(\lambda)=-n_x\ln(1-\lambda A)/A$.

**Lemma (the norm test passes).** Fix the $\rho^l$, with $\sum_la_l\le g$ and all $a_l\le A$. Let $`v_0<v_1<v_2`$ and $`0<\theta<1/v_2`$, and put $h(v)=-k\ln(1-\theta v)$. Let $s_1$ be the slope of the chord of $h$ from $v_0$ to $v_1$, and let $`s_2<1/A`$ be at least the slope of the chord from $v_1$ to $v_2$. Then for every $x$ and $`\lambda<1/A`$, the mean of $|c(\zeta)|^2$ over the $n$ roots exceeds $kx$ with probability at most

```math
n\,e^{\mathrm{rt}(\lambda)g-\lambda(v_2-v_0)}+\Big(e^{h(v_0)+\mathrm{rt}(s_1)g}+e^{h(v_1)-s_2(v_1-v_0)+\mathrm{rt}(s_2)g}\Big)^ne^{-nk\theta x}.
```

Over the $\rho^l$, each conditioned as in Lemma W on an event of probability at least $1-\varepsilon$, we have $`\mathbb{E}\exp(\sum_l\mu_la_l)\le(1-\varepsilon)^{-D'}\prod_l(1-\mu_l)^{-u}`$ for $\mu_l\in[0,1)$.

*Proof.* Let $y\in R$ have independent coefficients with $`\mathbb{E}\,e^{cy_i}\le e^{c^2\sigma^2/2}`$. For complex $`h_\zeta`$, the sum $`\mathrm{Re}\sum_\zeta h_\zeta y(\zeta)`$ has coefficients $`\mathrm{Re}\,H_i`$, with $`H_i=\sum_\zeta h_\zeta\zeta^i`$. Now $`\sum_i|H_i|^2=N\sum_\zeta|h_\zeta|^2`$, and $\sum_iH_i^2=0$ because no two roots above $\zeta'$ are conjugate. So the values $y(\zeta)$ satisfy the bound of independent $N\sigma^2$-subgaussian variables, and averaging over Gaussian $`h_\zeta`$ as in Lemma (norm tail) gives $`\mathbb{E}\exp(\sum_\zeta\theta_\zeta|y(\zeta)|^2/N\sigma^2)\le\prod_\zeta(1-\theta_\zeta)^{-1}`$. The same holds for sums of such elements with fixed multipliers, where the variances add.

We use this three times. Given all multipliers, each entry of $c$ has variance $v(\zeta)$ at $\zeta$, so $`\mathbb{E}\exp(\theta\sum_\zeta|c(\zeta)|^2)\le\prod_\zeta e^{h(v(\zeta))}`$ if all $v(\zeta)\le v_2$. Given the $\rho^l$, for $`0\le\lambda_\zeta<1/A`$,

```math
\mathbb{E}\exp\Big(\sum_\zeta\lambda_\zeta(v(\zeta)-v_0)\Big)\le\prod_{\zeta,l}(1-\lambda_\zeta a_l)^{-n_x}\le\prod_\zeta e^{\mathrm{rt}(\lambda_\zeta)g},
```

using $e^z\le(1-z)^{-1}$ for the constant in $X_l$, and the convexity of $-\ln(1-\lambda a)$ on $[0,A]$. Markov's inequality at one root gives the first term. Since $h$ is convex, $e^{h(v)}\le e^{h(v_0)+s_1(v-v_0)}+e^{h(v_1)+s_2(v-v_1)}$ on $[v_0,v_2]$, and $s_1\le s_2$. Expand the product of these sums over $\zeta$, bound each term by the display, and collect the terms again. Markov's inequality gives the second term. The last claim is the third use, with a factor $1/(1-\varepsilon)$ for the conditioning of each $\rho^l$. ∎

To bound $e_N$, cut the ranges of $\sum_la_l$ and $\max_la_l$ into cells. The last claim bounds the probability of a cell by its lower corner, and the first bounds the failure given its upper corner. Then take a union over sentinels, conjugate pairs of roots and blocks. The bound $M_s$ is treated alike at a single root $\zeta$, by cutting the range of $v(\zeta)$ too. Given the $\rho^l$, the coefficients on the groups are subgaussian with variance $d'NV^2\sum_la_l$, so their part is a product of two factors as in Lemma (norm tail). The readers' 1-norms are bounded as in An1(c). With Ad3, $v(\zeta)$ gains a term $(d'/N)\sum_la_lX'_l$ that is the same at all $\zeta$, and we add a bound on it to $v_0$.

[The script `tails.py`](../../code/recursion/capped-fixed-size-merging/tails.py) evaluates these bounds in floating point. At the parameters of Section 7, the part for the secret [is](../../code/recursion/capped-fixed-size-merging/params.out) $2^{-117}$, $2^{-137}$ and $2^{-151}$ at spreads 1.7, 1.8 and 1.9, and the total at 1.9 is $2^{-147.8}$.
