# Supplement: options for the quantum reductions

This page continues [the quantum reductions for a shielded ledger without recursion](quantum-ledger-reductions.md), which we call the main page. Those reductions turn a quantum attacker on the ledger into programs that attack a hash function, and the programs are very slow. That has a price in bytes. For a random function with $j$ output bits, our bounds on a program of time $t$ grow like $t^3 2^{-j}$, so doubling the time costs three more bits of digest.

Here we swap parts of the argument, one at a time, to see what can be gained. The first swap gains the most.

- Section S4 replaces two nested measurements by a single one, which makes the reduction about $2^8$ times faster at our sizes (Theorem S4.6). The main page's figures for its parameter set W rest on this section.
- Section S5 reads all witnesses in one run, by looking their keys up in an oracle's cells. It costs 112 bytes on chain, and covers no more queries than the clock of Section S1 does without them.
- Section S10 composes two extractors on one chain: one replays a classical run, and the other searches for a key.
- Section S11 lets a device approve a payment with a proof in place of a signature.
- Section S12 refines the terms that we pay for naming the ledger's history by oracle digests. This moves a figure only for very parallel attackers.

Notation, and results without an S in their number, are from the main page. Its four supplements share one numbering. [The supplement on the clock](quantum-ledger-reductions-segments.md) has S1–S3 and S6–S9, [the supplement on set W](quantum-ledger-reductions-set.md) has S13–S16, S20 and S21, and [the supplement on memos](quantum-ledger-reductions-memos.md) has S17–S19.

## The argument that we vary

**The ledger.** In [the flat ledger](../systems/flat-ledger-theorems.md), a transaction leaves a *stub* of digests on chain, from which validators derive the challenges of its wallet's proof with an oracle $G$. The rest of that proof, its *body*, is checked inside a block proof, which uses a second oracle $G'$. A *type* fixes a proof's protocol and circuit. Attackers are quantum programs, and $G,G'$ are quantum random oracles.

The hash $h$ that circuits compute is a fixed function, and $`h_{\omega}`$ is its truncation to $\omega$ bytes. Our bounds therefore speak of explicit programs. $\mathrm{Col}(h)$ is the probability that such a program finds a collision. $\mathrm{Clp}(h)$ is a program's *gap* in [Unruh](https://eprint.iacr.org/2015/361)'s collapsing game, its advantage in telling whether a superposition of preimages of one digest was measured.

Our quantum rewinding yields only one witness, so the main page changes the ledger, in either of two ways, until one is enough. The *ledger with pins* (Theorem A1) sends statistically binding commitments with each proof. In the *ledger with a searched key* (Theorem A2), each proof carries a short form of its witness, encrypted under a 32-byte key that the sender derives. Whoever holds that key can decrypt, and the reduction finds it by search.

**The run.** The attacker, the honest parties and the validator make up one *run*. It takes time $T$, makes $q$ superposed queries to each oracle, and ends in a state $\varphi$ with at most $N$ transactions. Oracle answers are kept in registers called *cells*, which hold challenges or *names*, the oracle's digests. From the cells, a *reading* recovers the history $Z$ on which a transaction builds, and $M_Z$ projects on that outcome.

A *site* $\mathsf{s}$ pairs $Z$ with a *point*, the oracle input that draws one round's challenge. A *label* $\lambda$ consists of a transaction's first site and first message, and $`\Pi_{\lambda}`$ projects on the states in which that transaction passes a test of acceptance, Sel. The run names at most $N_0$ candidates for this test. For a set $\Theta$ of false labels, we want to bound the probability $`p_{\Theta}`$ that one of them passes, or the expected number $`N_{\Theta}`$ that do.

**Filters.** A *frame* rewinds the run to one of its queries, where we can ask whether a challenge is still fresh, that is, uniform and unentangled. A map $S$ builds accepted states out of vectors whose challenge is fresh in some frame. For a small $\tau>0$, the site's *filter* is $`\Phi=\tau(SS^{*}+\tau)^{-1}`$, which is near 1 on proofs that would fail if the challenge were redrawn. The main page's fact (E1) describes it as a minimum:

```math
\langle\chi|\Phi|\chi\rangle=\min_{\xi}\ \lVert\chi-S\xi\rVert^2+\tau\lVert\xi\rVert^2.
```

By (E2), a procedure called *Test* measures $\Phi$ approximately, in about $2.5/\sqrt{\tau}$ *turns*. A turn applies a pair of reflections, Rot, as in Grover's algorithm, and rewinds the whole run.

**The reduction.** Theorem Q bounds $`p_{\Theta}`$ in four steps.

1. The *energy* is a weighted sum of the filters, plus a term called the *read*. The read detects a proof whose witness has a valid *word* $\Omega$, a short excerpt that passes a predicate Val. A false label has no valid word. On the real run the filters sum to a number $\Psi$, whose main term is of the order of $q^2$ times the proof's round error (Lemma 7). While $\Psi$ is small, false transactions are rare or start at low energy.
2. *Cut* keeps the part of the state that has low energy, and *Amp* amplifies it.
3. A proof opens $\ell'$ of its $\ell$ committed columns, each by a *chain* of $\bar{\ell}$ preimages under $h$. *Fill* collects these chains in a *table*. It works in *epochs*, each of which raises a penalty on opening a column that the table lacks. By (E3), energy and penalty together hardly grow, unless a collapsing gap is large.
4. *Find* decodes a witness from the table and turns it into a collision.

There are three hypotheses. (CK) is the proof's round-by-round knowledge soundness, with error $\varepsilon_i$ in round $i\le r$. That round has $b_i$ grinding bits, and $\hat{\varepsilon}=\max 2^{-b_i}\varepsilon_i$. (SY) says that the proof sends the inner product of the word with its first challenge, up to an offset, which is what the read uses. (W) says that a witness whose word is not valid gives a collision of $`h_{\omega}`$.

The time $T'$ adds the reading and the decoder to $T$, and $T_2$ is the time of the reduction up to the end of Fill. Means $\mathbf{E}$ include a key of $h$, if it has one. As on the main page, bounds are proved and running times are estimates by counting. Figures for security use ideal values for the hash, and the allowances of Section S3 for honest work, which omit wallets' scans and mining.

## S4. A faster rewinding, and other variants of Section 4

### One energy, no nesting

Fill runs phase estimation on the energy. Each of its steps has to measure the filters, and so runs Test, which is a long estimation of its own. Can one estimation do both jobs?

The right side of (E1) suggests how. Before we minimize over $\xi$, it is a plain quadratic form in the pair $(\chi,\xi)$, with no inverse in it. So we make $\xi$ part of the quantum state, and take that form as the energy. We call it the *flat energy*, and one turn for it rewinds the run just once.

For a small case, let $S$ be a number $s$, where $s^2$ is the probability that a proof survives a redrawn challenge. If $s^2$ is well above $\tau$, the pair $(1,1/s)$ costs only $\tau/s^2$. If the proof survives only on a fraction $\varepsilon$ of bad challenges, every pair $(1,\xi)$ costs at least $\tau/(\tau+\varepsilon)$. We never have to compute the best $\xi$. We store it at a small scale, so that a pair that we can prepare overlaps well with the best one, and let Cut pick out the part with low energy. The state-conversion algorithm of [Lee et al.](https://arxiv.org/abs/1011.3020) rests on the same idea: the eigenvector that it detects is a part of its start state plus a small multiple of a solution vector (their Claim 4.4).

The factor of about $1/\sqrt{\tau}$ in the time remains, since the new energy has a norm of about $1/\tau$. What we save is the overhead of nesting. We also use about half as many epochs of Fill.

### The flat energy

**Parameters.** The letters $`\mathsf{B},\mathsf{G},\mathsf{V},\mathsf{g},\mathsf{h},\mathsf{j},\mathsf{l},\mathsf{t},\mathsf{u},\mathsf{v},\mathsf{x},\mathsf{s}_1`$ are local to this section. Fix a *stiffness* $\mathsf{x}\ge 2^{40}$, which plays the part of $1/\tau$, and a number $\mathsf{l}>0$, which will control the overlap. Put $`\mathsf{e}_0=2^{-10}`$, and assume that $`\mathsf{e}_0\ge\sqrt{\mathsf{x}}/|\mathbb{F}|`$ for the field $\mathbb{F}$ of (SY). For each type and round $i$, with $\varepsilon_i$ raised if necessary to be positive, put

```math
\gamma_i=1+\sqrt{\frac{\mathsf{x}\varepsilon_i}{1+\mathsf{l}}},\qquad\mathsf{G}_i=1+\frac{\mathsf{x}\varepsilon_i}{\gamma_i-1}+\frac{[i=1]}{\gamma_i},\qquad\mathsf{g}_i^2=\frac{\gamma_i}{\mathsf{x}}.
```

These weights satisfy

```math
\frac{\gamma_i(\mathsf{G}_i+\mathsf{l})}{\mathsf{x}}=\Big(\sqrt{\varepsilon_i}+\sqrt{\frac{1+\mathsf{l}}{\mathsf{x}}}\Big)^2+\frac{[i=1]}{\mathsf{x}}.
```

Let $\bar{\varepsilon}$ be the maximum of $2^{-b_i}$ times this number. It is the round error that our bound will pay, and it tends to $\hat{\varepsilon}$ as the stiffness grows. Put $\tau_i=2^{b_i}\bar{\varepsilon}/\gamma_i$, so that $`\tau_i\ge(\mathsf{G}_i+\mathsf{l})/\mathsf{x}`$, and assume that $\tau_i\le 2^{-20}$. With these $\gamma_i$ and $\tau_i$, Lemma 7 bounds $\mathbf{E}\Psi$, and its constant 1.03 improves to $`\coth^2(5/2)<1.0274`$.

**The space.** Fix a label $\lambda$. In round $i$, $`\Pi_{\lambda}`$ splits into blocks $`\Pi_{\mathsf{s},\mu}`$, one for each site $\mathsf{s}$ and list $\mu$ of messages so far. The isometry $\iota_i$ records the block, and adds a superposition of frames $\mathsf{f}$ with the weights $`\varpi_{\mathsf{f}}`$ of Section 3:

```math
\iota_i\chi=\sum_{\mathsf{s},\mu}|\mathsf{s},\mu\rangle\,\Pi_{\mathsf{s},\mu}\chi\,|\varpi\rangle,\qquad|\varpi\rangle=\sum_{\mathsf{f}}\sqrt{\varpi_{\mathsf{f}}}\,|\mathsf{f}\rangle.
```

The projector $P_i$ says that the site's challenge is fresh in the frame: it is $\bar{P}^{(\mathsf{f})}$ on $|\mathsf{s},\mu,\mathsf{f}\rangle$. Put $`S_i=\iota_i^{*}P_i`$. Let $\iota_0$ and $Y_0$ be the isometry $\iota$ and the projector $Y$ of the read (Lemma 8).

A state of the reduction now has one more component for each round. It lies in

```math
\mathcal{E}=\{\Xi=(\chi,v_1,\ldots,v_r):\chi\in\mathrm{im}\,\Pi_{\lambda},\ \iota_i^{*}v_i=\mathsf{g}_i\chi\},
```

and its flat energy is

```math
\langle\Xi|H|\Xi\rangle=\mathsf{x}\lVert Y_0\iota_0\chi\rVert^2+\sum_i\big(\mathsf{x}\lVert(1-P_i)v_i\rVert^2+\mathsf{G}_i\lVert v_i\rVert^2\big)+\mathsf{e}_0\lVert\Xi\rVert^2.
```

Each $`v_i/\mathsf{g}_i`$ is a way of spreading $\chi$ over the frames. Its fresh part is the $\xi$ of (E1) and is cheap, while the rest is expensive. The first term is the read, and the last keeps the energy away from zero.

The states that we can prepare are $`\mathsf{j}\chi\propto(\chi,\mathsf{g}_1\iota_1\chi,\ldots,\mathsf{g}_r\iota_r\chi)`$, scaled so that $\mathsf{j}$ is an isometry. The space splits as $`\mathcal{E}=\mathrm{im}\,\mathsf{j}\oplus\bigoplus_i\ker\iota_i^{*}`$.

**A turn.** Put $`\bar{\mathsf{x}}=\mathsf{x}+3+\max\mathsf{G}_i`$, with the maximum over rounds and types. Then $H$, like its extension $H'$ in Lemma S4.4, has the form $`\bar{\mathsf{x}}\,\iota^{*}Y\iota`$ for an isometry $\iota$ and a projector $Y$. On a branch of weight $\mathsf{x}/\bar{\mathsf{x}}$, $Y$ is $Y_0$ after $\iota_0$ or is $1-P_i$, according to the component. Further branches, marked by flags, supply the constants and the boxes of Lemma S4.4. The box terms and the read's phases sit in $\iota$, where they are controlled by the proof body and keep the basis state.

So Rot turns the plane of an eigenvector with energy $\bar{\mathsf{x}}\sin^2\vartheta$ by the angle $2\vartheta$. A turn computes Sel once and runs one frame. It takes time $T_c\le 2T$, if $T$ also covers a scan of the flags and the accesses to table and boxes.

### Who has low energy

We need two facts about the flat energy. The first says that once the table is full enough, a state of low energy gives a collision.

Let $`V_{\mathsf{o}}`$ project on the bodies that open the list $\mathsf{o}$ of chains, and let $`\#\mathsf{o}`$ count the opened columns that the table leaves empty. The *penalty* at rate $\mathsf{u}$ is $`\mathrm{Pen}_{\mathsf{u}}=\sum_{\mathsf{o}}\min(1,\mathsf{u}\,\#\mathsf{o})V_{\mathsf{o}}`$. The projector Co says that Find outputs a collision. These operators act on $\chi$ alone, and Find begins by measuring which component the state is in.

**Lemma S4.1 (cover).** Assume (CK), (W) at $\lambda$ and, unless Val is always false, (SY). If $\lambda$ occurs in the run, then for every table and every $\Xi\in\mathcal{E}$,

```math
\lVert\Xi\rVert^2\le\langle\Xi|H|\Xi\rangle+\langle\chi|\mathrm{Pen}_1+\mathrm{Co}|\chi\rangle.
```

*Proof.* Let $D_i$ say that the challenge of round $i$ is bad. Let Tru say that the word $`\Omega^{*}`$ which the table fixes is valid, and that the proof sends the right inner product for it. As in Lemma 9, $`\lVert\chi\rVert^2\le\langle D_1\vee\mathrm{Tru}+\sum_{i>1}D_i+\mathrm{Pen}_1+\mathrm{Co}\rangle`$ and $\lVert D_iS_i\rVert^2\le\varepsilon_i$. We show that the energy pays for each round's term.

Split $\chi=\psi+S_i\xi$, where $`\xi=P_iv_i/\mathsf{g}_i`$ and $`\psi=\iota_i^{*}(1-P_i)v_i/\mathsf{g}_i`$. Then $\gamma_i\lVert\psi\rVert^2\le\mathsf{x}\lVert(1-P_i)v_i\rVert^2$ and $\lVert\xi\rVert^2\le\mathsf{x}\lVert v_i\rVert^2/\gamma_i$. With $y=\lVert\psi\rVert+\sqrt{\varepsilon_i}\lVert\xi\rVert$, Cauchy–Schwarz gives

```math
\langle D_i\rangle\le y^2\le\gamma_i\lVert\psi\rVert^2+\frac{\mathsf{x}\varepsilon_i}{\gamma_i-1}\lVert v_i\rVert^2.
```

Round 1 must also pay for Tru. Let $`\mathsf{s}_1^2=\langle D_1\vee\mathrm{Tru}\rangle`$ and $y_0=\lVert Y_0\iota_0\chi\rVert$, and let $`\Omega^{*}`$ be valid, since Tru is 0 otherwise. In the notation of Lemma 8, $`\mathrm{Tru}=(\varkappa\,\mathrm{Tru}'+1)/|\mathbb{F}|`$, where $\mathrm{Tru}'$ is the mean phase over $\upsilon\ne 0$. The vector $`\varkappa^{-1/2}\sum\mathrm{ph}(\upsilon(\langle\mathsf{a},\Omega^{*}\rangle+\mathsf{y}_0))\,\xi_{\mathsf{f}}|\upsilon,\mathsf{f}\rangle`$ lies in $`\mathrm{im}\,Y_{\Omega^{*}}`$ and has norm at most $\lVert\xi\rVert$. Its inner product with $\iota_0\chi$ is $\langle\chi|\mathrm{Tru}'S_1\xi\rangle$. So $`\mathsf{s}_1^2\le\mathsf{s}_1y+y_0\lVert\xi\rVert+\lVert\chi\rVert\lVert\xi\rVert/|\mathbb{F}|`$, and therefore

```math
\mathsf{s}_1^2\le y^2+\mathsf{x}y_0^2+\lVert\xi\rVert^2/\mathsf{x}+\mathsf{e}_0\big(\lVert\chi\rVert^2+\lVert\xi\rVert^2/\mathsf{x}\big).
```

Sum over the rounds, and add $\sum\lVert v_i\rVert^2$ to both sides. ∎

The second fact says that if false transactions are accepted more often than $\Psi$ explains, then a share of the state that we prepare has low energy. The *weight* of a vector is its squared norm.

**Lemma S4.2 (start).** Let no label in $\Theta$ have a valid word. Let $\Psi'=1.002\Psi$, $\mathsf{e}>0$ and $`\mathsf{e}_1=\mathsf{e}+\mathsf{e}_0`$. Then $`\bigoplus_{\Theta}\mathsf{j}\Pi_{\lambda}M_Z\varphi`$ has weight at least $`(N_{\Theta}-\Psi'/\mathsf{e})/(1+\mathsf{e}/\mathsf{l})`$ on the eigenvalues of $H$ up to $`\mathsf{e}_1`$.

*Proof.* We build a vector of low energy that overlaps ours. For $`\chi=\Pi_{\lambda}M_Z\varphi`$, take $`\xi_i\in\mathrm{im}\,P_i`$ optimal in (E1), block by block, and put $\psi_i=\chi-S_i\xi_i$. Then $\lVert\psi_i\rVert^2+\tau_i\lVert\xi_i\rVert^2$ is at most $`\langle\Phi_{\lambda,i}\rangle_Z`$, the filter that $\Psi$ counts with weight $\gamma_i$.

The vector $\Xi$ with components $\chi$ and $`v_i=\mathsf{g}_i(\xi_i+\iota_i\psi_i)`$ lies in $\mathcal{E}$, and $\langle\Xi|\mathsf{j}\chi\rangle\ge\lVert\chi\rVert^2$. Since $Y_0=0$ on $\Theta$,

```math
\langle\Xi|H-\mathsf{e}_0+\mathsf{l}|\Xi\rangle\le\mathsf{l}\lVert\chi\rVert^2+\sum_i\gamma_i\big(\lVert\psi_i\rVert^2+\tau_i(\lVert\xi_i\rVert+\lVert\psi_i\rVert)^2\big).
```

Over $\Theta$ this sums to at most $`\mathsf{l}N_{\Theta}+\Psi'`$, because $\tau_i\le 2^{-20}$. Let $y$ be the weight that we want to bound. Cauchy–Schwarz, with $`H-\mathsf{e}_0+\mathsf{l}`$ on one side and its inverse on the other, gives

```math
N_{\Theta}^2\le(\mathsf{l}N_{\Theta}+\Psi')\Big(\frac{y}{\mathsf{l}}+\frac{N_{\Theta}-y}{\mathsf{e}+\mathsf{l}}\Big).
```

We may assume that $`\Psi'\le\mathsf{e}N_{\Theta}`$, and solve for $y$. ∎

### Filling the table

Each epoch of Fill measures the energy once, with a procedure that we call *Dephase*. A *history* is a sequence of its outcomes, which either stops or returns a state, and $\mathbf{E}$ sums over histories by weight. If we count a stop as energy 1, then Dephase hardly raises the energy, and what it returns is nearly an eigenvector.

**Lemma S4.3 (Dephase).** Let $`H'=\bar{\mathsf{x}}\,\iota^{*}Y\iota\succeq\mathsf{e}_0`$, let $k$ be even, and let the precision be $\mathsf{h}=\pi\sqrt{\bar{\mathsf{x}}}/k\le 1$. From any vector in the planes of Rot, $k/2+2^{12}\sqrt{\bar{\mathsf{x}}}$ turns give a number $\mathsf{e}'$, and either stop or return to $`\mathrm{im}\,\iota`$ with $\mathsf{e}'\le 1$. From a start in $`\mathrm{im}\,\iota`$, each returning history applies a function of $H'$. On the eigenvalue $y^2$,

```math
\mathbf{E}[1_{\mathrm{stop}}+1_{\mathrm{ret}}\,y^2]\le\min(y^2,1)+2\mathsf{h}+2^{-40},\qquad\mathbf{E}[1_{\mathrm{ret}}(\mathsf{e}'-y^2)^2]\le\mathsf{h}^2(1+y^2)/2.
```

*Proof.* We use phase estimation with a sine window. Prepare the amplitudes $\sqrt{2/k}\sin(\pi j/k)$ for $`j<k`$, apply $\mathrm{Rot}^{j-k/2}$, and measure the Fourier value $t$. Put $\vartheta'=\pi|t|/k\le\pi/2$ and $\mathsf{e}'=\bar{\mathsf{x}}\sin^2\vartheta'$. A phase $e^{2\pi it/k}$ shifts $j$ cyclically, so on either eigenvector of Rot, $\sin^2(\pi t/k\mp\vartheta)$ has mean $\sin^2(\pi/(2k))$. It bounds $(\sin\vartheta'-\sin\vartheta)^2$, and hence $\mathbf{E}(\sqrt{\mathsf{e}'}-y)^2\le\mathsf{h}^2/4$.

Stop if $\mathsf{e}'>1$. Otherwise $(\sqrt{\mathsf{e}'}+y)^2\le 2(1+y^2)$, which gives the second bound. For the first, $\mathsf{e}'$ and $y^2$ lie on opposite sides of 1 with probability at most $\min(1,\mathsf{h}^2/(4(1-y)^2))$. That mistake costs $|1-y^2|$, and the product is at most $2\mathsf{h}$.

To return, measure $`\iota\iota^{*}`$ up to 100 times, and stop if the outcome is never 1. After each outcome 0, apply $\mathrm{Rot}^j$ with $j$ uniform from 1 to $k'=\lceil 32\sqrt{\bar{\mathsf{x}}}\rceil$. For $`\mathsf{e}_0\le y^2\le 1`$, such a try returns with probability at least $\frac{1}{2}-1/(4k'\sin 2\vartheta)\ge\frac{1}{4}$. ∎

How does measuring an energy fill a table? As in [the quantum bound for logged proofs](logged-pcd-quantum-bound.md), we give each empty column a register, its *box*. We add a weak term to the energy that swaps "empty" with the chain that the proof opens there. Then we run Dephase, and measure the boxes into the table.

Suppose first that a column has only one possible chain. Where the proof opens it, our term is $\mathsf{u}/3$ times the matrix with rows $(3,1)$ and $(1,2)$, in the basis "empty", "full". An empty box thus costs exactly the penalty $\mathsf{u}$. Let $\psi$ and $\psi'$ be the parts of a state that open the column with the box empty and full. In an exact eigenvector, the eigenvalue equation forces the balance $\lVert\psi\rVert^2=\mathrm{Re}\langle\psi|\psi'\rangle+\lVert\psi'\rVert^2$, so the term has mean $\frac{5}{3}\mathsf{u}\lVert\psi\rVert^2$.

Once the box is measured, only $\psi$ still pays a penalty. So the same energy now affords a rate $5/3$ times higher. When several chains are possible, we build a Test that notices if the balance fails, and so tells a measured chain from an unmeasured one. That costs a collapsing gap, and lowers $5/3$ to 1.63, against $5/4$ in (E3).

**Lemma S4.4 (epoch).** Let the histories that have not stopped weigh $\mathsf{W}$, with $`\mathbf{E}\langle H+\mathrm{Pen}_{\mathsf{u}}\rangle\le\mathsf{W}`$. Let $`\mathsf{u}<1`$, $\ell\ge 200$ and $\mathsf{h}\le\mathsf{u}/1000$. After an epoch with one Dephase,

```math
\mathbf{E}\big[1_{\mathrm{stop}}+1_{\mathrm{ret}}\langle H+\mathrm{Pen}_{1.63\mathsf{u}}\rangle_{\mathrm{after}}\big]\le\mathbf{E}\langle H+\mathrm{Pen}_{\mathsf{u}}\rangle_{\mathrm{before}}+(2.25\ell\mathsf{h}+2^{-40})\mathsf{W}+1.63\bar{\ell}\,\mathrm{Clp}(h).
```

*Proof.* Call $\mathsf{o}$ *active* if $`\mathsf{u}\,\#\mathsf{o}<1`$, and let $V'$ sum the other $`V_{\mathsf{o}}`$. For an empty column, let $`\mathsf{V}_y`$ sum the active $`V_{\mathsf{o}}`$ that have the chain $y$ there, and put $`\mathsf{V}=\sum_y\mathsf{V}_y`$. The column's box has a basis of $\bot$ and the chains. With $\mathsf{u}'=\mathsf{u}/3$, let

```math
H'=H+V'+\mathsf{u}'\sum_{\mathrm{columns}}\Big[\mathsf{V}(2+|\bot\rangle\langle\bot|)+\sum_y\mathsf{V}_y(|y\rangle\langle\bot|+|\bot\rangle\langle y|)\Big].
```

On $`\mathrm{im}\,\mathsf{V}`$, a box term has eigenvalues between $0.46\mathsf{u}$ and $1.21\mathsf{u}$. The epoch starts from empty boxes, where $`\langle H'\rangle=\langle H+\mathrm{Pen}_{\mathsf{u}}\rangle`$, runs Dephase for $H'$, and measures the boxes into the table. A function of $H'$ writes only chains into them.

*What must be shown.* Let $\Xi$ be a returning history before that measurement. Its residual $\varrho=(\mathsf{e}'-H')\Xi$ has $\sum\lVert\varrho\rVert^2\le\mathsf{h}^2\mathsf{W}$ by Lemma S4.3. Fix a column and write $`\Xi=\Xi_{\bot}|\bot\rangle+\sum_y\Xi_y|y\rangle`$. Put $`\psi=\mathsf{V}\Xi_{\bot}`$, $\psi_y=\mathsf{V}\Xi_y$ and $`\psi'=\sum_y\mathsf{V}_y\psi_y`$. Summing over columns and histories, let

```math
\mathsf{v}_0=\sum\lVert\psi\rVert^2,\quad\mathsf{v}_1=\sum\lVert\psi'\rVert^2,\quad\mathsf{v}_2=\sum\sum_y\lVert\psi_y\rVert^2,\quad\mathsf{v}_3=2\mathsf{v}_0+2\sum\mathrm{Re}\langle\psi|\psi'\rangle+\mathsf{v}_2,
```

so that $`\mathsf{v}_1\le\mathsf{v}_2`$. The box terms have mean $`\mathsf{u}'(\mathsf{v}_0+\mathsf{v}_2+\mathsf{v}_3)`$, and the new penalty has mean at most $`\langle V'\rangle+4.89\mathsf{u}'\mathsf{v}_0`$. So we want $`\mathsf{v}_0+\mathsf{v}_2+\mathsf{v}_3\ge 4.89\mathsf{v}_0`$, up to errors.

*The eigenvalue equation.* Let $`\mathsf{B}^{*}\mathsf{B}`$ be $H'$ with $2\mathsf{u}'\mathsf{V}$ in place of this column's term. It ignores the box, and is at most $H'+0.21\mathsf{uV}$. On $\mathcal{E}$,

```math
(\mathsf{e}'-\mathsf{B}^{*}\mathsf{B})\Xi_{\bot}=\mathsf{u}'(\psi+\psi')+\varrho_{\bot},\qquad(\mathsf{e}'-\mathsf{B}^{*}\mathsf{B})\Xi_y=\mathsf{u}'\mathsf{V}_y\psi+\varrho_y.
```

We make these equations linear in $\mathsf{B}$, so that the time of the Test grows only like $\sqrt{\bar{\mathsf{x}}}$. The matrix $X$ with rows $`(\mathsf{e}',-2\mathsf{B}^{*})`$ and $(-2\mathsf{B},4)$ sends $\tilde{\Xi}=(\Xi,\mathsf{B}\Xi/2)$ to $`((\mathsf{e}'-\mathsf{B}^{*}\mathsf{B})\Xi,0)`$.

*The Test.* Define $\mathsf{t}$ by $\mathsf{u}'\mathsf{t}=0.894\mathsf{h}$, and put $\mathsf{g}=\mathsf{u}'\sqrt{\mathsf{t}}$, $\mathsf{x}'=2\sqrt{\bar{\mathsf{x}}}+7$ and $\tau=(\mathsf{u}'\mathsf{t}/\mathsf{x}')^2$. Let $`\Phi=\tau(SS^{*}+\tau)^{-1}`$ for

```math
S(\xi_1,\xi_2)=(\mathsf{g}\xi_1,\ \mathsf{gV}\xi_2,\ -\mathsf{u}'\mathsf{V}\xi_1-X\xi_2)/\mathsf{x}'.
```

Here $\xi_1$ and the first two slots lie in $`\mathrm{im}\,\mathsf{V}`$, and $\mathsf{V}\xi_1$ is projected to $\mathcal{E}$. We apply $\Phi$ to $\hat{\psi}=(2\psi,\psi,0)$, with the chain measured or not.

If it is not measured, we use the dual of (E1), $`\langle\chi|\Phi|\chi\rangle=\max_{\chi'}2\mathrm{Re}\langle\chi'|\chi\rangle-\lVert\chi'\rVert^2-\lVert S^{*}\chi'\rVert^2/\tau`$. As $`S^{*}`$ sends $`(\psi,\psi+\psi',\sqrt{\mathsf{t}}\,\tilde{\Xi}_{\bot})`$ to $`(0,-\sqrt{\mathsf{t}}\varrho_{\bot})/\mathsf{x}'`$, we get $`\sum\langle\Phi\rangle\ge 4\mathsf{v}_0-\mathsf{v}_1-\mathrm{err}_{\bot}`$.

If it is measured, we use (E1) itself. As $S$ sends $`(\mathsf{x}'/\mathsf{g})(\mathsf{V}_y\psi,-\tilde{\Xi}_y)`$ to $`(\mathsf{V}_y\psi,-\psi_y,\varrho_y/\mathsf{g})`$, we get $`\sum\langle\Phi\rangle\le\mathsf{v}_3+\mathsf{t}\mathsf{v}_0+\mathrm{err}'`$.

The two errors sum to $\mathrm{err}\le\mathsf{t}\sum\lVert\tilde{\Xi}\rVert^2+\ell\mathsf{h}^2\mathsf{W}/\mathsf{g}^2$. Since $\lVert\tilde{\Xi}\rVert^2=\lVert\Xi\rVert^2+\lVert\mathsf{B}\Xi\rVert^2/4$, this gives $\mathsf{u}'\mathrm{err}\le 2.24\ell\mathsf{hW}$. Let $\mathsf{v}$ be the weight that Test accepts from $\hat{\psi}/\sqrt{5}$, less the weight that it accepts with $y$ measured. As $`\mathsf{t}<0.003`$,

```math
\mathsf{v}_0+\mathsf{v}_2+\mathsf{v}_3\ge 4.89\mathsf{v}_0-\mathrm{err}-5\mathsf{v}/1.0274.
```

*The games.* It remains to bound $\mathsf{v}$ by collapsing gaps. Run the reduction up to $\Xi$. Add an index $`1\le j<1/\mathsf{u}`$, with amplitude $\sqrt{\mathsf{u}}$ for each value and the rest idle. Keep the part where the component is $\chi$, the opening $\mathsf{o}$ is active, and the box of its $j$-th empty column holds $\bot$. Write down that column, erase $j$, and measure the column, which leaves $`\sqrt{\mathsf{u}}\,\psi`$. Now measure the links of the chain in order. Each link is one collapsing game, whose second stage is the Test, so $`\mathsf{uv}\le\bar{\ell}\,\mathrm{Clp}(h)`$.

To run the Test, observe that $`\mathsf{x}'S^{*}`$ combines $1$, $\mathsf{V}$ and $\mathsf{B}$ with weights of sum at most $\mathsf{x}'$. For $`\mathsf{B}=\sqrt{\bar{\mathsf{x}}}\,Y\iota`$, the matrix $X$ acts on $`\mathrm{im}\,\iota\oplus\mathrm{im}\,Y`$, which are two slots of one space. There $\mathsf{B}$ and $`\mathsf{B}^{*}`$ together are a compressed swap of the slots, and so is $\mathsf{V}$, behind the circuit of $\iota$. Thus $`S^{*}`$ is a block of a unitary that permutes slots, between projectors that cost one turn each, and Test takes $(5.6\sqrt{\bar{\mathsf{x}}}+20)/\mathsf{h}$ turns. ∎

**The whole of Fill.** Choose two small losses: $\zeta_1$ for the penalty at the start, and $\zeta$ for imprecision. Fill runs $`\bar{J}=\lceil\log_{1.63}(\ell'/\zeta_1)\rceil`$ epochs, which raise the rate through $`\mathsf{u}_j=1.63^{j-\bar{J}}`$ to 1, and Find follows. The precision is $\mathsf{h}=\zeta/(2.25\bar{J}\ell)$, where we raise $\ell$ if necessary until $\ell\ge 200$ and $`\mathsf{h}\le\mathsf{u}_0/1000`$. We round $k$ up to a power of two times a number below $2^{10}$.

Put $`\mathrm{Hash}=1.63\bar{J}\bar{\ell}\,\mathrm{Clp}(h)+\mathrm{Col}(h_{\omega})`$. Take a start of weight $\mathsf{W}$, some of whose histories may already have stopped. Lemma S4.4 for each epoch, and Lemma S4.1 at the end, show that this start satisfies

```math
\mathsf{W}\le\mathbf{E}[1_{\mathrm{stop}}+1_{\mathrm{ret}}\langle H\rangle]+(\zeta_1+\zeta+\bar{J}2^{-40})\mathsf{W}+\mathrm{Hash}.\tag{†}
```

In words, any state that we can prepare has a mean energy near 1 or above, unless the hash terms are large compared with its weight.

If energy and penalty together ever exceed the weight not yet stopped, Lemma S4.4 ceases to apply, but then (†) holds already. We do not know in which epoch that happens. So $\mathrm{Clp}(h)$ here covers $\bar{J}$ programs, of which the $j$-th draws its game from the first $j$ epochs. Lemma S15.1 of [the supplement on set W](quantum-ledger-reductions-set.md) removes the hypothesis, and leaves one program.

### The bound

Lemma S4.2 gives us some weight at low energy, and by (†) a whole state of low energy makes the hash terms large. Cut and Amp turn the one into the other. Since Dephase accepts any vector in the planes of Rot, Cut no longer has to undo its estimate. Its window is now very long, so we also remove the factor $\mathsf{n}+1$, the window's length, from the error of Lemma 10.

**Lemma S4.5 (Cut).** Let $`0\le\vartheta_1<\vartheta_2\le\pi/2`$, let 16 divide $\mathsf{n}$, and put $\delta=36e^{-\mathsf{n}(\vartheta_2-\vartheta_1)}$. A unitary of $9\mathsf{n}/16+2$ turns preserves each plane of Rot. It flags a share of at least $1-\delta$ where $\vartheta\le\vartheta_1$, and of at most $\delta$ where $\vartheta\ge\vartheta_2$.

*Proof.* Multiply the window of Lemma 10 by Dir, the mean of the $k=\mathsf{n}/8+1$ terms $e^{2ij\vartheta}$ with $|j|\le\mathsf{n}/16$. The product has at most $9k$ coefficients $v_j$. Estimate the angle as in that lemma, on $\mathsf{n}'\ge 9k$ values, and do not undo the estimate. At a wrong value the window is at most $|\mathrm{Dir}|$, so by Parseval these values weigh at most $1/(k\lVert v\rVert^2)$. Finally, $9k\lVert v\rVert^2\ge e^{\mathsf{n}(\vartheta_2-\vartheta_1)}/4$. ∎

**Theorem S4.6 (the bound on the flat energy).** Assume (CK), (SY), (W) and the conditions above on the parameters, and let no label in $\Theta$ have a valid word. Let $\zeta,\zeta_1>0$, $`\bar{J}<2^{29}`$ and $`\mathsf{e}_1<\mathsf{e}_2`$, with $`\zeta_0=1-\mathsf{e}_2-\zeta_1-\zeta-2^{-9}>0`$. Let $`\delta<1`$ be as in Lemma S4.5 for $`\sin^2\vartheta_j=\mathsf{e}_j/\bar{\mathsf{x}}`$. Let $y\ge N_0^{+}=N_0(1+\mathsf{e}/\mathsf{l})$. As in Theorem Q, Amp has length $\mathsf{m}$ and gets $C\ge 1$ tries, with $\mathsf{b}=(4\mathsf{m}^2-1)/(3y)\le 1/4$, $\mathsf{b}'=\mathsf{b}(1-1.1\mathsf{b})$ and $`\mathsf{W}_0=1-(1-\mathsf{b}')^C`$. Then

```math
p_{\Theta}\le\frac{\mathbf{E}\Psi'}{\mathsf{e}}+\frac{p_h}{1-\delta},\qquad p_h=\frac{\mathrm{Hash}+C\mathsf{b}y\delta}{\zeta_0\mathsf{W}_0}.
```

The three clauses of Theorem Q carry over.

- If $h$ has no key, no mean is taken over drawn functions, and $`p_h<1`$, we may put $N_0^{+}p_h/y$ for $p_h$.
- If Val is always false, we may drop $Y_0$, the terms $[i=1]$, and (SY) with its condition on $|\mathbb{F}|$.
- If (W) fails on labels with $`\mathbf{E}\sum\langle\Pi_{\lambda}\rangle_Z\le N_0\delta_W`$, add $C\mathsf{b}y\delta_W$ to Hash. If the public string $G(pid)$ is treated as a key, as Section 2 allows, we may instead add the probability of a key for which (W) fails.

*Proof.* Follow Theorem Q, with the input $`N_0^{-1/2}\sum|\lambda\rangle\,\mathsf{j}\Pi_{\lambda}M_Z\varphi`$. Let $\varsigma$ be the weight that Cut flags. Lemmas S4.2 and S4.5 give $`N_{\Theta}\le\Psi'/\mathsf{e}+N_0^{+}\varsigma/(1-\delta)`$. Amp succeeds with a weight $\mathsf{W}$ between $`\mathsf{W}_0\min(1,y\varsigma)`$ and $C\mathsf{b}y\varsigma$. After it, the planes with energy above $`\mathsf{e}_2`$ weigh at most $\mathsf{W}\delta/\varsigma\le C\mathsf{b}y\delta$.

Measure $\lambda$ and Cut's register, and run Dephase with $\mathsf{h}\le 2^{-11}$ to return to $`\mathrm{im}\,\iota`$. Now (†) gives $\zeta_0\mathbf{E}\mathsf{W}\le\mathrm{Hash}+C\mathsf{b}y\delta$, so $\mathbf{E}\min(1,y\varsigma)\le p_h$. The clauses follow as in Theorem Q. For the last alternative, labels without (W) weigh at most 1, and arise only under keys for which (W) fails. ∎

**Two uses with one main term.** Corollary Q′ applies the bound a second time, to a narrower selection $\mathrm{Sel}\cdot\mathsf{N}'$ with $`N'_0`$ candidates, without paying $\Psi$ again. It holds here with the $`\mathsf{e}_j`$ and $\zeta_0$ of Theorem S4.6, unshifted, and with $`y\ge N'_0(1+\mathsf{e}/\mathsf{l})`$ in the second use. For that use, build $\mathcal{E}$ on the blocks $`\mathsf{N}'\Pi_{\mathsf{s},\mu}`$. In the proof of Lemma S4.2, take $\mathsf{N}'\chi$ and $\mathsf{N}'\psi_i$ with the same $\xi_i$.

**Time.** Counting the turns of Cut and Amp, and then those of Fill, we estimate

```math
T_2=2C\mathsf{m}\big((9\mathsf{n}/16+2)T_c+2T'\big)+\big(3.55\bar{J}^2\ell/\zeta+2^{12}(\bar{J}+2)\big)\sqrt{\bar{\mathsf{x}}}\,T_c.
```

The second stage of a collapsing game takes $`t_2<(1.25\sqrt{\mathsf{x}}+4)T_c`$ in Lemma 7, and $`12.7\bar{J}\ell\zeta^{-1}\sqrt{\bar{\mathsf{x}}}\,T_c`$ in Fill.

We [compute](../../code/quantum-proofs/quantum-ledger-reductions-options/readings/energy_compare.py) the slowdown $\log_2(T_2/T)$ of both reductions, tuned in the same way, on the base and middle sets of Section 8. Each row fixes the *main term*, the part of the bound that comes from round errors. We take $N_0=2^{38}$, the least $y$, and a $\delta$ that adds $2^{-20}$ to $p_h$. In parentheses is $\log_2$ of the factor by which $p_h$ multiplies Fill's collapsing gap.

| Set, and round error $\hat{\varepsilon}$ | Main term | Theorem Q | Theorem S4.6 |
|-|-|-:|-:|
| Base, $2^{-113.9}$ | $8.2q^2\hat{\varepsilon}$ | 87.9 (11.4) | 80.6 (14.2) |
| | $12q^2\hat{\varepsilon}$ | 87.0 (11.0) | 79.2 (13.9) |
| | $16q^2\hat{\varepsilon}$ | 86.5 (10.4) | 78.5 (13.5) |
| Middle, $2^{-130.5}$ | $8.2q^2\hat{\varepsilon}$ | 96.9 (11.1) | 89.0 (14.3) |
| | $12q^2\hat{\varepsilon}$ | 95.8 (10.8) | 87.5 (14.0) |
| | $16q^2\hat{\varepsilon}$ | 95.2 (10.7) | 87.0 (13.4) |

The flat energy saves about 8 bits of time, and puts about 3 more bits of weight on Fill's gap. Where that gap grows with the cube of the time, this is a good trade.

### On the clock

A turn still rewinds the whole run. The *clock* of Section S1, in [the supplement on the clock](quantum-ledger-reductions-segments.md), avoids that on a machine whose steps can be addressed. It holds the state as a *list*, a superposition over $\bar{\mathsf{v}}=\mathsf{v}+1$ moments of the run, called vertices, and a turn moves by only one segment of $`\mathsf{l}_c`$ steps. The two savings can be combined. We use the notation of Section S1, and assume its machine and all the conditions of Lemma S1.5.

**Parameters.** Choose a stiffness $`\mathsf{x}_i`$ for each round. Define $\gamma_i$ and $`\mathsf{G}_i`$ as before, with $`\mathsf{x}_i`$ for $\mathsf{x}$ and $2[i=1]$ for $[i=1]$. Put $`\pi_i=\gamma_i(\mathsf{G}_i+\mathsf{l})=(1+\mathsf{l})\gamma_i^2+2[i=1]`$, so that $`\bar{\varepsilon}=\max 2^{-b_i}\pi_i/\mathsf{x}_i`$. For an error $`0<\delta_c\le N`$ that we allow the clock, put

```math
\mathsf{x}=\frac{4.05\bar{\mathsf{v}}^2\Lambda_c(\pi)^2}{\delta_c},\qquad\mathsf{g}_i^2=\frac{\gamma_i}{\mathsf{x}},\qquad\tau_i=\frac{\mathsf{G}_i+\mathsf{l}}{\mathsf{x}},\qquad\delta_v=\frac{4.05\bar{\mathsf{v}}^2}{\mathsf{x}}.
```

Assume that $\mathsf{x}\ge 2^{40}$, $\tau_i\le 2^{-20}$ and $`7/\varkappa+4\sqrt{\delta_v}\le\mathsf{e}_0`$. The strength $`\mathsf{g}_{\mathsf{s}}`$ of Section S1 is $`\mathsf{x}_i/\mathsf{x}`$ in round $i$, and $`\mathsf{x}_1/\mathsf{x}`$ for the read's operator $\mathcal{X}'$.

**The energy.** Let $\mathcal{J}'\chi$ be the list with $`\sqrt{\bar{\mathsf{v}}}\,\chi`$ at the last vertex $\mathsf{v}$ and 0 elsewhere, so that $`\mathcal{J}^{*}\mathcal{J}'=1`$. Put $`S=\iota_c^{*}\mathcal{Y}`$ and $\hat{\chi}=\sqrt{2}\chi$. The read gets a component of its own, a list $\psi$. Thus $\mathcal{E}$ holds the $(\chi,\psi,v_1,\ldots,v_r)$ with $`\psi_{\mathsf{v}}=\iota\chi/\sqrt{\bar{\mathsf{v}}}`$ and, block by block, $`\iota_c^{*}v_i=\mathsf{g}_i\mathcal{J}'\hat{\chi}`$. The first term of $H$ becomes $\mathsf{x}\langle\psi|\mathcal{X}'|\psi\rangle=\mathsf{x}y_0^2$, and $\mathcal{Y}$ replaces $P_i$. Pen, Co and the boxes act on $\hat{\chi}$.

**Theorem S4.7 (the flat energy on the clock).** Lemmas S4.1–S4.5 and Theorem S4.6 hold for this energy, with Hash doubled and

```math
\sqrt{\mathbf{E}\Psi'}\le\sqrt{1.03\big(\Lambda^2\bar{\varepsilon}+\delta_c+2\bar{p}(\bar{\mathsf{v}}\mathsf{l}_c\Lambda_c(\gamma))^2+\text{games}\big)}+\sqrt{\delta_vN\sum\pi_i/3},
```

where "games" is the collapsing term of Lemma 7. If Val is always false, drop $\psi$ and the factor $\sqrt{2}$. For Corollary Q′, put 0.34 for $1/3$.

A turn now takes $`T_c=\mathsf{l}_c+T_0`$, where $T_0$ also covers copying $z_i,\mu$ and reading $\mathsf{o}$. So $`\sqrt{\mathsf{x}}\,T_c\le 2.03\Lambda_c(\pi)T/\sqrt{\delta_c}`$, and for fixed weights $\Lambda_c(\pi)$ grows only like the square root of the number of queries. In $T_2$ the term $2T'$ becomes $4T'$, and the games of Lemma 7 have $t_2=(1.25/\mathrm{arsinh}\sqrt{\tau_i}+1)T_c+4T$.

*Proof.* We go through what changes.

*A turn.* One tail, controlled by $(z_1,Z)$, writes Sel, the points and the body, and $\chi$ is stored at vertex $\mathsf{v}$. Away from $\mathsf{v}$, the constraints that define $\mathcal{E}$ test the register of $\iota_c$. At $\mathsf{v}$ they are controlled by the tail. All the $\mathcal{Y}$ share the same steps.

*Cover.* We may take $\lVert\Xi\rVert=1\ge\langle H\rangle$. Write $\psi=\mathcal{J}\iota\chi+\psi'$. Then $\lVert\psi'\rVert^2\le\delta_v/2$, as $`\lVert\psi_j-\psi_{\mathsf{v}}\rVert^2\le(\mathsf{v}-j)\sum\lVert\partial\rVert^2`$. So $\lVert\chi\rVert^2+\lVert\psi\rVert^2$ and $\lVert\hat{\chi}\rVert^2$ differ by at most $2\sqrt{\delta_v}$.

In round $i$, $\mathcal{J}'\hat{\chi}=S\xi+\varrho$ for $`\xi=\mathcal{Y}v_i/\mathsf{g}_i`$ and $`\varrho=\iota_c^{*}(1-\mathcal{Y})v_i/\mathsf{g}_i`$, and $\lVert\varrho\rVert\le 1$. Pair this with $\mathcal{J}D_i\hat{\chi}$, as in Lemma S1.3. That gives the earlier bound on $\langle D_i\rangle$, with $`\mathsf{x}_i\varepsilon_i`$ for $\mathsf{x}\varepsilon_i$. For the read, as in Lemma S1.4,

```math
\langle\chi|\mathrm{Tru}'\hat{\chi}\rangle=\langle\psi|\iota_{\Omega}\mathcal{J}'\hat{\chi}\rangle\le y_0\lVert\xi\rVert+\mathrm{Re}\langle\mathcal{J}\,\mathrm{Tru}'\chi+\iota_{\Omega}^{*}\psi'|\varrho\rangle.
```

Take $`\mathsf{s}_1`$ on $\hat{\chi}$, and $`y=\lVert\varrho\rVert+\sqrt{\mathsf{x}_1\varepsilon_1/\mathsf{x}}\,\lVert\xi\rVert`$. Then $`\mathsf{s}_1^2\le\mathsf{s}_1y+\sqrt{2}y_0\lVert\xi\rVert+3.5/\varkappa+\sqrt{\delta_v}`$, and so $`\mathsf{s}_1^2\le y^2+\mathsf{x}y_0^2+2\lVert\xi\rVert^2/\mathsf{x}+7/\varkappa+2\sqrt{\delta_v}`$. The term $`\mathsf{e}_0`$ pays for the constants.

*Start.* Now $`\mathsf{j}\chi\propto(\chi,\mathcal{J}\iota\chi,\mathsf{g}_i\iota_c\mathcal{J}'\hat{\chi})`$, which takes time $2T$ to prepare. On $\Theta$ we have $\mathcal{X}'\mathcal{J}\iota=0$, and both sides of Lemma S4.2 double. By (‡) of Section S1, $(\mathcal{J}'-\mathcal{J})\chi=S\xi$ for a $\xi$ on the hops with $\lVert\xi\rVert^2\le 4.05\bar{\mathsf{v}}^2(1-1/\bar{\mathsf{v}})\lVert\chi\rVert^2/3$. With $2\sqrt{\tau_i}\le 1/\bar{\mathsf{v}}$, this gives the second root in the theorem. Lemma S1.2, with the weights $\pi/\mathsf{x}$ and $\gamma$, and Test at $\tau_i$ give the first. In Corollary Q′, $\mathcal{J}'(1-\mathsf{N}')\chi$ also leaves through the end term, which raises $1/3$ to 0.34.

*Epochs.* Put $\sqrt{2}\mathsf{V}$ for $\mathsf{V}$. The identities and the constant 2.24 remain, and $\mathsf{x}'$ grows by 1. The penalty starts below $\zeta_1+2\sqrt{\delta_v}$, and the excess fits inside the $2^{-9}$ of $\zeta_0$. The games and Find see only $\chi$, which is half the weight, so Hash doubles. ∎

### Hits: finding some collisions sooner

Find pays for a collision of the truncated hash $`h_{\omega}`$ at the full time $T_2$. With pins, the only truncated value at stake is the note commitment $cm$, whose width costs bytes on chain. If the word itself shows the collision, a much faster program can find it without filling a table.

Call a valid word a *hit* if it gives a collision of $`h_{\omega}`$, and let the labels in $\Theta$ have only hits as valid words. Take first the nested reduction, with the letters of Section 4: $\iota$ and $Y$ belong to the read (Lemma 8), and $\tau$ is the threshold of its Test. The read $`E_{\lambda}`$ no longer vanishes on $\Theta$, so Theorem Q holds with $`\Psi+\sum_{\Theta}\langle E_{\lambda}\rangle_Z`$ for $\Psi$. By the proof of Lemma 8, $`E_{\lambda}\preceq 1-\Phi'\preceq\min(1,\iota^{*}Y\iota/\tau)`$.

The program *Peek* measures $\lambda$, applies the read's $\iota$ and then $\mathrm{Rot}^j$ for a random $`j<\mathsf{m}'`$, and measures the $`Y_{\Omega}`$ to learn a word. It takes time $3T'+4\mathsf{m}'T$. Apply Lemma 11(b) in each plane, with $\mathsf{b}\le 1/4$ and $y=1/\tau$ for the least such threshold. It shows that the new term has mean at most $`N_0\mathrm{Col}(h_{\omega})/\mathsf{b}'`$.

On the flat energy, hits add $`\mathsf{x}\sum_{\Theta}\lVert Y_0\iota_0\chi\rVert^2`$ to $\Psi'$, where $`\chi=\Pi_{\lambda}M_Z\varphi`$. Since $`p_{\Theta}\le 1`$, we may cap this term at $\mathsf{e}$. Run Peek without its turns and with $\lambda$ unmeasured, under an Amp of length $\mathsf{m}'$ that is flagged by a tested collision. This takes time $7\mathsf{m}'T'$. By Lemma 11(b) with $y=\mathsf{x}N_0/\mathsf{e}$ and $\mathsf{b}=(4\mathsf{m}'^2-1)/(3y)\le 1/4$, the bound of Theorem S4.6 gains $`\mathrm{Col}(h_{\omega})/\mathsf{b}'`$. On the clock, as in Lemma S1.4, the added term has $`\mathsf{x}_1/2`$ for $\mathsf{x}$ and joins the bound on $\mathbf{E}\Psi'$ after squaring. Peek itself uses no clock.

For the ledger with pins (Section 5), let the word also hold $ak$, $a$ and $v\Vert j$ for each of the $n$ inputs. These take 8, 4 and 1 lanes of 64 bits, beside the $4(3n+1)$ lanes of the seeds, which makes $25n+4$. They must be laid out and tied as the seeds are in Section S7, one lane to a polynomial, and the 54 lanes for two inputs fit in the 64 polynomials of one block of rows. The word now determines the hash call that makes each input's $cm$. It is a hit if $\lambda$ is sound and such a call has the output, but not the input, of the call by which the ledger's test Tie computes the first leaf of $Z$ with this $cm$. Let rule (r4) also ask that the call of $o$ be that one, which step (0) in the proof of Lemma 15 provides for its part (b).

The read then tests "Val or hit". The second use, by Corollary Q′, keeps the read and tests only "hit". It has its own Peek, at $`N'_0`$, and unless we use the flat energy its $\zeta_0$ is 0.03 less than that of Theorem Q. Without a hit, Lemmas 13 and 14 give collisions of the untruncated $h$, since only the calls for $cm$ met on a truncation. So $cm$ is charged to Peek in place of Find, and Section S3 gives the widths that result.

### Memory

A reduction that runs for time $T_2$ might seem to need as many cells. In fact $O(T')$ are enough for sequential queries, because each frame can be restricted to states that one run could have produced.

Call a cell *set* if it has left its starting state. We count simulated random functions as challenge cells. Let $\mathsf{c}$ bound the run's accesses to cells, so that $\mathsf{c}\le 4T$, or $4\mathsf{k}T$ on the machine of Section S1 with layers of $\mathsf{k}$ queries. At a site with challenge cell $`\mathsf{C}_z`$, the projector *Cap* says that at most $\mathsf{c}+T'$ other cells are set. Multiply $\bar{P}$ and $`Y_{\Omega}`$ by Cap in every frame, and in every mark of the clock.

The proofs survive. Each $\xi$ of Lemma 3 or Lemma S1.2 lies in the capped image, as $M_Z$ sets at most $T'$ more cells. Lemma 4 only gains, and the phases of the read act on $`\mathsf{C}_z`$ alone. Capped filters are not diagonal off $`\mathsf{C}_z`$, but the proofs do not use that.

Suppose that Sel, $\mathsf{N}'$ and the body read challenge cells only in a set fixed by $\lambda$, the parties' registers $\mathsf{A}$ and the name cells $\mathsf{D}$. This holds for the local test of Section 4, and for the test Ref of Section 5, which calls no oracle. Consider the space where at most $2\mathsf{c}+T'+1$ cells outside that set are set. It contains the start and the image of each capped projector, and is preserved by those tests and by the clock's hops. Circuits add $O(T')$ cells while they run.

So the quantum memory is $O(\mathsf{c}+T')$ cells, which is $O(T')$ for sequential queries, together with $Z$ and the table. This does not cover the reductions of Sections S5 and S11.

Cut also stores its window, a classical list of $\mathsf{n}$ numbers. [That is](../../code/quantum-proofs/quantum-ledger-reductions-options/readings/energy_compare.out) $2^{58}$ to $2^{68}$ numbers at the sizes tabulated after Theorem S4.6, and $2^{72}$ with the choices of Section S13. On the flat energy we can do without the list, for fewer than 15 times as many turns of Cut. Run $L=\lceil 1.07\ln(1/\delta)\rceil$ estimates as in the proof of Lemma S4.3, whose sine window needs no list, each with the least even $k$ that gives $`\mathsf{h}\le(\sqrt{\mathsf{e}_2}-\sqrt{\mathsf{e}_1})/5`$. Leave them unmeasured, and flag if most have $\sqrt{\mathsf{e}'}$ below $`(\sqrt{\mathsf{e}_1}+\sqrt{\mathsf{e}_2})/2`$. On an eigenvector of Rot they are independent, and each errs with probability at most $1/25$ by Markov's inequality. So the majority errs with probability below $0.392^L\le\delta$, which is the conclusion of Lemma S4.5.

### Advice

Amp has to prepare the attacker's initial state many times, which a single copy of quantum advice does not allow. We can do without Amp, at the price of a factor $N_0$ on the hash terms. This varies the nested reduction, so Hash, $\zeta_0$, $\delta$ and $`\mathsf{e}_1`$ are here those of Theorem Q, and $\bar{\gamma}$ is its bound on the norm of the energy.

Let the advice be independent of the cells and of any key of $h$. Skip Amp, and run Fill on the vector that Cut flags. Then $\zeta_0\mathbf{E}\varsigma\le\bar{\gamma}\delta^2+\mathrm{Hash}$, so for any $`\delta<1`$,

```math
\mathbf{E}N_{\Theta}\le\frac{\mathbf{E}\Psi}{\mathsf{e}_1}+\frac{N_0(\mathrm{Hash}+\bar{\gamma}\delta^2)}{\zeta_0(1-\delta)^2}.
```

In Theorem D, take $\mathsf{m}=1$. The terms Col and Clp now belong to programs that hold the advice. Such programs lie outside the model of Section 2, so the bound serves an $h$ with a key, under assumptions on programs with advice. With ideal values for the hash it adds nothing. These values count calls of $h$, and a fixed circuit can prepare advice that is independent of $h$ with no call. Theorem Q then applies to the attacker with that circuit in its code, and Amp can remove the factor $N_0$.

### Lean and code

[The main page's Lean development](../../lean/quantum-proofs/quantum-ledger-reductions/) proves Lemmas S4.1–S4.5 (`nest_cover`, `nest_start`, `nest_dephase`, `nest_epoch`, `nest_cut`) and Theorem S4.6 (`nest_theorem`, `nest_fixed`), apart from its alternative for keys without (W). It also proves the bound with hits (`nest_hits`) and Theorem S4.7 with Val false, in two parts (`clock_nest_F1`, `clock_nest_theorem`). From the sections below, it has Lemma S5.2, the rewinding step of Theorem S5.3, and Lemma S12.1 for classical queries at fixed times. These are inequalities for explicit operators, which take the proof system's properties as hypotheses and do not model time or memory. Where the hypotheses are shown to be met, it is by toy instances.

[The code folder](../../code/quantum-proofs/quantum-ledger-reductions-options/) also checks the lemmas of Sections S4, S5 and S11 numerically on small matrices.

## S5. Tags: all witnesses in one run

On the ledger with a searched key, the reduction spends about $2^{128}$ steps to find one key. Could it look the key up instead? It can read an oracle's queries from the cells, so it would be enough to make every prover ask the oracle about its key. But no circuit here may compute an oracle, and validators must not learn the key.

So we split the key into *shares*, one for each column of the wallet proof. The prover commits to the oracle's answer on each share, its *tag*. The last challenge picks a few of the opened columns, seven at our sizes. Their shares go on chain, and validators recompute their tags. The opened shares say nothing about the key, but with any two more they determine it. A prover that hopes to pass must ask for the tags of many shares, and so leaves the key in the oracle's cells.

In time $O(T)$, the reduction then either decrypts a valid witness for every transaction or points to the first for which it fails, and a single Fill refutes that one. We need no digest of the history, no read, no Cut and no factor of $N$ on the hash terms. The slowdown is polynomial in the numbers of superposed and classical queries, $\ell$ and $1/\zeta$, where $\zeta$ is the error of Fill. Notes, addresses and signing devices stay as they are, and a payment takes 112 more bytes on chain. What this buys is a simpler reduction, on a machine whose steps need not be addressable. It buys no bits: at the values for a random function, the bound reaches 1/2 at $2^{55.0}$ queries on the base set, where the clock takes both other ledgers to $2^{55.2}$.

[Ganesh et al.](https://eprint.iacr.org/2022/1618) likewise force oracle queries on the values of a committed polynomial, to extract classically from succinct proofs. [Rotem and Tessaro](https://eprint.iacr.org/2024/1724) give transforms for multi-round protocols that extract without rewinding, one of them against quantum attackers.

### The changes

We use the notation of Section 6 of [the flat ledger's theorems](../systems/flat-ledger-theorems.md). Its wallet proof commits to polynomials over $`\mathbb{F}_{2^{16}}`$ and opens $t=\ell'$ columns, one in each of $t$ equal *strata*. The letters $R,y,i,j,\delta$ and $\mathsf{a},\mathsf{b},\mathsf{e},\mathsf{g},\mathsf{p},\mathsf{q},\mathsf{w}$ are local. Let $R$ shares go on chain, and let $\mathsf{a}$ unopened shares give the key, where $\mathsf{a}$ is 2 or 1. We need $256t\le\ell\le 2^{16}$ and $R+\mathsf{a}\le 15$. We also need $\mu t'=t$, which says that a polynomial's random mask fills exactly its $t$ lowest coefficients.

- *The encrypted witness* is that of the searched key, added to the relation as *clause 6*. The proof body carries a ciphertext $ce$ under the sender's key $ke$, and a check value $tg$ hashed from $ke$.
- *Shares.* The proof commits to 8 more polynomials (16 if $\mathsf{a}=1$), all of whose components belong to the witness, and its combinations $\alpha$ and $R_i$ cover them. Constraints say that entry $t'$ of the phases below $\mathsf{a}$ copies $ke$, and that the other entries outside the mask are 0. For $\mathsf{a}=2$, at the degree bound $k=13{,}312$ and $t=128$, that makes $8\cdot 16\cdot(k-t)-256$, or 1.7 million, zero bits. The degrees are then below $t+\mathsf{a}$, and the top $\mathsf{a}$ coefficients give $ke$. The share $sh_j$ lists the values at column $j$.
- *Tags.* Let $G''$ be a role of $G$ with 32-bit answers, and put $\mathsf{p}=2^{-32}$. Leaf $j$ also holds $Y_j=G''(pid,lb,j,sh_j)$. Here $pid$ identifies the ledger, and $lb$ identifies the transaction. A note has one nullifier for each *epoch* of the chain's life, and a transaction's *anchor*, the recent state that it cites, fixes an epoch index. We let $lb$ be that index with the one or two nullifiers shown for the first input. Two accepted transactions differ in $lb$, since the earlier publishes one of these nullifiers and the later is tested against it.
- *The last challenge* $\rho_r$ names the opened set $\mathsf{O}$ and a uniform $R$-subset $\mathsf{R}$ of it, which is drawn by rejection in up to four tries, each on 128 bits of its own. Like the rest of the challenge, these bits are apart from the grinding bits. The stub gains $sh_j$ for $j\in\mathsf{R}$, but no challenge of the wallet proof depends on these bytes. The validator asks for their tags when it derives the challenges, and lists shares and tags in the transaction's *record*, its public input to the block proof. Check, the block proof's test of a proof body, equates both with those in the opened leaves.

These rules, and the rule (Pl) of Section 3 for block proofs, hold from block 0 and through every upgrade. A type's digest ty covers $\mathsf{a}$, $R$, $G''$ and the layout.

### Reading the keys

The reading now looks up only ty and the digests in the statement, so $\Gamma=1$ in Lemma 3. The cells of $G''$ lie in the parties' space $\mathsf{A}$, in the basis of values. They start in the uniform state $|+\rangle$, act only as controls, and get $q''\le T$ queries. We add two steps to the end of the run.

The first, *Rb*, is controlled by the register *out*, which holds the chain. It Fourier transforms every cell of $G''$ except those of the shares on chain. From here on a basis state includes the resulting string $\mathsf{b}$. An *entry* is a transformed cell that is nonzero in $\mathsf{b}$, and so has been asked. The state $\varphi$ has at most $q''$ entries.

Suppose that $\mathsf{g}$ entries carry a transaction's $lb$. Any $\mathsf{a}$ of them, at distinct columns outside $\mathsf{O}$, fix a key together with the opened shares. Call that key *marked* if it gives $tg$. The second step, *Wr*, searches for a marked key for each transaction and writes it on ancillas, keeping its garbage. It is controlled by $\mathsf{b}$, but by no challenge cell of a wallet proof. A transaction is *good* if its written key gives $tg$ and is valid in the sense of Lemma 16, where the history below its anchor is taken from *out*.

The projector $\Pi$ of Section 3 says that the cells agree with the chain and give every transaction a passing proof body. Theorem S, applied before the two steps, bounds its failure on an accepted chain by $\kappa$. Both steps commute with $\Pi$, $`\mathsf{X}_z`$, $M_Z$ and the flags, and with operators on the wallet proofs' challenge cells, so Lemmas 3 and 4 hold after them.

With $\mathsf{a}=1$ a share must be as long as the key. Taking $\mathsf{a}=2$ halves it to 16 bytes but squares the number of candidates, and Grover's search takes the square root again.

**Lemma S5.1 (search).** Wr needs the reader Bd of proof bodies and $28q''$ hash calls, or $q''$ if $\mathsf{a}=1$. It idles if there are more than $q''$ entries, more than $N$ transactions or a repeated $lb$. Otherwise, if a transaction has at most one marked key, $\mathrm{Wr}|\mathsf{b},0\rangle$ holds that key, or none if there is none, up to an amplitude $\delta\le 2^{-200}$.

*Proof.* For $\mathsf{a}=1$, try each entry. For $\mathsf{a}=2$, a key fixes one share in each column, so if $i$ entries fit it, then $\binom{i}{2}$ pairs are marked. Reduce each entry once by the opened shares, and pad the number of pairs to a power of two $`y<\mathsf{g}^2`$. We do not know $i$, so we run an exact search for each $i$ from 2 to $\min(\mathsf{g},\ell)$. It lowers the angle given by $\sin^2\vartheta=\binom{i}{2}/y$ to one with $(2j+1)\vartheta'=\pi/2$, from a table with 300 bits of precision. It turns $j\le\pi/(4\vartheta)+\frac{1}{2}$ times, and copies a marked key if none is written yet. The true $i$ finds the key. A turn takes two calls, and $`\pi/(4\vartheta)<\pi\mathsf{g}/\sqrt{8(i^2-i)}`$ with $`\sum(i^2-i)^{-1/2}<11.2`$, so the first part of $j$ costs at most $25\mathsf{g}$ calls in all. The half turn and the test before copying add three calls for each $i$. That makes $28\mathsf{g}$, and the $\mathsf{g}$ sum to at most $q''$, since the transactions differ in $lb$. ∎

### Hiding the key takes luck

How well can a prover do without leaving its key behind? Classically, it can ask for the tags of just $R+\mathsf{a}-1$ true shares, and hope that $\mathsf{R}$ falls among them. Each of these $\binom{R+\mathsf{a}-1}{R}$ subsets is picked with probability at most $\mathsf{q}$, where $1/\mathsf{q}=\binom{t}{R}(\ell/t)^R$. A quantum prover can also undo its queries after seeing the challenge $\rho$, which the operators $`X_{\rho}`$ below allow. That gains almost nothing.

**Lemma S5.2 (passing on few tags is a bad challenge).** Fix a cell $`\mathsf{T}_j`$ and a string $Y_j$ for each column. Let $`M_{\mathsf{R}}`$ project on "$`\mathsf{T}_j=Y_j`$ for all $j\in\mathsf{R}$", and $`\mathsf{N}_{\mathsf{O}}`$ on "fewer than $\mathsf{a}$ of the cells outside $\mathsf{O}$ are not $|+\rangle$". For any $\psi$, and any contractions $`X_{\rho}`$ that are diagonal in these cells and may depend on the whole challenge,

```math
\mathbf{E}_{\rho}\lVert\mathsf{N}_{\mathsf{O}}M_{\mathsf{R}}X_{\rho}\psi\rVert^2\le\mathsf{e}\lVert\psi\rVert^2,\qquad\mathsf{e}=1.003\binom{R+\mathsf{a}-1}{R}\mathsf{q}.
```

*Proof.* Call $j$ a *match* if $`\mathsf{T}_j=Y_j`$. Many matches help to pass, but are hard to reconcile with cells in the state $|+\rangle$. To play these against each other, let $I$ count the matches outside $\mathsf{O}$, and put $\mathsf{w}=16^{\max(I-\mathsf{a}+1,0)}$. As $\mathsf{w}$ and $`M_{\mathsf{R}}`$ commute with $`X_{\rho}`$, each term is at most $`\lVert\mathsf{N}_{\mathsf{O}}\mathsf{w}\mathsf{N}_{\mathsf{O}}\rVert\cdot\langle\psi|M_{\mathsf{R}}/\mathsf{w}|\psi\rangle`$.

For the second factor, take a basis state with $R+i$ matches, and fix $\mathsf{R}$ among them. If $i\ge\mathsf{a}-1$, then $1/\mathsf{w}$ is at most the sum, over the choices of $\mathsf{a}-1$ exempt matches, of $\prod 16^{-[j\notin\mathsf{O}]}$ over the rest. Put $y=1/16+t/\ell$. Each product has mean at most $y^{i-\mathsf{a}+1}$, by independence between strata and the binomial theorem within one. So the factor has mean at most $\mathsf{q}\binom{R+i}{R}\binom{i}{\mathsf{a}-1}y^{i-\mathsf{a}+1}$. Successive ratios of this are at most $(R+\mathsf{a})y\le 1$, so it is largest at $i=\mathsf{a}-1$, and smaller $i$ give less.

For the first factor, $`\mathsf{w}\le 1+\sum_{i\ge\mathsf{a}}16^{i-\mathsf{a}+1}\binom{I}{i}`$. Here $`\binom{I}{i}=\sum L_{\mathsf{J}}^{*}L_{\mathsf{J}}`$ over the sets $\mathsf{J}$ of $i$ unopened columns, with $`L_{\mathsf{J}}=\bigotimes_{j\in\mathsf{J}}\langle Y_j|`$. Expand each $\langle Y_j|=\sqrt{\mathsf{p}}\langle+|+\langle y'|$, where $y'$ is orthogonal to $|+\rangle$. On a unit vector $`\chi=\mathsf{N}_{\mathsf{O}}\chi`$, only the terms with $y'$ on $`k<\mathsf{a}`$ cells survive. Such a term has norm at most $\mathsf{p}^{(i-k)/2}$ times that of $\chi$ projected on "not $|+\rangle$ in those cells", and these projectors sum to at most $\binom{\mathsf{a}-1}{k}$. So

```math
\sum_{\mathsf{J}}\lVert L_{\mathsf{J}}\chi\rVert^2\le\mathsf{a}\sum_k\binom{i}{k}\binom{\mathsf{a}-1}{k}\frac{(\ell\mathsf{p})^{i-k}}{(i-k)!}\le 10(\ell\mathsf{p})^{i-\mathsf{a}+1}.
```

Since $16\ell\mathsf{p}\le 2^{-12}$, the first factor is below 1.003. ∎

This lets us enlarge the bad set of the last round. Put $`S^{\circ}=\sum_{\rho}[\mathsf{C}_z\text{ gives }\rho]\,\mathsf{N}_{\mathsf{O}}M_{\mathsf{R}}`$, which is 0 where the draw of $\rho$ fails. From any frame, the rest of the run is $\mathrm{Wr}\cdot\mathrm{Rb}\cdot X$, where Wr keeps $\mathsf{b}$ and $X$ is diagonal in $`\mathsf{C}_z`$ and the $`\mathsf{T}_j`$. The projector $\bar{P}$ fixes the grinding bits and leaves $\rho$ uniform, so $\lVert S^{\circ}X\bar{P}\rVert^2\le\mathsf{e}$. Hence Lemma 4 holds at a site of round $r$, with $\varepsilon+\mathsf{e}$, for any diagonal projector below $`\Pi_{\mathsf{s}}`$ whose basis states are in Bad or have $`\mathrm{Rb}^{*}\mathsf{b}\in\mathrm{im}\,S^{\circ}`$.

**Theorem S5.3 (all witnesses in one run).** Take the hypotheses of Theorem A2, with the changes above and no digest of the history. Add $\mathsf{e}$ to $\varepsilon_r$, except in the definition of $`\mathrm{Bad}_r`$. Take $\gamma_i$ as in Theorem D, $\bar{\gamma}=\sum\gamma_i$, and $\zeta$ and $\bar{J}$ as in (E3). Let $T$ cover Wr and the tests of validity. The probability that a chain of at most $N$ transactions is accepted, while $\Pi$ fails or some transaction is not good, is at most

```math
\varepsilon_T=\kappa+1.03(\Lambda^2\bar{\varepsilon}+\bar{\gamma}\varepsilon_Z)+\zeta+\bar{\gamma}\big(\mathrm{Clp}(h_d)+(r-1)\mathrm{Clp}(h)\big)+\frac{\bar{J}\bar{\ell}}{2}\mathrm{Clp}(h)+4\,\mathrm{Col}(h)+\delta+2N\delta^2.
```

*Proof.* Let Sel ask for $\Pi M_Z$, with trees recomputed from *out*, for logged challenges and tags that equal their cells, and for at most $q''$ entries. Let it also say that the selected transaction, with first point $z_1$, is the first that is not good. Our probability is at most $\kappa$ plus the weight of Sel. The state itself names $z_1$, so Lemma 7 bounds $`\sum\gamma\Phi_{\lambda,i}`$ with $N_0=1$. By Cons (Lemma 2), the label fixes $lb$.

*The energy.* The projector $`X_0=1-\mathrm{Wr}|0\rangle\langle 0|\mathrm{Wr}^{*}`$ detects ancillas that are not as Wr left them. We add $`\Pi_{\lambda}X_0\Pi_{\lambda}`$ to the filters. Given $\mathsf{b}$, its mean is $`\sum p_{\lambda}(1-p_{\lambda})`$ for $`p_{\lambda}=\lVert\Pi_{\lambda}\mathrm{Wr}|\mathsf{b},0\rangle\rVert^2`$. By Lemma S5.1 this is nearly 0 unless a transaction has two marked keys. Those collide, and ten uses of Lemma 11(a) find them with probability 1/2. So the new term has mean at most $`2\,\mathrm{Col}(h)+2N\delta^2`$. Measure $\lambda$ and run Fill.

*The cover.* At most one tuple $`\varphi^{*}`$ of polynomials fits $A$ columns of the table, where $A$ is the decoder's threshold. If there is one, let $`sh_j^{*}`$ be its shares, let $`\mathsf{T}_j`$ be the cell $`(lb,j,sh_j^{*})`$, and take $Y_j$ from the table. To the bad event $D_r$ of Lemma 9, add the states whose shares on chain are the $`sh_j^{*}`$, whose tags on $\mathsf{R}$ are the $Y_j$, and in which fewer than $\mathsf{a}$ of the $`\mathsf{T}_j`$ outside $\mathsf{O}$ are entries. As transactions differ in $lb$, these states have $`\mathrm{Rb}^{*}\mathsf{b}\in\mathrm{im}\,S^{\circ}`$.

Now take a basis state outside all $D_i$ that opens only filled columns. Its chains give a collision or agree with the table. If they agree, $`\varphi^{*}`$ is decoded and is a witness, with some key $`ke^{*}`$. As $\alpha$ is not bad, the opened columns fit $`\varphi^{*}`$. So the opened shares are the $`sh_j^{*}`$, and $\mathsf{a}$ entries mark $`ke^{*}`$. Any other key that gives $tg$, marked or written, is a collision. If $`ke^{*}`$ was written, it is not valid, and Lemma 16 gives a collision. Otherwise Wr has missed the only marked key. The projector $Y$ on such states has $\lVert Y+1-X_0\rVert\le 1+\delta$, so $Y\preceq X_0+\delta$. Apply (E3) with $\bar{\gamma}+1$. ∎

### What it gives and costs

If every transaction is good, then by Lemma 16(b) all have witnesses in one run, with $G$ unprogrammed. So the classical comparison of witnesses applies (steps (i)–(iv) in Section 4 of the flat ledger's theorems). The attacker inflates the supply (*Sup*), spends twice (*Dbl*) or alters an approved payment (*Dev*) with probability at most $`\varepsilon_T+\mathrm{Col}_{8\omega}+\mathrm{Col}_{254}`$. Here $`\mathrm{Col}_j`$ is the probability that this one run shows a collision on $j$ bits.

Lost outputs, theft and freezing add the term $\varepsilon_u$ of Theorem A1. That theorem's conditions on upgrades and pruning apply to all six events, and freezing also needs those on block proving and timestamps. Its event *Stop*, that honest proving fails, now includes a failed draw of $\mathsf{R}$, which has probability at most $(\binom{t}{R}2^{-128})^4$, below $2^{-340}$ at our sizes.

The arguments for the flat ledger's classical Theorems A and L carry over, and so does that for its privacy theorem, Theorem B. There the opened shares are uniform by the proof's zero knowledge, (Z1), while $G''$ is never programmed and $ke$ joins the first layer of hop (4). Three things are open: privacy against quantum attackers (Theorems B1 and B2), tags on the seven-round wallet proof of Section S14, and validators that join late and are served fresh proofs of old blocks.

On the base set we take $\mathsf{a}=2$ and $R=7$, so that $\mathsf{e}=2^{-96.5}$ beside $\varepsilon_r=2^{-93.9}$. The seven shares take 112 bytes. At 910 payments per block and without memos, we [compute](../../code/quantum-proofs/quantum-ledger-reductions-options/readings/tag_bytes.py) 1,020 on-chain bytes per payment against 908, and a proof body of 713 kB against 710. The shares also need care. Whoever has a proof body and learns one unopened share has 128 bits of $ke$ left to guess, and with two can decrypt the witness. A malicious prover, or a malicious *host*, the computer that drives the device, can publish 112 bytes of its choice. And no grinding covers the shares on chain, so relays must leave them out when they announce a transaction.

To value the bound, we put in ideal values for the hash terms, as Section S3 of [the supplement on the clock](quantum-ledger-reductions-segments.md) does for the other two ledgers. [The table](../../code/quantum-proofs/quantum-ledger-reductions-options/readings/tag_levels.py) gives the $\log_2q$ at which the bound on Sup, Dbl and Dev reaches 1/2 and $2^{-10}$, on the base set. It uses *hash bound Y*, our bound for a random function, with the figure under the more cautious *hash bound R* in parentheses. The two loads are that section's full chain and its forty-year setting.

| Ledger and rewinding | $N=2^{38}$: 1/2 | $2^{-10}$ | $N=2^{34}$: 1/2 | $2^{-10}$ |
|-|-|-|-|-|
| Tags | 55.0 (54.7) | 42.0 (35.3) | 55.1 (55.1) | 50.3 (46.0) |
| Pins, Section 4 | 51.0 (48.1) | 43.5 (38.0) | 54.2 (53.7) | 47.6 (44.3) |
| Searched key, Section 4 | 55.2 (48.8) | 50.6 (38.3) | 55.2 (54.7) | 50.7 (45.0) |
| Pins, clock | 55.2 (55.2) | 50.6 (50.6) | 55.2 (55.2) | 50.6 (50.6) |
| Searched key, clock | 55.2 (55.2) | 50.7 (50.6) | 55.2 (55.2) | 50.7 (50.7) |

At 1/2 the round errors set a limit of 55.1 with tags and 55.2 without. Tags come close to it on both hash bounds, and the searched key reaches it on Y. On a machine whose steps can be addressed, the clock reaches it on both ledgers and both bounds, with no more bytes. Small bounds are harder to reach with tags, because $\zeta$ is a term of the bound and Fill's time grows like $1/\zeta$. Cut and Amp avoid this on the other ledgers, and whether Theorem Q extends to the energy for tags is open.

## S10. Two extractors on one chain

The flat ledger's classical proof gets witnesses by replaying a logged run, with the extractor of [the ledger theorem with no oracle in any circuit](../systems/ledger-theorem-no-oracle.md). Theorem A2 gets them by searching for a key, and needs the encrypted witness of clause 6 in every type. That clause leaves notes, addresses and devices as they are, so one chain can hold transactions with and without it. Do the two extractors compose?

They do in one arrangement. We split the chain at a fixed height, replay for the transactions below it, and search for those above. For inflation, double spending and altered payments (Sup, Dbl and Dev), the two bounds add, with one new hash term for collisions that span both parts.

Each technique brings a restriction. Replay needs a classical log, so the attacker must be classical until the lower blocks are final. The quantum proof needs cells that nobody has touched, so the upper rules prefix their oracle calls with a fresh random string.

### The setting

**Two rule sets.** The *lower* rules are those of [the flat ledger](../systems/flat-ledger-theorems.md), without clause 6. The *upper* rules begin with a *branch*, or upgrade, at height $t_0$, after which no lower transaction is mined. The branch sets clause 6, the rule (Pl), the upper types and the history digest $zid$. For clause 6, we assume that the call st with number 1 is unused and fits the format that $pid$ fixes. The branch meets Lemma B(a) of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md), so it keeps the timing. By the remark there, it may add clauses, validators' tests and *ports*, a wallet proof's public values that stay off chain. The exceptions are that $zid$ enters statements, headers and state, and that hosts derive their randomness differently.

**History.** The branch names a height $t_1$, at least an anchor's life below $t_0$, whose *epoch tree*, the sorted tree of the nullifiers published in its epoch, validators still hold. The two hash chains under $zid$ (Section 6) start there from $pid$, one at the next leaf and the other at the epoch of $t_1$. The second is empty for a statement $x$ whose epoch index $e$ is at most that epoch. The reading takes older data from the outcome of stage 0, defined below. These are the leaves before the start, and the earlier epoch trees below $e$, or no trees if $x$ is malformed.

**The string.** A 32-byte string, behind a tag of its own, heads every call that is a cell: ty, digests of parts of $x$, points, tables, block proofs and both chains. Types of further branches keep the string and clause 6. The string needs a trusted setup, which the flat ledger otherwise does without.

**(Ξ)** The string is drawn once, uniformly and independently of the oracles and all else. It is hidden until it, or anything that depends on it or on an oracle answer under it, first leaves the authors of the types. The time of that release depends on neither.

**Stages.** *Stage 0* ends with the release. *Stage 1* ends when block $t_0-1$ lies below the undo depth of one validator, named in advance, and the lower transactions are those on its chain at that time. *Stage 2* is the rest. Stages 0 and 1 are classical programs, in their use of $h$ too, and stage 2 is quantum. The *outcome* of stage 0 is its classical record: all its randomness, the string included, the answers to its queries and the parties' final states. It leaves out the authors' *late steps*: their calls under the string, and every step of theirs that depends on an answer to one. The run copies the randomness and the oracle answers of stage 1 to a log in which all later steps are diagonal, which does not change the distribution of the output. Let *Fin* be the event that the chain being judged keeps these lower blocks, and that block $t_1-1$ was already that deep when stage 0 ended.

The two proofs overlap in stage 1. Stages 0 and 1, with the reader of the lower block proofs, are the *main line* that the classical extractor replays, with work $`T'_0`$ and $Q_0$ queries. Stages 1 and 2 are the run of the quantum proof, and $T'$ covers that reader too. Honest work counts in both. Section 2 allows a *drawn key*, a classical string that is chosen before the run and over which the bounds average. There it is an optional key of $h$, unrelated to the senders' keys $ke$. We will use it to hand the outcome of stage 0 to the quantum proof.

**Theorem S10.1 (two extractors).** Let $t_0$, $t_1$ and the upper types, apart from the string, be fixed at genesis, and let validators not prune. Assume (Ξ), the hypotheses of Theorem A2 for upper types, and those of the flat ledger's Theorem A for lower types and blocks. Assume the work factors of its Theorem C, with bound $\varepsilon_C$, for the main line. Let $\delta_R>0$ and $1\le j\le N$, and put $R=\max(\ell+1)2^{-b_1}Q_0/\delta_R$ over the lower types. For an attacker staged as above, Fin occurs together with Sup, Dbl or Dev with probability at most

```math
\varepsilon_C(T'_0,Q_0)+Q_0p_0+\delta_R+(N/j)\,\mathrm{Col}^{\times}
```

plus the bound of Theorem A2 for the run, in its variant with a mean over a drawn key. Each program of that bound takes $`T'_0`$ longer, and also tables the main line's *clear* calls of $h$, those seen without extraction. Here $p_0=2^{-256}$, and $\mathrm{Col}^{\times}$ is $`\mathrm{Col}(h_{\omega})`$ for a program of $`T'_0+T'+jt_K`$ steps followed by $`RT'_0`$ classical steps, where $t_K$ is the time of one search for a sender's key (Section 6).

*Proof.* The late steps read only the outcome of stage 0 and each other's results. By (Ξ), no other step of stage 0 depends on them, and neither does the time of the release. So we move them to the start of the run, where their work and queries count. The main line makes the same steps and queries in another order. Except with probability $Q_0p_0$, stage 0 then asks nothing under the string. The programs of Section 2 take no initial state, but they do take a drawn key, and we let it be the outcome of stage 0 together with $G(pid)$. Each program draws this outcome once and only reads it, sending writes to an overlay. The proofs use only that the start can be prepared and tested given the drawn key.

All cells now start fresh, and the oracles at all points that the string does not head, lower tags among them, are simulated in $\mathsf{A}$, with the answers that the drawn key holds. The epoch trees before the start of the chains are complete below $t_1$, so the drawn key and $x$ fix that part of $Z$, and on Fin it is the chain's own. So Theorems S and D and Lemma 11 hold, for each drawn key, for the blocks from $t_0$ on.

The drawn key holds stage 0 and the log holds stage 1, so measuring $\varphi$ gives a main line in its true joint distribution with the output. We apply the proof of Theorem 2 of the ledger theorem with no oracle. Except with probability $\varepsilon_C$, its extractor gives witnesses for all lower transactions, and no two distinct calls, in these or clear in the main line, agree on $\omega$ bytes. By Markov's inequality it needs more than $R$ replays with probability at most $\delta_R$.

Outside the events that Theorem A2 pays for by $\kappa$, $`p_{\Theta}`$ and its finder of two keys $ke$ with one check value, all transactions now have witnesses. Lemma 17 holds for Sup, Dbl and Dev, since its steps for these events read only what Lemma B(a) keeps, and neither $zid$ nor the hosts' randomness. Apart from the short collisions in $`\mathrm{Col}_{254}`$, it gives a colliding pair of calls. If the pair involves no lower witness, Theorem A2's term Lev pays for it. Otherwise it joins a lower witness to an upper one or to a clear call of stage 2. To find it, run all three stages and the readers, measure, search for the senders' keys at a uniform set of $j$ of the $N$ positions, extract for $R$ replays, and compare. ∎

To value $\mathrm{Col}^{\times}$, it pays to count its last steps as classical. Take $N=2^{38}$, the base set, the allowances $`T'_0=2^{70}`$ and $Q_0=2^{60.5}$ for honest work alone, and $T'$ far below $2^{128}$. Charge a superposed step eight calls, as Section 8 does, and a classical step one. At the base set's $\omega=57$, hash bound Y on all calls then [values](../../code/quantum-proofs/quantum-ledger-reductions-options/readings/two_extractors.py) $`\delta_R+(N/j)\,\mathrm{Col}^{\times}`$ above $2^{-8.5}$ for every $j$ and $\delta_R$. Instead, for a random function, let $t$ superposed calls come first and $c$ classical ones after them, the colliding pair among these. At most $t$ cells are filled in the first part, so the proof of Lemma S12.1 holds with $\delta^2=8tp$ and $\delta'^2=2c(t+c)p$, for $p=2^{-8\omega}$. It bounds a collision by $(144t^3+36c(t+c))p$. Put $j=1$ and $\delta_R=2^{-10}$, so that $t$ is about $8t_K=2^{131.7}$ and $`c=RT'_0=2^{137.5}`$. Then $`N\,\mathrm{Col}^{\times}`$ is $2^{-15.9}$ for 57 bytes and $2^{-39.9}$ for 60. For 57 bytes it stays below $2^{-10}$ up to about $`T'_0=Q_0=2^{97}`$.

Fin is needed because a lower type proved in stage 2 has no encrypted witness and no replay, so neither extractor can read it. Section S15 of [the supplement on set W](quantum-ledger-reductions-set.md) sketches the theorem's use with that set, outside Theorem E and its figures. The note commitment must then have its 60 bytes from genesis. A branch chosen during the game is open, and so are validators that join late, and theft, lost outputs, freezing and privacy across the branch. So is the same composition for pins, since notes made under lower types carry none.

## S11. A device that proves

Section S5 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md) has a variant in which the *device*, which holds the seed and approves payments, makes no signatures. An account has a 128-byte secret $sk$ and a 64-byte *approval word* $aw=h^{\mathsf{aw}}(sk)$. The wallet proof for a transaction with id $m$ outputs a blinded word $rk=h^{\mathsf{ap}}(k,aw)$, and the device adds an *approval proof* that it knows such $sk$ and $k$. The classical argument simulates these proofs by programming the oracle. Can we bound theft by a quantum attacker without programming anything?

The reduction can simply keep $sk$, run the device honestly, and extract a secret from the thief's proof. On average at least $2^{512}$ secrets share an approval word. If the honest proofs hide which of them the device used, the extracted secret is almost surely another, and the two collide. The hiding must hold for the fixed function $h$, and against a reduction that runs for time $T_2$, so we make it statistical. We mask each leaf as in the [Halevi–Micali](https://doi.org/10.1007/3-540-68697-5_16) commitment (Definition 19 of [Unruh](https://eprint.iacr.org/2015/361)), with one matrix for all approvals. Theorems A1 and A2 then hold with one more rewinding in place of their term for forged signatures.

In related work, [Unruh](https://eprint.iacr.org/2016/508) builds collapse-binding commitments without random oracles, and [Fischlin, Harasser and Janson](https://eprint.iacr.org/2020/271) prove signatures from sequential OR-proofs classically secure without programming. [Beckmann and Majenz](https://eprint.iacr.org/2026/293) bound the effect of changing the distribution of a quantum oracle's answers, as we do in Lemma S11.1(c).

### The changes

The letters $r,x,y,d,D,P,V,X,\mu,\pi,\mathsf{n},\mathcal{K}$ are local.

- *Masked leaves.* A column has the digest $y=h(\text{column})$ and the leaf $h(r\Vert y\oplus\mathsf{M}'r\oplus\mathsf{n})$, tagged with its index, so each chain gains a link. Here $r$ is 128 bytes of the prover's random tape. The $8\times 16$ Toeplitz matrix $\mathsf{M}'$ over $\mathrm{GF}(2^{64})$ and the vector $\mathsf{n}$ are a challenge cell $G(\mathrm{tag},pid)$, like the matrix for pins. The reading puts them into $Z$, with $\Gamma=1$.
- *Randomness.* The blinding key is $k=G(hk,\mathsf{ap},m)$, where $hk$ is the account's key for hosts. The device derives $hk$ from its seed, through the view root, and never takes it from a request. The tape is one long answer $G(\text{seed},pid,\text{account},x,j)$, with no short key between. Its input does not hold $k$, so two keys $k$ for one $m$ would put one tape under two sets of challenges, which reveals $sk$. The statement $x=(\mathrm{ty},m)$ stands unhashed in the points. The triple $j$ consists of a type number, the whole digest of a listed deterministic build, and a free string $fr'$. There are at most $2^{64}$ triples, so $fr'$ has under 8 bytes. If no input is real, the tape is under $hk$, and $m$ fixes a throwaway $sk$.
- *The device* itself computes $\mathsf{M}',\mathsf{n},k,rk$ and the least nonces, and shows no $y$ or $r$ of an unopened column. Only masked types, listed before $\mathsf{M}'$ is drawn, read $sk$.

**Theft becomes forgery.** The opening $o$ of a spent note and the proof body determine the blinding key $`k^{*}`$ that a witness must use, because clause 5 keeps its ports $wr_i$, which encrypt $k$ under the keys of each real input. The opening holds $kd$, a hash of $aw$ and of the *upgrade word* $uw$, a field reserved for a later change of signature scheme.

With pins, the run accuses a transaction by writing a *charge*, which holds $o$ and, as its last two fields, the account's $aw^{\circ}$ and $uw^{\circ}$. Rules (r1)–(r4) of Section 5 are the ways in which a charge can refute the transaction. Rule (r4) now says that $kd(o)$ is made from those two fields, and that $`rk\ne h^{\mathsf{ap}}(k^{*},aw^{\circ})`$. Lemma 14 still holds. With the searched key, the short witness holds $aw$ in place of the signature key $vk$, collisions under kd and ap count as X1 in Lemma 17, and step (ii) in the proof of the flat ledger's Theorem A stands for (r3).

On either ledger, theft or freezing then gives a failure of honest proving (Stop) or a forgery, *Forge′*. This event says that $`rk=h^{\mathsf{ap}}(k^{*},aw)`$ for an account whose seed is unrevealed, that no other account has this $aw$, and that no account at all logged $m$. We may say "no account at all" because the first log entry with $m$ would list this note as the input, $c_i=c(o)$, and so would have this $kd$ and $aw$, apart from collisions that we pay for already.

**The model.** Seeds, tapes and $sk,aw,hk,k$ are read-only cells in the basis of values. The device's call Approve first runs its tests, which read no $sk$ or tape. If they pass, it writes $(\text{account},x,j)$ to a *slot*, which is kept. Proving then takes a fixed sequence of steps on registers of its own. It reads only the slot and cells, and idles if the slot holds any other string. Its queries are all flagged as classical, the idle ones at a dummy address. Besides zero knowledge, (Z1), we assume **(Z0)**: each column alone has a distribution that the type fixes.

### Approvals hide the secret

For distributions, $\sqrt{P}$ is the unit vector whose amplitudes are the square roots of the probabilities. Let $`\pi_{x,j}`$ be the device's answer, with the points that it tried, and let $G_x$ be the challenge cells for the statement $x$. The *entry* of $x$ consists of $G_x$ and all the $`\pi_{x,j}`$.

**Lemma S11.1 (hiding).** (a) Let $\mu_y$ be the distribution of the leaf for the digest $y$, and $\mu_0$ that of $h(r\Vert\text{uniform})$. For any $h$ and $y$, the mean over $\mathsf{M}',\mathsf{n}$ of $\chi^2(\mu_y\Vert\mu_0)$ is at most $2^{-512}$.

(b) Fix $k$, and let $P_x$ and $`P_x^{*}`$ be the distributions of the entry under two secrets $`sk,sk^{*}`$ with one $aw$. Let $`d(G_x)=\lVert\sqrt{P}-\sqrt{P^{*}}\rVert`$ for these distributions given $G_x$. Then $`\lVert\sqrt{P_x}-\sqrt{P_x^{*}}\rVert^2=\mathbf{E}\,d(G_x)^2\le d^2`$, where $d$ is a function of $\mathsf{M}',\mathsf{n}$. For proofs with two rounds and $\ell\le 2730$, we have $`\mathbf{E}d^2\le 12\ell\,2^{64-512}<2^{-433}`$.

(c) If independent entries are read $t$ times in superposition, the purified states for the two secrets differ by at most $2td$, up to $\bigotimes V_x$. Here $V_x$ rotates $\sqrt{P_x}$ to $`\sqrt{P_x^{*}}`$.

*Proof.* (a) The masks of two distinct $r$ are uniform and independent, as in Lemma 12. So $\mu_y(v)$ has mean $\mu_0(v)$ and variance at most $2^{-1024}\mu_0(v)$. Sum over the $2^{512}$ values $v$.

(b) Squared distances at most add over $j$, so take one proof. For fixed challenges $\rho$, let $v$ list the digest key, the message, the opened columns with their $r$, and all other leaves. If those leaves came from $\mu_0$, the distribution of $v$ would not depend on $sk$, by (Z1). By convexity, the rule for products and (Z0), the true distribution is within squared distance $`D=\sum_{\mathrm{columns}}\mathbf{E}\chi^2`$ of that one. Given $G$, the pair $(\rho,v)$ has the probability of $v$ times a bit, which says that the least nonces give $\rho$ and has mean at most $\Pr[\rho]$. Summing gives $4D$, and the possibility of stopping adds $4D$ for each round.

(c) Each read touches one entry, and $\lVert V_x-1\rVert\le d$. ∎

**Theorem S11.2 (theft, with a device that proves).** Let $sk$ have 128 bytes. Let approval proofs have two rounds, $\ell\le 2730$, (CK), (Z1), (Z0) and completeness, where a failed draw of challenges counts as a stop. Let block proofs for pairs of a wallet proof and an approval proof have (Pl) and (RB). For $U$ accounts, let $\varepsilon'$ be the bound of Theorem S4.6 for approval types, with $N_0=1$, Val always false and the untruncated $h$. In it, put $`i\,\mathrm{Clp}(h)`$ for the $(i-1)\mathrm{Clp}(h)$ of Lemma 7, and add $\frac{4}{3}C\mathsf{m}^2U(2^{-511}+T_2^22^{-428})$ to Hash. Then Theorems A1 and A2 hold with

```math
\big(\sqrt{\varepsilon'}+T\sqrt{U}\,2^{-127}\big)^2+U^2p_0
```

in place of their term for forged signatures (euf), and with Stop taken over both kinds of proof. Seeds may be revealed adaptively.

*Proof.* We bound Forge′ on $\Pi$, for distinct seeds. Give the devices their cells directly, and give each seed a register Fl. Revealing the seed at step $t$ first swaps 0 and $t$ in Fl. A revelation or a query on the seed at step $t$ reaches the cells only if $`0<\mathrm{Fl}\le t`$, which later swaps preserve. This moves the square roots of probabilities by at most $`2T\sqrt{U}\,2^{-128}`$.

*A run in which nobody approves $m$.* Let Sel be the local test for the pair of proofs, a charge with the equation for $rk$ and a unique $aw$, and the projector $X$ on "$`\mathrm{Fl}=0`$ and no slot holds $m$". The first message contains $rk$, so we measure its preimage $`(k^{*},aw)`$ as one more link. The label now names the account and $x$. Let $`\mathsf{U}_t^{\lambda}`$ be the run $`\mathsf{U}_t`$ without the steps that are gated by this Fl or by a slot with $m$, but with the swaps. On all states $`X\mathsf{U}_t=X\mathsf{U}_t^{\lambda}`$. So the two runs agree on the start and on the measured blocks, and we build the energy on $\mathsf{U}^{\lambda}$.

An extracted witness gives a collision under ap or aw, or holds $sk$. To bound the last event, drop Amp, at a factor below $\frac{4}{3}C\mathsf{m}^2$. The other steps are diagonal in $sk,k,\mathsf{M}',\mathsf{n}$, so measure these and fix the account.

*Changing the secret.* Let $\mathcal{K}$ be spanned by the basis states whose proving registers are those that slot and cells give in $\mathsf{U}^{\lambda}$. It contains the start, and predicates preserve it. So do frames, as no proving step reads $G_x$ or holds a frame's time. On $\mathcal{K}$, an approval is one read of its entry. If the proofs came from a fresh $`sk^{*}`$ with the same $aw$, the output would be $sk$ with probability at most $2^{-512}$.

To compare the two worlds, apply Lemma S11.1(c) up to the writing of $\lambda$. The $`\pi_{x,j}`$ were never read, so unprepare them, controlled by $G_x$. The worlds then differ by $V_x$ and by an overlap $1-d(G_x)^2/2$. This costs an amplitude of at most $(2T+2)d$, by the bound *Search* in the proof of Theorem A1, where a random value that nobody reads marks $x$ with probability $d(G_x)^2/2$. Later steps act freely on $G_x$ and only read the other entries, so (c) applies again. In all, the square roots differ by at most $3T_2d$. Sum over the accounts. ∎

This reduction uses neither the clock nor Cap, so it needs $O(T_2)$ cells. No term counts approvals, but they enter the classical queries and the time $T$, with each slot padded to its limit of grinding tries. So the theorem covers $2^{64}$ approvals, but that much work leaves no figure if the hash terms are valued by time. Section S18 of [the supplement on memos](quantum-ledger-reductions-memos.md) counts hash calls instead. With further rules on how approvals call $h$ and $G$, it gives the figures below, where hash bound Y is for a random function and M for a sponge.

The flat ledger's two-round approval proof has a body of 121 kB and opens 144 columns. Each now carries 128 random bytes in place of a 32-byte salt, and takes one more hash call to check. So the body grows by $144\cdot 96$ bytes, to 135 kB. For the leaves of its 2,304 columns the device draws 295 kB of tape in place of 74 kB, and it multiplies by $\mathsf{M}'$ with up to 128 products in $\mathrm{GF}(2^{64})$ for each.

This proof has a round error of $2^{-118.9}$, with which the sum in Section S18 [reaches 1/2](../../code/quantum-proofs/quantum-ledger-reductions-memos/readings/device_by_tag.py) at $2^{57.6}$ queries under Y and $2^{56.6}$ under M. A larger proof, which opens 152 of 2,432 columns and has 16 and 14 grinding bits, reaches $2^{62.9}$ under Y. It has a body of 142 kB and takes 81,920 tries on average in place of 320, and its padding makes the sum vacuous under M.

The theorem does not cover co-signers, upgrades, or devices that are faulty or malicious. Privacy in this variant is open, and so is the seven-round wallet proof.

## S12. Names: short calls, classical queries, layers

Section 3 measures a transaction's history by looking up digests in the oracle's cells. Each oracle call declares a *place*, such as a position in a Merkle tree, and a reading makes at most $\Gamma$ lookups at any one place. For $Q$ queries and $p_0=2^{-256}$, this measurement costs $\varepsilon_Z=64\Gamma Q^3p_0$ (Lemma 3), and repeated digests cost about $29Q^3p_0$ (Lemma 2). With pins, $\Gamma=N$. The claim on few lookups, in Section S2 of [the supplement on the clock](quantum-ledger-reductions-segments.md), lowers it to 1 under two rules, (Sid1) and (Sid2), which name each block proof by an identifier $sid$ and put that into the proof's places.

Against sequential queries these terms do not decide where our bounds reach 1/2, since the round errors and the terms for $h$ come first (Section S3). They decide it for pins against attackers that query in a few wide layers, and only there does this section move a figure. We refine them in three independent ways, all for the main page's six-round wallet proof. They survive when long oracle calls are built from suitably tagged short ones. Repeats cost less when most queries are classical. [The bounds for many approvals](../systems/approval-count-bounds.md) use these two. And against layers, a stricter reading removes $\Gamma$ from the leading term.

### Short calls

Section 3 treats a call of any length as one query. What if the oracle works block by block? We answer in an ideal model, with one random function $\mathsf{H}$ of a tag, a chaining value and a block, which $h$ does not use. Each chaining value is then one more name, and a reading follows a long call backward as it would follow any digest.

**The tag rule.** A long call is a chain from a fixed start, and tags tell its inner, last and output calls apart. Every call's tag holds its position, and the kind and place of the whole call. That of the last call also holds the length. An output call has the chaining value, block and length of its last call. Chaining values, digests and the *links* $lk_i$ from one round to the next are each 32 bytes of one answer, and $pid$ fits one block.

**Claim (short calls).** Under the tag rule, Section 3 and the lemmas of Section S2 hold with all counts in calls of $\mathsf{H}$, if $\Pi$ takes links from the log and Theorem S takes last calls as rounds. The reading Pf of a block proof has $\Gamma=N_1$, its limit on transactions. The reading Rd of the history has $\Gamma=\max(N,r)$. This becomes $r$ under (Sid1) and (Sid2), with $sid$ in the tag of every call above it, and then 1 if the place of a point also holds its round $i$.

*Proof.* Chaining values, digests and links are all name cells. The point $z_i$ is represented by its last call $`z'_i`$, whose challenge cell is all the output calls on it, less $lk_i$. From $`z'_i`$, Rd reads the chain, and so $z_i$ and $i\le r$. It descends $i-1$ links, with lengths capped, and gives $\bot$ unless each query found is the prefix for one round less. Then it goes on as at $`z'_1`$, with a value $Z$ that also lists the chain under $`z'_1`$. A site is $`z'_i`$, the calls read down to $`z'_1`$, and $Z$. A label has $`z'_1`$. A call's place is the kind and place of the whole, with the position for inner calls and the number for output calls.

Let Sel also test that the last calls shown differ, and that lookups from each $`z'_j`$ return the transaction's calls in *out*, which are those of the site. Cons implies this. On Sel, the reading at $`z'_i`$ has its value exactly when that at $`z'_1`$ is $Z$. So $`\Pi_{\lambda}M_Z\varphi`$ splits into sites of each round, and a site names the cells of lower rounds. ∎

The tag rule asks every block to carry the place, which is more than standard hash modes do. A place or $sid$ that is set only in the start value or the first block serves one-block calls only, since long calls then share places and $\Gamma$ counts them all. The model leaves out keyed uses of $G$, and the claim stops short of Sections 4 and S4. Lemma 0 of [the bounds for many approvals](../systems/approval-count-bounds.md) sketches both steps, for a chain of one-block calls whose long inputs carry no places.

### Classical name queries

Honest parties query classically, and so may an attacker for most of its work. Such queries should cost a birthday term rather than a cubic one. We use the hybrid oracle of [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360), in which a cell that has been asked classically keeps its value from then on. [Cojocaru, Garay and Song](https://eprint.iacr.org/2023/798) and [Hülsing, Kudinov and Majenz](https://eprint.iacr.org/2025/633) bound search problems under such mixed queries.

For collisions under $x$ quantum and $y$ classical queries, Theorem 6.1 of Hamoudi, Liu and Sinha gives the tight order $(y^2+yx^2+x^3)p_0$. Lemma S12.1 has this order, with an explicit constant. It lowers only the term for repeats. In $\kappa$, the $29Q^3p_0$ for repeats stands beside $64N_1Q^3p_0$, which at $N_1=2^{13}$ is about $2^{14}$ times larger. Lemma S18.3 of [the supplement on memos](quantum-ledger-reductions-memos.md) refines that one.

The letters $x,y,s,u,v,w,S,\delta$ are local. Of the $2Q$ name queries, at most $x$ are superposed. The other $y$ are classical, and come at fixed times. Each of these has an address register of its own, in which it and all later steps are diagonal. Call a cell *logged* if it has been asked classically so far, as the validator's calls are. We conjugate the state by the compression $\mathsf{K}$ on the logged cells. A query is then $O$ if its cell is logged, $O\mathsf{K}$ if it is being logged, and otherwise $\mathsf{K}O\mathsf{K}$. A logged cell keeps its value, which on $\varphi$ is the answer, and $\mathsf{A}$ and the challenge cells keep their distribution. Projectors, Cons among them, refer to this run and basis.

**Lemma S12.1 (repeats under mixed queries).** The states in which two name cells hold one value, and hence $1-\mathrm{Cons}$, weigh at most $36(2x+\sqrt{y})^2Qp_0$. This also holds, with $y=2Q$, if flags choose the classical queries and at most $x$ of them are unset.

*Proof.* Let $\bar{u}$ be the largest weight of repeats during the run, and put $\delta^2=16Qp_0$, $\delta'^2=4Qyp_0$ and $p'=2Qp_0$. At most $2Q$ cells are filled. So by Lemma 1(i), a quantum query adds at most $2\delta\sqrt{\bar{u}}+\delta^2$ to that weight. By the proof of that lemma, $`\lVert S\mathsf{K}(1-S)\rVert^2\le 2p'`$ for the set $S$ of values in other cells. So a logging at time $t$ adds at most $2\sqrt{2p'}w_t+2p'$, where $w_t^2$ is the weight, before the step, on which all repeats involve its cell.

It remains to bound $\sum w_t^2$. If the cell repeats a logged value, then $\lVert S\mathsf{K}v\rVert\ge\lVert Sv\rVert-\sqrt{2p'}\lVert v\rVert$ shows that it creates new weight of repeats among logged cells. These last, so this part has $\sqrt{\sum w_t^2}\le\sqrt{\bar{u}}+\delta'$. Otherwise it ends a repeat of unlogged cells, and all such weight, ended or not, has root at most $x\delta$. With $s=x\delta+\delta'$, we get $\bar{u}\le 2s\sqrt{\bar{u}}+s^2+2\delta'^2$, and so $\sqrt{\bar{u}}\le 3s$.

With flags, the predicates "$`t`$ has the $k$-th unset flag" are conserved and orthogonal in $t$, and cut out weights of the run that idles from then on. The root for unlogged cells becomes $(1+\sqrt{2})x\delta$. This gives $\bar{u}\le 2s\sqrt{\bar{u}}+3s^2$, which keeps the 3. ∎

### All or nothing

Section S2 lets the attacker ask $k$ name queries at once, in a layer, and its $\varepsilon_Z$ still has the factor $\Gamma$. Suppose that the reading returns $\bot$ unless it finds the whole history, with exactly one answer to each lookup. Then no change of one cell turns one history into another. To first order, a layer can only move weight between a history and $\bot$, and we can bound that without $\Gamma$.

We work this out for pins, with block proofs that decode uniquely at level 0. Sections S15 and S16 of [the supplement on set W](quantum-ledger-reductions-set.md) treat the searched key and list decoding. Let each lookup also report whether it has a second answer. The *spine* consists of $N''$ lookups at places of their own: ty, the digests in the statement and the links of the history digest. Call block proof $j$ *good*, $`\mathrm{Gd}_j`$, if three things hold. Every lookup that Bd makes in it is answered, except perhaps for its levels' nodes and columns. None has two answers. And the tuple that it interpolates at level 0, with all its coefficients, fits $A$ columns, the decoder's threshold.

Let Rd give $\bot$ unless each lookup of the spine has exactly one answer, which is well formed, and every block proof is good. Otherwise $Z$ lists the spine and the ports, and only $Z\ne\bot$ has sites. Both $\Pi$ and (RB) gain this clause. We test for second answers in $\Pi_0$, which Lemma S2.2(a) pays for, and the fit follows from the step *Descent* in Section S2 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md).

**Claim (all or nothing).** Let $`\mathsf{L}_j`$ and $`\mathsf{L}'_j`$ be the counts of Lemma S2.1 for block proof $j$. Put $`\mathsf{L}^{*}=1+\sum\mathsf{L}'_j`$, or $`1+\max\mathsf{L}_j`$ under (Sid1) and (Sid2). Only $Z\ne\bot$ has sites, so Lemma S2.2(b) needs the commutators of a layer with $M_Z$ for these $Z$ alone. The root of $`\sum_{Z\ne\bot}\lVert[M_Z,O']v\rVert^2`$, for a unit vector $v$, is at most

```math
\sqrt{160\mathsf{L}^{*}kp_0}+16k^2p_0\big(2\Gamma+\sqrt{N''+1}\big).
```

Where the first term dominates, $\varepsilon_Z$ is therefore near $`320\mathsf{L}^{*}\Sigma^2p_0Q_b`$, with no $\Gamma$. Whether the claim holds for the seven-round wallet proof is open. If it does, Section S20 shows the gain for pins on set W under (Sid1) and (Sid2): three bits of $qD_q$, for queries in $D_q=2^{32}$ layers.

*Proof.* No change of one cell joins two values $Z\ne\bot$. Two different single answers to one lookup differ in two cells. And a place in a tree is asked once per proof, so one table of columns extends the other, and only one tuple fits $A$ columns.

Split each factor of the layer $O'$ into the part that keeps the reading and a rest $R_i$, with $\lVert R_i\rVert^2\le 16\Gamma p_0$ by Lemma 1(ii). Its proof counts the values looked up at a place, and the report of a second answer adds none. The terms with two or more $R_i$, grouped by their last two, have norm at most $8k^2\Gamma p_0$. So the part Sw of $O'$ between distinct values $Z\ne\bot$ has norm at most $\delta'=16k^2\Gamma p_0$. Put $`Y=M_{\bot}`$ and $\delta=\lVert(1-Y)O'Y\rVert$, which is also $\lVert YO'(1-Y)\rVert$, as $O'$ is unitary. Our sum is

```math
\lVert(1-Y)O'Yv+\mathrm{Sw}\,v\rVert^2+\sum_{Z\ne\bot}\lVert(YO'+\mathrm{Sw})M_Zv\rVert^2\le(\delta+2\delta')^2\lVert v\rVert^2.
```

To bound $\delta$, split $Y$ into $N''+1$ orthogonal classes, by the first lookup of the spine that fails, if any. A source whose answers up to there are not the target's must change two cells, which has norm at most $16k^2p_0$ in each class. For the other sources we use Lemma S2.1 with each lookup made twice. It gives a squared norm of $`160k_{\pi}p_0`$ for the $`k_{\pi}`$ addresses at the place that fails. On a full spine it gives $`\sum 160\mathsf{L}'_jk_jp_0`$ for $k_j$ addresses at the places of proof $j$, because $`1-\prod\mathrm{Gd}_j\preceq\sum(1-\mathrm{Gd}_j)`$. Under (Sid1) and (Sid2), Bd reads no records and the proofs share no place, so $`\mathsf{L}'_j=\mathsf{L}_j`$ and $\sum k_j\le k$. Apply Cauchy–Schwarz for each target spine, whose places differ, and then sum over the orthogonal sources. ∎

The claim is for name queries in superposed layers, and is not combined with Lemma S12.1.
