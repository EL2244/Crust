# Simulating honest proofs while extracting from a quantum attacker

An attacker on a payment system sees many honest proofs before it makes its own. A reduction then has two jobs. It must produce the honest proofs without their witnesses, which may hold the very secret that it is challenged on, and it must extract a witness from the attacker's proof. With hash-based proofs these pull against each other: the simulator wants to choose the random oracle's answers, and the extractor wants an undisturbed record of its queries. Can we do both when the attacker queries in superposition?

We can, by giving the honest provers an oracle of their own. Nearly everything that a prover hashes contains something fresh, either its randomness or a digest that it has just computed, so the attacker is unlikely to have asked about it. Once a proof is finished, we redirect queries on most of those inputs to the provers' oracle, so that the proof verifies. We hold back the unopened leaves of the witness's Merkle tree, whose digests are now random strings that owe nothing to the witness. The original oracle has never been altered, and its record yields the attacker's witnesses.

Lemma K3c (Section 2, which can be read alone) bounds the risk that the attacker asked first. It covers any *atomic run*, a burst of dependent and unpredictable hash calls during which the attacker is idle. For $N$ runs the bound grows only as $\sqrt N$.

Theorem T1 applies it to [our hiding proof system over binary fields](../zero-knowledge/hiding-binary-iop.md), for the proofs that wallets make, verified outside any circuit. With 256-bit digests, a round error of $2^{-132}$ and $2^{40}$ honest proofs, its bound on extraction error reaches 1 at $2^{64.7}$ quantum queries, just as it does with no honest proofs. Both results are in the random-oracle model, and cover classical and quantum attackers.

## 1. The proof and the games

The protocol is that of Section 3.4 of [the proof system](../zero-knowledge/hiding-binary-iop.md). The prover commits to a Reed–Solomon encoding of its witness in a Merkle tree, folds the witness to a shorter vector, commits again, and so on. Each commitment is a *level*, counted from 0. Before opening a level the prover *grinds*: it finds the least nonce that gives $g$ zero bits in the hash. Challenges lie in a field $F$, and the *round error* $\varepsilon$ bounds the fraction of them that help a cheating prover in any one round, grinding included.

We work in [the registry design](../systems/registry-specification.md), our hash-based design with a fixed public table of circuits. A statement $(\mathsf{id},X)$ names one of its wallet circuits and a public input. The table has digest $\mathsf{reg}$ and generation number $\mathsf{gen}$, and gives each circuit a *geometry*, which fixes the shape of its proofs. The verifier needs two evaluations of the circuit's matrices ($v_1$ and $v_2$ in the proof system), and here it computes them itself.

### The oracle

A hash call $(t;k;m)$ has a key, a message and a *tweak* $t$ that names its place in the proof. Tweaks are laid out as in Section 1 of [the tower theorem](../recursion/tower-theorem.md). A random oracle $H$ answers the *proof calls*, those of wallet proofs in every generation and geometry (the slice $P_0$ there). All output blocks of one input form a *cell*. The first block is the *digest*, of $n$ bits, and $p=2^{-n}$. Everything else is fixed and arbitrary, including the hash at other tweaks and the circuits' matrices.

An input has three digest-sized *slots*, each of which may hold the digest of another call, its child. The layout obeys Rule T: each tweak has at most one parent slot, each slot has at most one child tweak, and there are no cycles.

The *tree calls* are those of leaves, of nodes, and of the separate *root chain* that hashes a level's subtrees to one root. The others form the *transcript*, a chain that absorbs the roots and messages and yields the challenges. Transcript call 0 has key $\mathsf{reg}$, message $[1,X,\mathsf{id},0,0]$ and no child. Each later one is keyed by the previous digest, and call 1 holds the level-0 root in its first words.

We sort the tweaks of a geometry into *classes* of calls that can be made side by side. Leaf calls share a class when they have the same level and step within the leaf, and node calls when they have the same level and height. Every other tweak is a class by itself. Classes are numbered in the prover's order of evaluation, so children come first, and class $j$ has $N_j$ tweaks.

We impose these caps. A geometry has $`N_{\rm pos}\le2^{24}`$ tweaks in $h\le2^{10}$ classes. It has at most 3 grinding rounds, with $g\le24$ and nonces below $2^{g+8}$, and its verifier makes $`k_V<2^{12}`$ calls. The wallet shapes for circuits of 1,983 to 4,031 hash calls in Section 8 of [the one-layer bounds](one-layer-fold-quantum.md) fit. They have $`N_{\rm pos}\le2^{23.9}`$ and $h\le408$ (380 in the table there, where levels share classes).

### An honest attempt

An *attempt* is one execution of $\mathsf{Prove}(\mathsf{id},X,W)$ on a valid witness $W$. Leaf $x$ of level 0 is the hash of

```math
(s_x,\ u[x]+T_as_x),
```

where $u[x]$ is a symbol of the encoded witness and $s_x$ is a salt of $\mathrm{sg}$ 64-bit words. The matrix $T_a$ is built from a random string $a$, which is absorbed before the first challenge. The leaf is hashed in a chain of steps. Step 0 holds all of $s_x$, and each later step holds the previous digest and at least one word of $u[x]+T_as_x$. The last digest is $d_x$.

All later levels are computed from one vector $f_1=f_W+\lambda_3G$, the folded witness plus a challenge times a random mask. We give the attacker an *augmented output*: the proof, $f_1$ and every $d_x$. From these it can recompute the whole transcript and all the trees, except for the chains of unopened level-0 leaves.

The prover aborts on rare challenges that would spoil hiding. We let it test each challenge as soon as it exists, and we drop its final check of its own proof, which always passes. Neither changes any distribution, since the calls dropped are classical and their answers unused.

The prover's randomness is either *true*, meaning uniform, or *seeded*, after variant (c') in Section 4.5 of the proof system. Our seeded prover runs a cascade of $c_9$ calls. The first is keyed by a stored seed, and absorbs the circuit digest and a fresh string $\mathsf{os}$ of $k_c$ bits. Each of the others is keyed by the previous output; they absorb $\mathsf{reg}$ and then the witness's inputs, 64 bytes at a time. The witness holds a whole trace for each hash call of the circuit, and the cascade reads only the 320 bytes of it that contain the inputs. That takes 5 calls per hash call, so $c_9\le2^{15}$ for circuits of up to $2^{12}$ calls. The last output is $\mathsf{sd}$, and the randomness is read from cells $(t;\mathsf{sd};0)$. All these *seed calls* have tweaks of their own (family 9). We treat them as oracle calls too, with keys of $k_c$ bits and cells at least as long.

### The games

Both games have an *environment* $C_0$, which stands for the application. It is any classical interactive machine that makes no call to $H$ itself, and its messages may depend on anything it holds.

**Game $\mathrm{Real}(A,C_0)$.** The environment may issue $\mathsf{Prove}(\mathsf{id},X,W)$ with valid $W$, at most $N$ times; every prover with honest randomness counts in $N$. The attacker $A$ gets $(\mathsf{gen},\mathsf{id},X)$ and the augmented output. The environment may also issue $\mathsf{Verify}(\mathsf{id},X,\pi)$ on strings sent by $A$, and learns whether the verifier accepts.

There are at most $T$ queries in $D$ parallel rounds, and $D$ always stands for $\min(D,T)$. They include the verifier's $v$ calls, $k_V$ for each proof that $A$ sends. An exact copy of an honest proof, with its statement, is accepted without any call. The provers' calls are not counted, which matters: $2^{40}$ attempts can make $2^{64}$ of them. We write $T'=T+N$.

A verification is *new* if its $(\mathsf{gen},\mathsf{id},X)$ was in no earlier attempt. It is *fresh* if its transcript call 1 is that of no earlier attempt. So a proof of an old statement is still fresh if it has its own level-0 root.

**Game $\mathrm{Ideal}(B,C_0)$.** There is no oracle, and a machine $B$ takes the place of $A$. At a $\mathsf{Prove}$ it gets only $(\mathsf{gen},\mathsf{id},X)$, and at a $\mathsf{Verify}$ it supplies the verdict. At the end it outputs a string $`W^*`$ for each verification. The event $\mathsf{OK}$ says that $`W^*`$ is a valid witness for the statement of every accepted verification that is new, or fresh in $B$'s simulation.

We compare the games on any event $\mathsf{Ev}$ that depends on the attacker's output and the history of $C_0$. That history includes the witnesses, but not the provers' randomness.

## 2. Closing an atomic run

We build on Lemma K3 of [the toolkit of oracle lemmas](quantum-oracle-kit.md), in which a classical challenger $C$ plays against a quantum attacker $A$. The challenger may *close* sets of oracle inputs, or *points*, and later *release* some of them. The sets closed and released so far are $\mathsf{Cl}\supseteq\mathsf{Rel}$. Its *closed calls* are at closed points and do not count as queries, while its *open calls* do. In world L, one oracle $H$ answers everything. In world R, an independent oracle $H'$ answers the closed calls and all queries at released points. K3 bounds a distance $\Delta$ between the two worlds, and the probability of an event, or its square root, moves by at most $\Delta$.

The attacker can notice the change by querying a point while it is closed and unreleased, or by having queried it before it was closed. Our concern here is the second way. For a quantum attacker, "having queried" takes its meaning from [Zhandry's](https://eprint.iacr.org/2018/276) compressed oracle, which keeps $H$ as a superposition of databases $\mathsf{Db}$ with at most one entry per query.

Take the smallest case. The challenger draws an $n$-bit salt $s$, computes the $n$-bit value $y=H(1,s)$ and then $H(2,y)$, and does all this $N$ times. The first point is fixed by fresh randomness. [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) show that an oracle can be reprogrammed at such points, and [Liao, Ge, Xue and Zhou](https://eprint.iacr.org/2025/1998), building on [Jaeger's](https://eprint.iacr.org/2024/797) route from one-way to hiding, bring the loss down from $N$ to $\sqrt N$. K3 likewise charges $2\sqrt{TNp}$ for all the first points, with $T$ queries and $p=2^{-n}$.

The second point is just as hard to guess, but it comes from an oracle answer. One application of K3 charges such points one by one, $N\sqrt{2Tp}$ in all. Applying it once per layer of calls restores the $\sqrt N$ (S3 in the toolkit). But each pass then pays its own term for queries at closed points, and counts the later layers' calls as queries, and a prover has hundreds of layers. The lemma below takes all the layers in a single pass. In our example it charges $4\sqrt{TNp}$.

**Lemma K3c (atomic runs).** In the setting of K3, let $C$ also make *runs*, during which $A$ is idle. A run draws fresh randomness $\omega$ and goes through layers $j=1,\dots,\ell$. In layer $j$ it closes a set $Z_j$, a function of $C$'s history $c$, of $\omega$ and of the answers so far. It then makes adaptive closed calls inside $Z_j$ only. If $Z_j$ meets the points already closed, $C$ halts instead. Suppose that $\Pr[x\in Z_j]\le p_j$ for all $x$ and $c$, over $\omega$ and fresh uniform answers, and put

```math
P=\Big(\sum_j\sqrt{p_j}\Big)^2.
```

Let $T$ bound the number of entries of $\mathsf{Db}$ at points that can be closed. If every history has at most $N$ runs, then the runs add at most $2\sqrt{TNP}$ to $\Delta$, unless the resulting bound exceeds 1. The same holds for the smaller value $`P=\sum_{i\le j}\sqrt{p_ip_j}`$. Against a classical attacker they add $`TN\max_{x,c}\Pr[x\in\bigcup_jZ_j]`$ to the bound on the difference of probabilities.

The *mass* $p_j$ is averaged over the earlier layers of the run. In our example the second point is certain once $y$ is known, and still $p_2=p$.

*Proof.* As in the proof of K3, purify both oracles, so that each cell starts in the uniform superposition $\phi$. Let $\chi$ be the state of world R with the cells of $H$ and $H'$ swapped on $\mathsf{Cl}$. The difference between the state of world L and $\chi$ splits by the source of error, as in condition S1 of K7 in the toolkit. We bound the part $d$ that comes from runs.

Restrict all vectors to a history $c$ at which a run starts. The randomness and the list $\mathrm{tr}$ of answers fix the sets $Z_j$. They also fix a diagonal projector $P_j$ on the cells $H(Z_j)$, which says that these cells give those answers, and the $P_j$ sum to 1 over the outcomes of layer $j$. Let $\Phi_j$ project the same cells onto $\phi$, and let $Q_j=1-\Phi_j$. In the basis of databases $Q_j$ is diagonal, and says that $\mathsf{Db}$ has an entry in $Z_j$. Operators of different layers act on different cells, and so commute. We write $`P_{<j}`$ and $`\Phi_{<j}`$ for products over layers, and $\mathbb E$ for the mean over $\omega$.

In the two worlds the run acts as

```math
V=\sum_{\omega,\mathrm{tr}}\sqrt{\Pr[\omega]}\,|\omega,\mathrm{tr}\rangle\,P_{\le\ell},\qquad V'=\sum_{\omega,\mathrm{tr}}\sqrt{\Pr[\omega]}\,|\omega,\mathrm{tr}\rangle\,\mathrm{sw}\,P'_{\le\ell},
```

where $P'$ acts on $H'$, and $\mathrm{sw}$ swaps the two oracles on the newly closed points. So $d$ becomes $Vd+\xi$, with $\xi=(V-V')\chi$.

Call a vector *admissible* if it does not depend on $\omega$ and, outside $\mathsf{Cl}$, has $\phi$ in every cell of $H'$ and at most $T$ database entries at points that can be closed. The vector $\chi$ is admissible. So is $d$: outside the new $\mathsf{Cl}$ each $\xi$ has $\phi$ in $H'$ and the databases of $\chi$. The later steps of world L never touch $H'$, and outside $\mathsf{Cl}$ they add entries to $\mathsf{Db}$ only with counted queries.

We have $`\mathrm{sw}\,P'_{\le\ell}=P_{\le\ell}\,\mathrm{sw}`$, and between two vectors with $\phi$ in $H'$ the swap acts as $`\Phi_{\le\ell}`$. So for admissible $u$,

```math
\langle Vu,V'\chi\rangle=\langle u,M\chi\rangle,\qquad M=\mathbb E\sum_{\mathrm{tr}}P_{\le\ell}\Phi_{\le\ell}.
```

We need $M$ to be close to 1 on admissible vectors. Telescoping over the layers gives

```math
1-M=\sum_j\mathbb E\sum_{\mathrm{tr}_{<j}}P_{<j}\Phi_{<j}Q_j.
```

Term $j$ describes a run whose earlier layers found untouched cells, and whose layer $j$ did not. Untouched cells give fresh uniform answers: $`\Phi_{<j}P_{<j}\Phi_{<j}=\Pr_{\rm fresh}[\mathrm{tr}_{<j}]\,\Phi_{<j}`$. Hence

```math
n_j(u)^2:=\mathbb E\sum_{\mathrm{tr}_{<j}}\|P_{<j}\Phi_{<j}Q_ju\|^2\le\langle u,\mathbb E_{\rm fresh}[Q_j]\,u\rangle\le Tp_j\|u\|^2.
```

By Cauchy–Schwarz, term $j$ contributes at most $`m_j\,n_j(\chi)`$ to $|\langle u,(1-M)\chi\rangle|$, where $`m_j^2=\mathbb E\sum\|Q_jP_{<j}u\|^2`$. Insert $`1=\Phi_{<j}+\sum_{i<j}\Phi_{<i}Q_i`$ before $u$, and in part $i$ sum out layers $i$ to $j-1$. This gives $`m_j\le\sum_{i\le j}n_i(u)`$, and so

```math
|\langle u,(1-M)\chi\rangle|\le T\sum_{i\le j}\sqrt{p_ip_j}\,\|u\|\|\chi\|\le TP\|u\|\|\chi\|.
```

Now $`\|\xi\|^2=2\,\mathrm{Re}\langle\chi,(1-M)\chi\rangle`$ and $\langle Vd,\xi\rangle=\langle d,(1-M)\chi\rangle$. The new error is thus nearly orthogonal to the old, and $`\|d\|^2`$ grows by at most $`TP(2\|d\|\|\chi\|+2\|\chi\|^2)`$. This is the recursion of S1 with mass $P$ at each run, and over $N$ runs it gives $`\|d\|^2\le4TNP`$.

Against a classical attacker, couple $H$ and $H'$. A run goes the same way in both worlds unless some $Z_j$ meets the log of queries. Until then its answers are fresh, so a union bound over the $T$ logged points and the $N$ runs applies. ∎

[Lean](../../lean/quantum-proofs/quantum-oracle-kit/README.md) proves K3c with the smaller $P$ and with $T$ the whole budget (`k3c`, `k3c_classical`), and the two-layer example (`two_layer_runs`). Theorem T1 is argued on paper.

## 3. Simulation and extraction beside honest proofs

### The theorem

We assume the layout and caps of Section 1, the conditions on hiding shapes in Sections 3.3 and 3.5 of [the proof system](../zero-knowledge/hiding-binary-iop.md), and the following.

- The lengths satisfy $n\ge11$, $`64\,\mathrm{sg}\ge n`$ and $|F|^{-2}\le p$. Each level folds $k_l\ge1$ variables, and $T_a$ has fewer than $2^8$ rows.
- An attempt's randomness (with a seed, $\mathsf{os}$) is fresh, and reaches neither $A$ nor $C_0$. Its level 0 is opened once, and $A$ is idle while it runs.
- The verifier reads whole cells, and the validity of a witness depends on no cell of $H$.
- With a seed, the seed calls of an attempt have distinct tweaks, and $k_c\le k_h$.

Here $`k_h=\min(64\,\mathrm{sg},n+64)`$ is the number of bits that we count as hidden in each call of an unopened leaf. The bound has three main terms. The first is the cost of moving the provers to their own oracle:

```math
\Delta=2\sqrt{DTe}+2\sqrt{TNP}.
```

With true randomness, $e=N2^{-k_h}$ and $\sqrt P=(h+3\cdot2^{g/2})\sqrt p$, so $`P<2^{27.5}p`$. With a seed, $e=N2^{-k_c}$ and $\sqrt P$ gains $(c_9+1)2^{-k_c/2}$.

The second covers accidents, such as aborts and repeated digests:

```math
\mathsf{halt}=N\big(p_{\rm ab}+3\exp(-256)+2^{8-64\,\mathrm{sg}}\big)+N^2(N_{\rm pos}+3\cdot2^g)\,p.
```

Here $`p_{\rm ab}`$ is the abort probability in Lemma 7 of the proof system. A seed adds $N^2(c_9+1)2^{-k_c-1}$.

The third bounds the amplitude of the databases from which we cannot extract:

```math
b=\min(b_{\rm seq},b_{\rm par})+N\sqrt{6T'p}+\sqrt\eta,\qquad\eta=NT(2^{g+1}+3)\,p,
```

```math
b_{\rm seq}^2=6T^2(\varepsilon+2Np)+3T^3p,\qquad b_{\rm par}=\sqrt{DT}\Big(\sqrt{6\varepsilon}+\sqrt{6hNp+(12h+13N_{\rm pos})T'p}\Big).
```

**Theorem T1 (simulation and extraction).** Under these conditions, for every $A$ there is a machine $B$ that runs $A$ once without rewinding, holds no advice and does not depend on $C_0$, such that for all $C_0$ and $\mathsf{Ev}$,

```math
\text{(a)}\quad\big|\Pr_{\rm Real}[\mathsf{Ev}]-\Pr_{\rm Ideal}[\mathsf{Ev}]\big|\le\Delta+\mathsf{halt},
```

```math
\text{(b)}\quad\sqrt{\Pr_{\rm Real}[\mathsf{Ev}]}\le\Delta+\sqrt{\Pr_{\rm Ideal}[\mathsf{Ev}\wedge\mathsf{OK}]+b^2+2(v+N)p+\mathsf{halt}}.
```

For classical $A$, put $z_c=Te+TN\max(2^gp,2^{-k_c})+\mathsf{halt}$, where $2^{-k_c}$ is present only with a seed. Then (a) holds with $z_c$ on the right, and

```math
\Pr_{\rm Real}[\mathsf{Ev}]\le\Pr_{\rm Ideal}[\mathsf{Ev}\wedge\mathsf{OK}]+T(\varepsilon+Np)+T'^2p/2+\eta+z_c.
```

Each $`W^*`$ is computed from the recorded queries and from those honest tree calls that $A$ can recompute from the augmented outputs, with the oracle that $B$ shows it.

Part (a) is zero knowledge, with a simulator that controls the oracle. Part (b) lets a reduction work in the ideal game, where it needs no honest witness and has one for every accepted proof of a new statement.

For classical queries, [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) prove the compiler of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) universally composable with a global oracle that is observable and programmable, with concrete bounds and adaptive corruptions. Against quantum queries, [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) analyze the same compiler for round-by-round sound proofs. [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) extract from commit-and-open proofs through Merkle trees without rewinding, and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) extract from succinct reductions with adaptive security. [Unruh](https://eprint.iacr.org/2014/587) earlier built zero-knowledge proofs of knowledge from sigma-protocols, by programming a quantum oracle adaptively.

### What the bounds give

The table gives $\log_2$ of the number of queries at which the error of each part reaches 1, as [a script](../../code/quantum-proofs/closing-atomic-runs/) computes it for $N=2^{40}$, one verification ($v=k_V$) and the caps of Section 1. We use the registry design's parameters (P1 as specified, in Section 12 of [its specification](../systems/registry-specification.md)), with the proof system's salt and abort bound: $\varepsilon=2^{-132}$, $n=k_c=256$, $\mathrm{sg}=8$ and $`p_{\rm ab}=2^{-184}`$, so that $k_h=320$ and $\mathsf{halt}$ is about $2^{-144}$. The figures count queries to an ideal oracle. Applying them to the real hash means [assuming that our keyed BLAKE3 calls act as one](../systems/hash-modes.md).

| Attacker | (b), true or seeded | (a), true | (a), seeded |
|-|-:|-:|-:|
| Classical | 128.4 | 192 | 192 |
| Quantum | 64.7 | 139 | 107 |
| Quantum, $D=2^{62}$ | 67.4 | 186.6 | 152 |
| Quantum, $D=2^{40}$ | 89.3 | 186.6 | 173.9 |

Column (b) is the same at $N=0$, so at this precision the honest proofs take nothing from the bound on extraction. The seed shows in the quantum figures for (a), where the attacker has 256 bits of seed to guess instead of 320 bits of a leaf. Below these points the quantum error of (a) falls no faster than $T$, and only as $\sqrt T$ where $D$ is fixed or the second term of $\Delta$ leads. At $T=2^{64}$, with no limit on depth, it is $2^{-61.3}$ for true randomness and $2^{-43}$ with a seed.

The verifier's calls count in $D$ as well as in $T$, so $2^{40}$ verifications in turn would use up the depth of the last row. Corollary (v) counts them apart, and with $T_c=2^{52}$ such calls it gives the same quantum figures.

The script also evaluates two wider profiles, again at that design's values: P2 as specified, with $n=392$, $\varepsilon=2^{-264}$ and a field of 320 bits, and [wide PD](quantum-oracle-kit.md), for attackers of bounded depth, with $n=360$, $\varepsilon=2^{-197}$ and a field of 256 bits. Their calls are to BLAKE2b, with three slots and some further words that no digest feeds. Section 3.5 of the proof system carries its Theorems 1 and 3 over to these formats, with $`p_{\rm ab}<2^9/|F|`$. The wallet shapes with $2^{12}$ blocks in Sections 8 and 9 of [the one-layer bounds](one-layer-fold-quantum.md) reach these round errors within our caps. They commit to 624 words of each block, of which 576 hold the compression's additions. A cascade absorbs the other 48 in 4 calls, so that $c_9\le2^{15}$ again. In P2 the error of (b) reaches 1 at $2^{129.9}$ quantum queries, and in wide PD, at $D=2^{62}$, at $2^{132.1}$.

### The proof

We move the provers to their own oracle, remove their witnesses, and read the attacker's witnesses from the database of $H$. The labels K3, K4a to K4e, (U), (C), (W) and S1 to S7 refer to [the toolkit](quantum-oracle-kit.md).

*Proof.* **Step 1 (closing).** Let the challenger $C$ consist of $C_0$, the provers and the verifier. Transcript call 0 is predictable, so an attempt makes it as an open call, reading the whole cell, with digest $`\mathrm{st}_0`$. The rest is one run of K3c, in which $Z_j$ is the attempt's points of class $j$. A grinding layer closes its point under every nonce. With a seed, the cascade comes first, one point per layer, and then all the cells $(t;\mathsf{sd};0)$ of randomness. At the end of the run, $C$ releases everything except the seed calls and the chains of unopened level-0 leaves. Those stay closed for good, and a run that halts releases nothing.

Let $`C^*`$ be the challenger that halts when:

- **(h1)** an attempt aborts, or finds no good nonce;
- **(h2)** some $Z_j$ meets $\mathsf{Cl}$;
- **(h3)** a digest that the run *uses* equals one that an earlier run used at the same tweak (a run uses the digests of all its proof calls, but in grinding only that of the least good nonce);
- **(h4)** a row of $T_a$ is zero.

These are the bad steps of S2. Until one of them happens, world R agrees with a simpler world R0, which never halts. There each closed answer is sampled in advance, by attempt, tweak and nonce, whatever the input. An attempt that meets (h1) or (h4) reports an abort and closes nothing, and a point that two attempts release keeps its first answer. So unreleased points play no role in the run. In R0 the answers to proof calls, and so all challenges, are independent of the prover's randomness.

*The masses $p_j$.* A point has one tweak, and an attempt closes one point per tweak, nonces aside. So it is enough to find something unpredictable in each input.

- Step 0 of a level-0 leaf holds $s_x$, of mass $`2^{-64\,\mathrm{sg}}\le p`$.
- Later leaf steps, nodes, root chains and transcript calls hold a fresh digest (for call 1, the root). Its mass is $p$, or $2^gp$ right after grinding.
- Step 0 of a leaf at a later level has no salt, but holds symbols from at least two rows of a fold of $f_1$. Since $\lambda_3\ne0$ and $G$ is independent of the challenges, $f_1$ is uniform on the positions in use. So are its folds, whose weights sum to 1. Position 0 of each row is in use and multiplies the basis polynomial 1, so the mass is at most $|F|^{-2}\le p$.
- A seed call holds $\mathsf{os}$ or a fresh output, of mass $2^{-k_c}$.

This gives $P$. Call 0 is never closed, so the $N$ open calls add nothing to $\Delta$.

*Queries at unreleased points.* Following S2, condition on the view and on all of $C$'s randomness except the salts and non-final digests of unopened leaves (with a seed, also $\mathsf{os}$ and the cascade's outputs). In R0 these enter no message, open call, released point or test, and the opened indices are functions of other answers. So they remain uniform. Step 0 of a leaf then hides $`64\,\mathrm{sg}`$ bits, and a seed call $k_c$. A later step hides $n+64$: the previous digest, and a word of $u[x]+T_as_x$ that is uniform because its row of $T_a$ is nonzero. Each tweak occurs in at most $N$ attempts, so any point lies in $\mathsf{Cl}\setminus\mathsf{Rel}$ with probability at most $e$. The verifier's calls depend only on $A$'s strings and counted answers, and we treat them as $A$'s.

*Halting.* Let $\mathsf{bad}$ be the event of R0 that one of (h1) to (h4) happens. An attempt aborts with probability at most $`p_{\rm ab}`$, and a grinding round fails with probability $(1-2^{-g})^{2^{g+8}}\le\exp(-256)$. For (h2) and (h3), take one of the $N^2/2$ pairs of attempts. At one tweak their points agree, nonces aside, with probability at most the mass, which is $p$, or $2^gp$ right after grinding. Their used digests agree with probability $p$, or $2^gp$ in a grinding call. So each of the two events costs $`(N_{\rm pos}+3\cdot2^g)p`$ for the pair, and a seed adds $(c_9+1)2^{-k_c}$ to (h2). Event (h4) costs $`2^{8-64\,\mathrm{sg}}`$ per attempt. In all, $\mathsf{bad}$ has probability at most $\mathsf{halt}$. The real game is world L, so K3, K3c and S2 give

```math
\big|\Pr_{\rm Real}[\mathsf{Ev}]-\Pr_{\rm R0}[\mathsf{Ev}]\big|\le\Delta+\mathsf{halt},\qquad\sqrt{\Pr_{\rm Real}[\mathsf{Ev}]}\le\Delta+\sqrt{\Pr_{\rm R0}[\mathsf{Ev}\wedge\neg\mathsf{bad}]+\mathsf{halt}}.
```

**Step 2 (no witness).** In R0, fix the history, $a$ and an attempt's presampled answers. They fix the $d_x$, nonces, challenges and opened indices, and whether the attempt aborts. If it does not, Theorem 3 of the proof system gives the distribution of the messages, $f_1$ and the opened $u[x]$ explicitly from the statement and challenges. The opened salts are uniform. The output and the released points and values are functions of all these and of $`\mathrm{st}_0`$, so a sampler $`\mathsf{Sim}(\mathsf{gen},\mathsf{id},X,\mathrm{st}_0)`$ draws them exactly.

Let $B$ consist of $A$, $\mathsf{Sim}$, the verifier, a compressed oracle for $H$, and a *router*, which keeps the released points of all attempts and answers them from the sampler's values. It makes each call 0 itself. Then $\mathrm{Ideal}(B,C_0)$ is R0, which proves (a). The machine never tests for $\mathsf{bad}$, which serves only the analysis.

**Step 3 (bad databases).** Theorem 1 of the proof system, which uses a correlated-agreement bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), gives each partial transcript a set $`\mathrm{Bad}_i`$ of next challenges, of density at most $\varepsilon$. Its extractor $\mathsf E$ finds a valid witness in any accepted transcript that avoids these sets. We read transcripts from the database by following digests backward. The attacker may reuse pieces of honest trees, which live in the other oracle, so the reading must continue into them.

Let $\mathsf{Tab}$ be the released tree calls with their answers. For each tweak $t$ other than call 0, let $\mathsf{Hon}(t)$ be the honest digests at $t$, at most $N$ of them: the used digests of released calls, and the $d_x$. In a released point, whatever its nonce, every slot with child tweak $t$ holds a value in $\mathsf{Hon}(t)$, except for the key of call 1.

For an entry $z$ of $\mathsf{Db}$ that yields a challenge, a *walk* reads a partial transcript $\mathrm{tr}(z)$. It follows the transcript's keys in $\mathsf{Db}$ only, down to a call 0 that is well formed as in Lemma X of [the tower theorem](../recursion/tower-theorem.md); failing that, $\mathrm{tr}(z)$ is undefined. It follows tree slots in $\mathsf{Db}$ and $\mathsf{Tab}$, and reads an incomplete or badly padded leaf as zero. Given the history, the event $\mathsf{Bad}$ is the union of:

- **B1:** $\mathsf{Db}$ has an entry at a released point, other than a seed call;
- **B2:** two entries of $\mathsf{Db}$ have the same tweak and digest;
- **B3:** an entry of $\mathsf{Db}$ at $t$ has its digest in $\mathsf{Hon}(t)$;
- **B4:** for some $z$, $\mathrm{tr}(z)$ is defined and $`\mathsf{Db}(z)\in\mathrm{Bad}_i(\mathrm{tr}(z))`$.

Simulated transcripts are not in $\mathsf{Db}$, so B4 can range over old statements as well as new. Outside B2, B3 and (h3) all links are unique, and a walk that enters $\mathsf{Tab}$ stays there or ends at an unopened $d_x$, which reads as zero. By K4b we bound the amplitude of $\mathsf{Bad}$ step by step.

*Sequential queries.* K4c asks for the fraction $\delta$ of answers at a new point $x$ that change whether a database $\mathsf{Db}'$ is bad. B1 cannot change, since queries at released points do not reach $H$. If $\mathsf{Db}'$ is good, there are three ways to spoil it. The digest may lie in $\mathsf{Hon}$ (density $Np$). It may equal an entry's digest at the same tweak, or its slot for that tweak (one value per entry). Or B4 may hold at $x$, whose walk does not read its own cell (density $\varepsilon$). If $\mathsf{Db}'$ is bad, B1 to B3 persist, and B4 ends only if the digest fills a slot on the walk. That slot belongs to an entry of $\mathsf{Db}'$, or else to $\mathsf{Tab}$, and then B3 holds.

So $\delta\le\varepsilon+Np+|\mathsf{Db}'|p$, with $`|\mathsf{Db}'|<s+N`$ at $A$'s $s$-th query, which gives $`b_{\rm seq}`$. Call 0 has no challenge and no honest digests, so each of $C$'s $N$ calls there has $\delta\le T'p$. Counted apart (S4), they add $N\sqrt{6T'p}$.

*Parallel queries.* Here (U) bounds a cell landing in a fixed set, (C) a collision, and (W) a change in which cells fill a list of slots. Generations and geometries have disjoint tweaks, and $\mathsf{Bad}$ reads no seed call, so by K4d we may treat one geometry. Take a round with $k$ inputs outside $\mathsf{Rel}$, $k_j$ of them in class $j$, and apply it class by class as $U_1,\dots,U_h$. We may assume that the unqueried cells give none of B1 to B3.

As in Lemma 2 of [the quantum tower theorem](tower-quantum-theorem.md), let $G_j$ say that neither B2 nor B3 holds below class $j$, and B4 holds at a queried $z$ of class $j$. This implies $\mathsf{Bad}$ and reads no higher class. From a state $`\psi_{j-1}`$ outside $\mathsf{Bad}$, split $`U_j\psi_{j-1}=\psi_j+E_j+R_j`$ by the projectors $1-\mathsf{Bad}$, $G_j$ and $\mathsf{Bad}-G_j$. A walk reads only lower classes, so (U) gives $`\|E_j\|^2\le6k_j\varepsilon`$. Each $E_j$ lies in $`G_j\prod_{i<j}(1-G_i)`$, which later factors preserve. So the $E_j$ stay orthogonal, and their squares total at most $6k\varepsilon$.

In $R_j$, class $j$ may give B2, at squared norm $12k_jT'p$ by (C), or B3, at $6k_jNp$ by (U). Otherwise B4 has begun to hold at an entry $z$ of a higher class, and $\mathsf{Db}$ has at most $T'$ of those. Above class $j$, the walk from $z$ is fixed by the history and by cells outside this step. By Rule T it names at most one value per tweak of class $j$. Drop the slots that are filled by unqueried entries or hold a value in $\mathsf{Hon}$. The others have distinct tweaks, and outside B2 and B3, B4 at $z$ depends only on which cells fill them, with which full values. So the conditions S7 hold, and (W) gives $13N_jk_jp$ for each $z$. Adding norms over $j$ and applying Cauchy–Schwarz gives $`b_{\rm par}`$.

*Runs.* Of $C$'s other steps, only a run changes $\mathsf{Bad}$. Take the run and its release as one step, and fix the history, $`\mathrm{st}_0`$ and $\mathsf{Db}$. The run's values are fresh, as S6 requires. Each of the at most $T$ entries outside call 0 may be at a newly released point (probability $2^gp$), have the new honest digest ($2^gp$), or hold a new tree digest in a slot ($3p$). Otherwise no walk changes, since the new entries of $\mathsf{Tab}$ are reached only through new digests, which differ from its old slots by (h3). This gives $\eta$, and so $\Pr[\mathsf{Bad}]\le b^2$.

*Reading out.* The machine $B$ measures $\mathsf{Db}$ once, at the end. At most $v+N$ of $C$'s calls were answered by $H$, and by K4e the database holds them all, except with probability $2(v+N)p$. Suppose that it does, that it is not in $\mathsf{Bad}$ and that none of (h1) to (h4) happened. Take an accepted verification that was not an exact copy.

If it is fresh, its call 1 went to $H$. Suppose that call $j\ge2$ were its first transcript call at a point already released. That call's key would be both an honest digest and the digest of call $j-1$ in $\mathsf{Db}$, which is B3. So the whole transcript is in $\mathsf{Db}$, and the tree calls are in $\mathsf{Db}$ or $\mathsf{Tab}$. Links are unique and B4 fails, so by the argument of Lemma X, $\mathsf E$ returns a valid $`W^*`$.

If it is not fresh, its call 0 and that of an earlier attempt are both in $\mathsf{Db}$, with the same tweak and digest. So they are equal, and the verification is not new. Thus $\mathsf{OK}$ holds, which proves (b).

For classical $A$, couple the worlds until a query meets $\mathsf{Cl}\setminus\mathsf{Rel}$ or some $Z_j$ meets the log, which gives $z_c$. In R0 the database is the log, of at most $T'$ entries. By Rule T an earlier entry forbids at most one digest to a later one, its own or the value in its slot for that tweak, and this costs $T'^2p/2$ over all pairs. Each of $A$'s $T$ queries also has its digest in $\mathsf{Hon}$ with probability at most $Np$, and a bad challenge with probability at most $\varepsilon$. The runs add $\eta$. ∎

### Corollaries

**Corollary (i) (simulation extraction with no setup).** The registry design's circuits have a simulation trapdoor, after [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): any $s$ with $`H_{\rm td}(s)=0`$ proves every statement. Nobody generates a secret, since the target is a public constant, but whoever found a preimage could forge proofs. Suppose that one exists (TD'), that the circuits are correct (FC), and that both a real witness and the trapdoor encode to a valid $W$, as in Theorem G of [the tower theorem](../recursion/tower-theorem.md). Let $C_0$ hold $s$ and use it only as a witness inside $\mathsf{Prove}$, like the simulator in Theorem 5 of the proof system. Let $\mathsf{Ev}$ not read $s$, and let neither $A$ nor the rest of $C_0$ hold advice. Then $B$ never sees $s$, and the ideal game can be played without it, since it does not use the witnesses. So a valid $`W^*`$ holds either a real witness or a preimage found from scratch. The assumption TD, that nobody finds one, is needed for the machine that runs $B$, the rest of $C_0$ and the test of $\mathsf{Ev}$. It has $B$'s private compressed oracles, and the cost that we count [below](#the-simulators-cost).

Since $`H_{\rm td}`$ lies outside $H$, the attacker must here be bounded in running time and not only in queries. In (b), $`\Pr_{\rm Ideal}[\mathsf{Ev}\wedge\mathsf{OK}]`$ is at most that machine's advantage against TD, plus the probability in the ideal game that $\mathsf{Ev}$ holds and every $`W^*`$ that $\mathsf{OK}$ covers holds a real witness. So the advantage enters under the square root.

**Corollary (ii) (copies).** Given $f_1$, one can alter an honest proof and keep its transcript call 1. One way is to take a larger nonce after level 0 has been opened. Another, at levels 2 and above, is to change a node's slot that has no child, which the verifier need not check. Barring a collision, such proofs are not new, and we claim no witness for them.

**Corollary (iii) (other randomness).** If the randomness comes from a further oracle on a fresh $k_c$-bit seed, the seeded bounds hold with $c_9=0$. Suppose instead that it comes from a concrete PRF under a fresh key for each attempt, and that $\mathsf{Ev}$ is efficient. Then the bounds for true randomness hold, with $`\Pr_{\rm Real}[\mathsf{Ev}]`$ moved by at most the PRF's advantage for $N$ keys. That advantage is against a quantum machine which does the work of $A$, $C_0$, the provers and the test of $\mathsf{Ev}$, and which can query a random function of its own at unit cost.

*Proof.* In the first case there is no cascade, and the cells of randomness form one layer, of mass $2^{-k_c}$. In the second, the distinguisher plays the real game with its own random function as $H$, and gives each prover the outputs of its challenge. These are the PRF's outputs or uniform, and it reports $\mathsf{Ev}$. ∎

The class X below has such functions. A machine without one can simulate $H$ as in K6 of the toolkit, where the provers' calls count among the queries. With $2^{64}$ of them, a function of bounded independence takes $2^{130}$ multiplications, which is too many for a 256-bit key. A second PRF, secure against quantum queries, adds little time and its own advantage.

**Corollary (iv) (open provers).** Let $C_0$ mark an attempt as *open* when it issues $\mathsf{Prove}$. Then $A$ also gets $W$ and the randomness (with a seed, $\mathsf{os}$ and the stored seed) along with the output. In the ideal game $B$ gets $W$ and the stored seed. The theorem holds for any mixture of attempts, with $e$ counting only those that are not open. So extraction beside $N$ open provers costs $b+2\sqrt{TNP}$, with $\mathsf{halt}$ and $2(v+N)p$, and their calls still stay outside $T$.

*Proof.* Release all the points of an open attempt at the end of its run. Steps 1 and 3 hold as written, and $B$ proves with the $W$ that it is given. A proof that is not fresh has the statement of an attempt, whose witness is known if the attempt is open. ∎

Classical calls, such as a validator's, deserve a lower price than quantum queries. The last corollary counts them separately.

**Corollary (v) (two budgets).** Let $A$ also make $T_c$ *free calls* between its rounds, at any depth. These have a classical input and copy the whole cell, and the verifier may use them. Put $T_b=T+T_c+N$, suppose that $q=(T_b+N)p\le2^{-11}$, and let

```math
y=\sqrt{8p/3}\,(T_b+N)^{1.5},\qquad r=(T_c+N)\sqrt{6q}.
```

The quantum bounds (a) and (b) hold with $T+T_c$ for $T$ in the second term of $\Delta$, with $\mathsf{halt}+T_ce$ for $\mathsf{halt}$, and with $b^2=\mathrm{cl}^2+m^2$, where

```math
\mathrm{cl}=\min\big(y,\sqrt{12DTq}+r\big)+\sqrt{NT_b2^{g+1}p},
```

```math
m=\min\Big(T\sqrt{6\varepsilon}+y,\ \sqrt{DT}\big(\sqrt{6\varepsilon}+\sqrt{13(N_{\rm pos}+h)q}\big)+r\Big)+\sqrt{6\varepsilon T_c}+\sqrt{NT_bN_{\rm pos}p}.
```

We may instead take $`b=b_{\rm seq}+N\sqrt{6T_bp}+\sqrt\eta`$, with $T+T_c$ for $T$ in $`b_{\rm seq}`$ and $\eta$, if that is smaller. For classical $A$ a free call is just another query, so the classical bounds take $T+T_c$ for $T$ throughout.

*Proof.* The challenger makes the free calls as open calls, and remembers their answers so as never to repeat one. It also halts at a free call in $\mathsf{Cl}\setminus\mathsf{Rel}$, which costs $T_ce$ (S2). A remembered answer from $H$ at a point released later gives B1, so reading out works as before. It needs only the pairs that the verifier uses, which the classical registers select (side condition 3 of K7), so the term $2(v+N)p$ stays. The second form of $b$ is Step 3 of the theorem's proof for sequential queries, with the free calls counted among the attacker's.

The term $\mathrm{cl}$ bounds the amplitude of B1 to B3, which persist once true. It comes from K4c with $\delta\le(N+s-1)p$, or from (C), (U) and S4, together with $\eta$ less its part for slots.

For B4 we follow each cell separately, as in Section 3 and Theorem 3′ of [the one-layer bounds](one-layer-fold-quantum.md). Let the walk read only $\mathsf{Tab}$ at a tree value in $\mathsf{Hon}$, and only $\mathsf{Db}$ otherwise. Let $g_z$ say that $z$ is in $\mathsf{Db}$, its walk meets no value with two matches in $\mathsf{Db}$, and its challenge is bad for the transcript so read. Outside B2 and B3 this is B4 at $z$, so $`\Pr[\mathsf{Bad}]\le\mathrm{cl}^2+\sum_z\|g_z\psi\|^2`$ in the final state $\psi$.

If a step $U$ turns $g_z$ into $`g'_z`$, write $`g'_zU\psi=g'_zUg_z\psi+\mathrm{err}`$. The maps $`g'_zU`$ are contractions that commute with the history, the query counter and a round's inputs, so errors that these tell apart stay orthogonal. We gather such errors into groups. Within a group squares add, also over $z$, and between groups norms add. There are four kinds of step.

1. *The cell $z$ is queried.* Lower classes fix a bad set of density $\varepsilon$, so $`\|\mathrm{err}\|^2\le6\varepsilon\Pr[z\text{ is queried}]`$ by K4a. The attacker's steps form $D$ groups by round, or $T$ by counter (S5). The challenger calls $z$ at most once in a history, so its steps form a single group, of total $6\varepsilon T_c$.
2. *One other input is queried.* The walk names at most one value for its tweak, so $`\|\mathrm{err}\|^2\le6p`$ for each $z$ in $\mathsf{Db}$. Grouping by counter gives $y$, or $r$ for the challenger's steps.
3. *A round queries $k$ inputs of a class $j$ below $z$, in its geometry.* We take the classes from the lowest, in all geometries at once. At each tweak $t$ that the walk names, let $Q_t$ say that its value has at most one match in $\mathsf{Db}$, with $Q_t=1$ for a tree value in $\mathsf{Hon}$. Two unqueried matches give $g_z=0$. With one, $Q_t$ allows no queried match, and with none it allows one. With $Q=\bigotimes Q_t\ge g_z$, (W) gives $`\|g_zU(1-g_z)Q\|^2\le13N_jkp`$. Also $`\|QU(1-Q)\|^2\le\sum_t\|(1-Q_t)U^*Q_t\|^2\le13kp`$, as we show below. The two domains are orthogonal, for a total of $13(N_j+1)kp$. Add norms over $j$, sum over at most $T_b$ cells $z$, and form $D$ groups.
4. *A run.* By (h3), $g_z$ changes only if one of at most $`N_{\rm pos}`$ named tree values is the new digest. These errors lie in $1-g_z$ and all earlier ones in $g_z$, so the runs form one group.

For the bound in case 3, fix a block, and let $k$ count the distinct inputs at $t$. If $Q_t$ allows no queried match, (U) gives $6kp$. Otherwise take a unit vector $\psi$ in $Q_t$, let $L_i$ say that cell $i$ matches, and put $`a_i=\|L_i\psi\|`$. Then $`\|L_iL_{i'}U^*\psi\|\le\sqrt{6p}(a_i+a_{i'})+6p`$, and $`(a_i+a_{i'})^2`$ sums over pairs to at most $2k$. So the norm is at most $\sqrt{12kp}+6kp/\sqrt2\le\sqrt{13kp}$, since $kp\le q\le2^{-11}$. ∎

### The simulator's cost

We count the running time of $B$ in the machine class $\mathrm X(T,D,T_c)$ from Section 2 of [the quantum tower theorem](tower-quantum-theorem.md), where a call to a private compressed oracle costs one unit, as do $g_u$ gates ($g$ there). We allow quantum-read memory, a 5-bit index to select the function called, and two more such oracles, for $H$ and for the answers of R0. Let the nonce be one 64-bit word at the same place in every grinding call, and let the cells of seed calls have $n$ bits.

On each call the router masks out the nonce and the output block's number, looks up the result, redirects the call, and undoes its work. That takes 7 rounds, and at most $2a_h+3n+215$ gates each way for inputs of $a_h$ bits: a copy ($a_h$), the lookup ($a_h+3n+6$), and reading and applying the masks. So for $A$ in $\mathrm X(T,D,T_c)$ and $m_V$ verified proofs, $B$ is in

```math
\mathrm X\big(c_BT,\ 7D+1,\ c_BT_c+N(t_S+3\cdot2^{g+8})+m_Vt_X\big),\qquad c_B=1+(4a_h+6n+430)/g_u.
```

At P1, where $n=256$ and $a_h=3n+58$, and with $g_u=2^{13}$, this gives $c_B\le1.65$. Here $t_S$ is the work of simulating an attempt. The sampler does part of the prover's work and stores an entry for each tweak, and [a count of the prover's steps](../../code/quantum-proofs/tower-quantum-theorem/work.py) gives $2^{30}$ units for the largest wallet shape at P1. So $t_S\le2^{31}$ at P1. For $2^{12}$ blocks the count is $2^{32.3}$ in P2 and $2^{31.8}$ in wide PD. At P1, with $N=2^{40}$ and $g=24$, the term $N(t_S+3\cdot2^{g+8})$ is [$2^{73.8}$ units](../../code/quantum-proofs/closing-atomic-runs/bounds.out) of classical work, most of it the cap on grinding. The work $t_X$ of verifying one proof and extracting from it, and the bundling of output blocks, are as in Theorem 4 of the quantum tower theorem.

The router's memory is addressed by the whole input. For proof calls it holds up to $`NN_{\rm pos}=2^{64}`$ entries of about 1,600 bits with their addresses, or $2^{74.6}$ bits, and the class charges nothing for its size. In class X, the final measurement of $H$ returns the pairs of the free calls themselves, where our $\mathsf{Db}$ may miss them. The two tables differ with probability at most $2T_cp$ (K4e), which adds to the error. In plain gates $B$ costs $`O(T(T+NN_{\rm pos}))`$, so no figure in gates follows for a reduction that runs $B$.

### Where it stops

Simulated proofs verify only against the routed oracle, so the theorem does not reach proofs that are verified inside a circuit, which computes the real hash. Corollary (i) also stays in the oracle game. The tower theorems pass between the real hash and an oracle by a hypothesis, IH, that they assume only for challengers without the trapdoor.

The provers must be the ones described. The variants with a fixed $a$, plain salts or recycled randomness ((a), (b) and (e) in Section 4.5 of the proof system) are not covered, and neither is repeated or weak randomness (with a seed, $\mathsf{os}$). The seeded bounds rest on $\mathsf{os}$ alone, since Step 1 fixes the stored seed with the rest of $C$'s randomness. So they hold if $C_0$ supplies the stored seed and shows it to $A$, and they gain nothing if it is secret.

A prover cannot be interrupted or observed during an attempt, or opened afterward. And since the database is measured once, the witnesses arrive only at the end of the game. For these two reasons Theorem T1 does not give universal composability.
