# Quantum rewinding for Kilian's protocol and interactive BCS in linearly many runs

In a hash-based proof, the prover commits to long strings with Merkle trees and opens only the few positions that the verifier asks for. With one string, this is [Kilian](https://doi.org/10.1145/129712.129782)'s protocol (STOC 1992). With several rounds it is *interactive BCS*, the interactive form of the compiler of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). When the hash is not modeled as a random oracle, the usual proof of soundness recovers the strings by *rewinding*: it reruns the prover on fresh challenges and writes the openings into a table. For a string of length $L$ and an error $\zeta$, this takes about $L/\zeta$ runs.

A quantum prover has only one copy of its state, and reading an opening disturbs it. [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334) overcame this for Kilian's protocol by repairing the state after each reading. [Chiesa et al.](https://eprint.iacr.org/2025/947) carried state repair over to interactive BCS with general vector commitments, at the cost of polynomially many runs and a security loss that grows with $L$. They ask whether the gap to the classical analysis can be narrowed.

This page narrows it with a reduction that never repairs anything. We keep the table in quantum registers, couple it weakly to the prover, and fill all of its positions together with a few precise measurements. For Merkle trees, the number of runs is linear in $L$, the loss grows with the depth of the trees rather than their size, and the verifier may choose its queries adaptively. The price is a large constant and a table in quantum memory. For the general vector commitments of Chiesa et al., the loss per round is also only logarithmic, but one part of the reduction then takes quadratically many runs.

All results here are about interactive protocols and quantum provers; [Chapter 12](../../12-quantum-proofs.md) gives the wider background.

## 1. The result and the idea

Behind the argument stands an *interactive oracle proof* (IOP), an idealized protocol in which the prover hands over the strings themselves. We turn a prover $P$ for the argument into a prover $P'$ for the IOP that is accepted nearly as often.

The loss is measured by how far the hash is from *collapsing*, [Unruh's](https://eprint.iacr.org/2015/361) quantum strengthening of collision resistance. A hash is collapsing if someone who has prepared a superposition of preimages of one digest cannot tell whether it has been measured. A Merkle opening is a chain of preimages from the root down to a symbol, and we call each of them a *link*.

**Theorem 1 (rewinding in linearly many runs).** Take a public-coin IOP with $r\ge 1$ rounds, total length $L$ and at most $t\ge 1$ adaptive queries to each string. Compile it with Merkle trees under a keyed hash $h$, with openings of at most $k$ links. Let $`0<\zeta\le 1`$ and $`J=\lceil\log_{5/4}(2rt/\zeta)\rceil`$. For every quantum prover $P$ whose initial state is fixed before the hash key, there is an IOP prover $P'$ that makes at most $1+320J^2rL/\zeta$ runs of $P$ or its inverse, such that for every set $\mathcal{G}$ of values of the key, the instance and the first root,

```math
\Pr[P'\text{ is accepted},\mathcal{G}]\ge\Pr[P\text{ is accepted},\mathcal{G}]-\zeta-\frac{1}{2}Jrk\,\mathrm{Clp}-\mathrm{Col}.
```

Here $\mathrm{Clp}$ and $\mathrm{Col}$ are the collapsing and collision advantages against $h$ of explicit programs that make at most $420J^2rL/\zeta$ runs.

We call the programs behind $\mathrm{Clp}$ *games*. The set $\mathcal{G}$ lets us restrict attention, for example to false instances. So the argument's soundness error is at most the IOP's plus these three terms, and the same goes for its knowledge error, if the IOP's extractor is straight-line or works against every quantum IOP prover, of any size and initial state (Section 5). The counts of runs are *strict*: they hold in every execution, not just on average.

### Charge for what is missing

To see the idea, take one round. We give the prover's state an *energy*, the expected cost of a run. A rejected run costs 1. An accepted run costs a penalty $\mu$ for each position that it opens and that the table lacks, up to a cap of 1.

At $\mu=\zeta/(2t)$, even an empty table adds at most $\zeta/2$ to the energy. At $\mu=1$, the energy is the probability that a run is rejected or opens a missing position, and that is what we need to keep low. So the plan is to raise $\mu$ from the first value to the second, while filling the table fast enough that the energy hardly grows.

The energy is an observable, and measuring an observable leaves its mean unchanged, however much it disturbs the state. So we arrange for a measurement of the energy to do the reading.

### One position, one box

Suppose that there is a single position, and that the prover always opens it to a value $m$ and is accepted. Give the position a *box*, a quantum register that starts in the empty state $|\bot\rangle$. Add to the energy a weak term, of strength $\gamma=\mu/7$, that swaps $|\bot\rangle$ with whatever value the prover opens. We can implement this without knowing $m$: run the prover, act on the box, and run the prover backward. The penalty goes on counting the position as missing, whatever the box holds. In the basis $|\bot\rangle,|m\rangle$, the energy is then

```math
\begin{pmatrix}\mu&\gamma\\ \gamma&\mu\end{pmatrix},
```

with eigenvectors $|\bot\rangle\pm|m\rangle$. Whichever one a measurement of the energy selects, the box is left half full. Now we measure the box. With probability $1/2$ we learn $m$, enter it in the table and stop paying for it, so the expected penalty has halved.

The same happens with many positions and any prover, as long as each position has only one valid opening. In an eigenvector, the weak term carries as much amplitude from "empty" to "filled" in each box as it carries back. So the runs below the cap that open a missing position find its box empty and filled with equal weight (Step 4 of Lemma 3 has the two-line computation). We measure the energy once, then measure all the boxes, and on average half of those runs' penalty disappears. The weak term can shift the energy by only a seventh of that penalty, which leaves enough to pay for multiplying $\mu$ by $5/4$. We call this an *epoch*. After $J$ epochs, $\mu$ has reached 1.

The cost lies in measuring the energy precisely enough. We use *phase estimation*, the standard quantum procedure that measures such a quantity to precision $\epsilon$ in about $1/\epsilon$ runs. Roughly, the halving works for a position whose share of the energy exceeds the precision of the measurement. At a precision of order $\zeta/(JL)$, the other positions carry only about $\zeta/J$ between them. So one epoch takes $O(JL/\zeta)$ runs, and all $J$ take $O(J^2L/\zeta)$.

Under a compressing hash, a position can have many valid openings, and the prover might hold a superposition of them. That breaks the balance, and most of the proof deals with it. We show that "empty" still outweighs "filled" by at most a factor of about 2.1, up to a small error, or else an efficient test tells measured openings from unmeasured ones. Such a test wins the collapsing game. The modest factor $5/4$ leaves room for this imbalance.

### A worked example

Take $r=1$, $L=2^{20}$, $t=128$, $k=21$ and $\zeta=2^{-20}$, so that $J=87$. The last two rows below concern general vector commitments, under the notion of collapsing that Chiesa et al. introduce, *collapse position binding* (Section 5). We compute the figures in [constants.py](../../code/quantum-proofs/quantum-kilian-rewinding/constants.py).

| Analysis | Property used | Advantages lost | Runs |
| --- | --- | --- | --- |
| Usual classical proof | binding | 1 | about $L/\zeta=2^{40}$ |
| Theorem 1 | collapsing hash | $Jk/2=2^{9.8}$, and one for collisions | $2^{61.2}$ for $P'$, $2^{61.6}$ for the games |
| [Chiesa et al.](https://eprint.iacr.org/2025/947) | collapse position binding | $L(t+5)=2^{27.1}$ | polynomially many |
| Corollary 4, at error $2\zeta$ | collapse position binding | $J/2+8=2^{5.7}$ | as in Theorem 1, but $2^{135}$ for one game, whose advantage counts eight times |

So the constants matter. Theorem 1 needs a hash that withstands programs making $2^{61.6}$ runs of the prover, and Corollary 4 says something at this size only for a commitment that withstands $2^{135}$. A Merkle tree with 256-bit digests does not, since a classical search finds a collision in about $2^{128}$ queries. With such digests, links have 512 bits and openings $b=512k$ bits, so in the circuit model each run of Theorem 1 also spends on the order of $L(t+b)=2^{33.4}$ gates on the table.

To turn runs into a width, let each run query the hash $c$ times, of which the verifier's share is at most $tk=2^{11.4}$. A game makes up to about $2^{61.2}$ runs before it hands over its preimage. So for a random function with $d$-bit outputs, the cubic bound (Lemma 6 of [the page on table filling](table-filling-extraction.md)) holds the collapsing term of Theorem 1 to about $Jk\,(2^{61.2}c)^3/2^d$. At $d=256$ this is $2^{-27.4}$ for $c=tk$, and it passes $\zeta$ at $c=2^{13.8}$ and 1 at $c=2^{20.5}$. Against classical provers, the birthday bound keeps the collision term of the usual proof below $\zeta$ up to $c=2^{78.5}$. To stay below $\zeta$ at $c=2^{64}$, our bound needs digests of 407 bits. These widths measure the loss of our reduction, and no attack stands behind them.

## 2. Model

### Collapsing

We use Definition 7 of [Unruh](https://eprint.iacr.org/2016/508), the keyed form of Definition 22 in [the earlier paper](https://eprint.iacr.org/2015/361). The game draws the key of $h$, and the attacker runs in two stages.

1. The *first stage* gets the key. It outputs a state, a register $\mathsf{M}$ and a classical digest, such that measuring $\mathsf{M}$ would give a preimage of the digest with probability 1.
2. In Game 1, the register $\mathsf{M}$ is now measured in the computational basis. In Game 2 it is left alone.
3. The *second stage* gets the state and $\mathsf{M}$, and outputs a bit.

The advantage is the absolute difference between the two probabilities of the output 1, taken over the key as well. We write $\mathrm{Clp}$ for the largest advantage among the programs that we build, and $\mathrm{Col}$ for the success probability of one collision finder. The theorem thus holds for every $h$, and an assumption is needed only to bound these two numbers. Since the proofs add signed differences, $\mathrm{Clp}$ may also be read as the advantage of a single program that picks its game at random.

Our programs often care about only one branch of a measurement. On the other branches they *idle*: they output a fixed preimage, and then the bit 0.

### The IOP and the argument

In round $i\le r$ of the IOP, the prover sends a string $f_i\in\Sigma^{\ell_i}$ and receives a challenge $\rho_i$, a uniform bit string. The lengths $\ell_i\ge 1$ are bounds fixed in advance, and $L=\sum_i\ell_i$. At the end, a deterministic verifier reads at most $t$ distinct positions of each string and decides. It may choose each position from the instance $x$, the challenges and all earlier answers.

In the argument, the prover sends $x$ and a root $`\mathrm{rt}_1`$, receives $\rho_1$, and so on up to $\rho_r$. Then it sends one opening for each query. An opening of position $p$ is a *chain* of at most $k$ links and at most $b$ bits. The first link is a preimage of the root. The position $p$ selects a part of each link, of which the next link is a preimage, and the last link holds the symbol. The number of links is fixed by $x$, $i$ and $p$. Hence two different chains for one root and position give a collision at the first link where they differ.

The verifier checks the chains and runs the IOP verifier on their symbols. This is interactive BCS, as in Construction 3.14 of [Chiesa et al.](https://eprint.iacr.org/2025/947), and it is Kilian's protocol if $r=1$. Two common refinements are covered. Batched openings that omit shared nodes expand into chains. A short message that is read whole may accompany $f_i$; it travels with the root, and $P'$ forwards it.

### The prover, and what a run costs

The prover $P$ is a list of unitaries $U_0,\ldots,U_r$, acting on any initial state that does not depend on the key. The first writes $x$ and $`\mathrm{rt}_1`$, and $U_i$ reads $\rho_i$ and writes the next message. Challenges and sent messages sit in registers of their own, which are then used only as controls. All our programs receive one copy of the initial state as advice, as in Definition 4.1 of Chiesa et al.

A *run* is one application of $U_i,\ldots,U_r$ or of its inverse, together with one reversible verification and the accesses to the table. One pass through $U_0,\ldots,U_r$ is also a run. Only the games need to control these unitaries by a qubit.

The counts of runs hold in any model of memory, but the cost of a run does not. For each string, a run reads $O(t)$ of the $\ell_i$ bits that say which positions are filled. It also acts on one of at most $L$ boxes, of $b+1$ qubits each. All these addresses are in superposition.

- With quantum memory that is addressable at one step per qubit, this adds $\tilde{O}(rt+b)$ steps to a run. Then $\mathrm{Clp}$ and $\mathrm{Col}$ are advantages of machines with such memory.
- In a circuit, a read costs the length of its table. A run then adds $O(L(t+b)+\log(1/\zeta))$ gates, on $\tilde{O}(Lb)$ more qubits. If the prover and verifier have $C$ gates, all the programs of Theorem 1 have size $O(J^2rL/\zeta)\cdot(C+L(t+b)+\log(1/\zeta))$.

We take one-qubit gates to be exact. With a finite gate set, let $S$ bound the size of the programs of Theorem 1, approximate each gate within $\zeta/(4JrkS)$, and let first stages also test their preimage. Times then grow by a factor polylogarithmic in $S/\zeta$. Each probability moves by at most $\zeta/(2Jrk)$, so the loss in Theorem 1 grows by less than $\zeta$.

### Operators that a circuit can use

We write $`X^{*}`$ for an adjoint, and $\alpha$ for the map that adds *clean* ancillas, in the state $|0\rangle$.

An *effect* is an operator $0\preceq X\preceq 1$. It describes a test that accepts $\chi$ with probability $\langle\chi|X|\chi\rangle$. We call it *realized* if $`X=\alpha^{*}Y\alpha`$ for a projector $Y$ about which we can reflect. The prover's acceptance is an example: to reflect, prepare the challenges in superposition, run the prover, flip the sign if the verifier accepts, and undo the rest. A weighted mean of realized effects is realized, by choosing a term in superposition.

More generally, an operator is *block-encoded* if it is $`\alpha^{*}W\alpha`$ for a unitary $W$ that we can apply. Products of such operators are block-encoded, on fresh ancillas, and so are linear combinations whose coefficients have absolute values summing to at most 1. A projector is block-encoded as the mean of the identity and a reflection.

## 3. Two tools

We need to measure an energy while doing as little else as possible, and to test whether a vector nearly satisfies a linear equation $B\chi=0$.

For the test we use $`F=\tau(B^{*}B+\tau)^{-1}`$, a soft projector on the kernel of $B$. It is close to 1 where $`B^{*}B`$ is well below $\tau$, and close to 0 where it is well above. Its virtue is that we can bound it without knowing the spectrum of $B$. To show that $F$ is large on $\chi$, we exhibit a vector $\chi'$ that overlaps $\chi$ and is nearly in the kernel. To show that $F$ is small, we write $\chi$ approximately as $`B^{*}\xi`$ for a short $\xi$.

**Lemma 1 (soft projector).** Let $B$ be a linear map, $\tau>0$ and $`F=\tau(B^{*}B+\tau)^{-1}`$. For all $\chi,\chi'$ in the domain of $B$ and all $\xi$ in its target,

```math
2\mathrm{Re}\langle\chi'|\chi\rangle-\Vert\chi'\Vert^2-\Vert B\chi'\Vert^2/\tau\ \le\ \langle\chi|F|\chi\rangle\ \le\ \Vert\chi-B^{*}\xi\Vert^2+\tau\Vert\xi\Vert^2.
```

*Proof.* The left side equals $\langle\chi|F|\chi\rangle-\Vert F^{-1/2}(\chi'-F\chi)\Vert^2$. This gives the first inequality, with equality at $\chi'=F\chi$. For every $\chi'$, the right side minus the left side is $`\Vert\chi-B^{*}\xi-\chi'\Vert^2+\Vert\tau\xi-B\chi'\Vert^2/\tau\ge 0`$. Taking $\chi'=F\chi$ gives the second. ∎

Both procedures are built from two reflections. For a realized effect $`X=\alpha^{*}Y\alpha`$, put

```math
\mathrm{Rot}=(2\alpha\alpha^{*}-1)(1-2Y).
```

By Jordan's lemma, this acts as a rotation in separate planes. Let $\chi$ be a unit eigenvector of $X$, with eigenvalue $\sigma=\sin^2\theta$. The span of $\alpha\chi$ and $Y\alpha\chi$ is invariant under both projectors; it is a plane, or a line if $`\sigma\in\{0,1\}`$. There $\mathrm{Rot}$ has eigenvalues $\exp(\pm 2i\theta)$, and $\alpha\chi$ has equal weight on the two. Orthogonal eigenvectors give orthogonal planes. So estimating the phase of $\mathrm{Rot}$ estimates $\sigma$.

We count cost in *calls*. A call is a controlled $\mathrm{Rot}$, or a measurement of $Y$ or of $`\alpha\alpha^{*}`$. A *history* is the list of all the outcomes of a procedure, and the procedure *returns* if it ends with its ancillas clean again.

**Lemma 2 (Test and Dephase).** Let $X$ be a realized effect.

(a) For $\tau>0$, a procedure Test makes at most $1+3/\sqrt{\tau}$ calls, and accepts with an effect between $F=\tau(X+\tau)^{-1}$ and $1.03F$.

(b) Let $\frac{1}{4}\preceq X\preceq\frac{3}{4}$, let $n\ge 2$ be a power of two, and let $n_0\ge 1$. A procedure Dephase makes at most $n+2n_0$ calls, outputs an estimate $e$, and returns except with probability at most $(3/4)^{n_0}$. Each returning history applies a function of $X$ to the state, and the squared moduli of these functions sum to at most 1. On an eigenvector with eigenvalue $\sigma$, the mean of $(e-\sigma)^2$ is at most $\pi^2/(4n^2)$.

*Proof.* Both procedures prepare a counter $j$ in superposition and apply $\mathrm{Rot}^j$. They differ in the counter's amplitudes, which are called the *window*.

(a) Test uses a geometric window. Let $\lambda\in(0,1)$ solve $(1-\lambda)^2=4\lambda\tau$, and let $n'$ be least with $\lambda^{n'}\le\exp(-5)$. Prepare the state proportional to $`\sum_{j<n'}\lambda^{j/2}|j\rangle`$, apply $\mathrm{Rot}^j$, and accept if the counter is still in that state. With $z=\exp(2i\theta)$, this happens with probability

```math
\Big|\frac{1-\lambda}{1-\lambda z}\Big|^2\,\Big|\frac{1-\lambda^{n'}z^{n'}}{1-\lambda^{n'}}\Big|^2.
```

The first factor is $\tau/(\tau+\sigma)$, because $|1-\lambda z|^2=(1-\lambda)^2+4\lambda\sigma$. The second lies between 1 and $`\coth^2(5/2)<1.03`$. Since $`\ln(1/\lambda)=2\,\mathrm{arsinh}\sqrt{\tau}`$, the number of calls is $`n'-1<2.5/\mathrm{arsinh}\sqrt{\tau}`$, which is within the stated bound.

(b) Dephase uses a sine window. Prepare the amplitudes $v_j=\sqrt{2/n}\sin(\pi j/n)$ for $`j<n`$, apply $\mathrm{Rot}^j$, and measure the counter in the Fourier basis. On the outcome $y$, put $e=\sin^2(\pi y/n)$.

Multiplying by $\exp(2\pi iy/n)$ shifts $j$ cyclically, and $v_0=v_n=0$. So on either eigenvalue of $\mathrm{Rot}$, the mean of $|\exp(2\pi iy/n)-\exp(\pm 2i\theta)|^2$ is $`\sum_j(v_{j+1}-v_j)^2=4\sin^2(\pi/(2n))`$. The real parts of the two exponentials differ by $2|e-\sigma|$, which gives the bound on the error.

The state is now somewhere in its plane. To return, measure $Y$ and $`\alpha\alpha^{*}`$ in turn, at most $n_0$ times, until the latter gives 1. Each turn succeeds with probability $\sigma$ or $1-\sigma$, and both are at least $1/4$. Success leaves a multiple of $\alpha\chi$ whose coefficient depends only on $\sigma$ and the history. ∎

## 4. Filling a table

We state the central lemma abstractly, so that it serves every round of the argument and the corollaries too. Suppose that a program has so far produced some classical *outcomes* and a state, of total weight at most 1. The setting has four parts.

- **The rest of the interaction** is an isometry $\iota$ on the whole state space, given by a unitary applied to clean ancillas. For an operator $X$ on its target, we write $`\hat{X}=\iota^{*}X\iota`$.
- **The accepted transcripts** $\omega$ have mutually orthogonal projectors $`V_{\omega}`$ on that target, and $\omega$ can be written to a register coherently. With $`V=\sum_{\omega}V_{\omega}`$, the mean of $\hat{V}$ is the probability of acceptance.
- **The positions** number $N$, and each $\omega$ *opens* at most $t$ of them, where $1\le t\le N$. Its *value* $\omega[p]$ at such a position is a chain of at most $k$ links, whose first digest is fixed by the outcomes and $p$. A *table* $\mathrm{tb}$ fills some positions with values. We write $V^{\mathrm{tb}}$ for the sum of those $`V_{\omega}`$ whose opened positions are all filled, whether or not the values agree.
- **A further quantity** $H$ is to be kept low as well. Either $H=0$ and $\nu=0$, or $H/\nu$ is a realized effect. Section 5 takes $H=0$, and a first reading can too.

The operators may depend on the outcomes, but the numbers $N$, $t$, $k$ and $\nu$ do not. The expectation $\mathbf{E}$ sums over histories by their weight, and $\langle\cdot\rangle$ is the mean in the normalized state. The lemma says that we can fill a table so that afterward, the prover is accepted *within the table* about as often as it was accepted at all.

**Lemma 3 (fill).** Let $`0<\zeta\le 1`$ and $`J=\lceil\log_{5/4}(2t/\zeta)\rceil`$. A procedure Fill makes at most $(160+132\nu)J^2N/\zeta$ calls, each of which costs $\iota$, its inverse and one reflection for $H$. Fill either *stops*, or outputs a state and a table whose entries are values $\omega[p]$. For every set $\mathcal{G}$ of earlier outcomes,

```math
\mathbf{E}\big[1_{\mathcal{G}}\big(1_{\text{stop}}+1_{\text{no stop}}\langle H+1-\hat{V}^{\mathrm{tb}}\rangle_{\text{after}}\big)\big]\le\mathbf{E}\big[1_{\mathcal{G}}\langle H+1-\hat{V}\rangle_{\text{before}}\big]+\zeta+\frac{1}{2}Jk\,\mathrm{Clp}.
```

The games that define $\mathrm{Clp}$ run the earlier program and part of Fill, apply $\iota$, and add one Test of at most $1+63(\nu+\frac{3}{2})JN/\zeta$ calls, each of twice the cost. Until it stops, Fill preserves every subspace that is invariant under $H$ and all the $`\hat{V}_{\omega}`$.

*Proof.* The proof takes six steps. The first three follow the idea of Section 1, and the last three deal with positions that have many valid openings.

### Step 1: raise the penalty in epochs

Start with the empty table. Let $\mathrm{emp}(\omega)$ count the empty positions that $\omega$ opens. The cost of a run at penalty $\mu$ is the operator

```math
\mathrm{Pen}_{\mu}=1-V+\sum_{\omega}\min(1,\mu\,\mathrm{emp}(\omega))V_{\omega}.
```

At $\mu=\zeta/(2t)$ it is at most $1-V+\zeta/2$, and at $\mu\ge 1$ it equals $1-V^{\mathrm{tb}}$. We go from one to the other in $J$ *epochs*, each of which enlarges the table and passes from some $`\mu<1`$ to $5\mu/4$. An epoch's *cost* is its probability of stopping, plus the growth in the mean of $H+\widehat{\mathrm{Pen}}$. It suffices to show that each costs at most $`\zeta/(2J)+\frac{1}{2}k\,\mathrm{Clp}`$.

Fix an epoch, and put

```math
\gamma=\frac{\mu}{7},\qquad\delta=\frac{\zeta}{3J\mu N},\qquad g=\gamma\sqrt{\delta},\qquad\nu'=\nu+\frac{8}{7}.
```

Here $\gamma$ is the strength of the coupling, $\delta$ is the weight that we can afford to neglect at each position, and $\nu'$ bounds the coupled energy. Since $J\ge 4$ and $\mu\ge\zeta/(2N)$, we have $\delta\le 1/6$.

### Step 2: couple the boxes and dephase

Call $\omega$ *active* if it is below the cap, so that $`\mu\,\mathrm{emp}(\omega)<1`$. Let $V'$ be 1 minus the sum of the active $`V_{\omega}`$. For each empty position $p$, let $`D_{p,m}`$ sum the active $`V_{\omega}`$ with $\omega[p]=m$, and let $`D_p=\sum_mD_{p,m}`$. Then $`\mathrm{Pen}_{\mu}=V'+\mu\sum_pD_p`$.

Give each empty position a box, with basis $|\bot\rangle$ and the values $|m\rangle$. The coupled energy is

```math
H'=H+\hat{V}'+\mu\sum_p\hat{D}_p+\gamma\sum_{p,m}\hat{D}_{p,m}\otimes(|m\rangle\langle\bot|+|\bot\rangle\langle m|)_p.
```

Only the last sum, the *coupling*, looks at the boxes.

Although these sums run over all positions, an active transcript meets fewer than $1/\mu$ of them. This lets us realize $\frac{7}{8}(H'-H)$ by the following test. Apply $\iota$. On $V'$, accept with probability $7/8$. On an active $\omega$, choose one of the empty positions $p$ that it opens, with amplitude $\sqrt{\mu}$ each, and reject on the remaining amplitude. Then accept with probability 1 if that box is in the state $|\bot\rangle+|\omega[p]\rangle$, with $3/4$ on $|\bot\rangle-|\omega[p]\rangle$, and with $7/8$ on the states orthogonal to both. It follows that $H'/\nu'$ and $\frac{1}{4}+H'/(2\nu')$ are realized, as weighted means.

The epoch starts with empty boxes and runs Dephase for $\frac{1}{4}+H'/(2\nu')$. It takes the least power of two $n\ge 66\nu'JN/\zeta$, and the least $n_0$ with $(3/4)^{n_0}\le\zeta/(9J)$. If Dephase does not return, Fill stops. Otherwise it measures the boxes and enters what they hold in the table.

The count of calls follows from $`n<132\nu'JN/\zeta`$ and $2n_0\le 9JN/\zeta$. A history of the epoch applies a function of $H'$ and then a projector on the boxes. This gives the claim about invariant subspaces. It also shows that a box takes only values with $`D_{p,m}\ne 0`$, so every entry is some $\omega[p]$.

Now fix the earlier outcomes and a pure input of weight 1. Let $\Xi$ be the vector of a returning history, before the boxes are measured. Let $e'$ be the estimated energy, $2\nu'(e-\frac{1}{4})$ clipped to $[0,\nu']$, and let $s=(e'-H')\Xi$ be the residual. By Lemma 2(b), $\Xi$ is nearly an eigenvector: summing over histories,

```math
\sum\Vert s\Vert^2\le(\pi\nu'/n)^2\le(\gamma\delta)^2.\qquad(1)
```

### Step 3: balance the energy

Fix a position $p$ and drop it from the notation. Split $\Xi$ by the content of that box, as $`\Xi=\chi_{\bot}|\bot\rangle+\sum_m\chi_m|m\rangle`$, with the other boxes inside the $\chi$. Put

```math
\psi_m=D_m\iota\chi_{\bot},\qquad\psi'_m=D_m\iota\chi_m,\qquad\psi=\sum_m\psi_m,\qquad\psi'=\sum_m\psi'_m.
```

In $\psi_m$ the prover opens $m$ and the box is empty. In $`\psi'_m`$ it opens $m$ and the box holds $m$. Summing over positions and histories gives three weights:

```math
a_{\bot}=\sum\Vert\psi\Vert^2,\qquad a_{=}=\sum\Vert\psi'\Vert^2,\qquad a_{\ne}=\sum\sum_m\Vert D\iota\chi_m-\psi'_m\Vert^2.
```

They count the opened positions whose box is empty, holds the opened value, or holds another value. Together they make up the mean of $`\sum_p\hat{D}_p`$.

With empty boxes the coupling has mean zero, so the mean of $H'$ starts at $`\langle H+\widehat{\mathrm{Pen}}_{\mu}\rangle`$. Summed over the returning histories, it does not grow, since $H'\succeq 0$ and the squared functions of Lemma 2(b) sum to at most 1. Afterward the coupling can be negative, but not by much: its mean at $p$ is $2\gamma\mathrm{Re}\langle\psi'|\psi\rangle\ge-\gamma(\Vert\psi\Vert^2+\Vert\psi'\Vert^2)$. So

```math
\langle H+\widehat{\mathrm{Pen}}_{\mu}\rangle_{\text{before}}\ge\mathbf{E}\langle H+\hat{V}'\rangle_{\text{after}}+\mu\Big(\frac{6}{7}(a_{\bot}+a_{=})+a_{\ne}\Big).
```

Measuring the boxes commutes with $H$ and the $`\hat{V}_{\omega}`$. An active transcript then pays only for the boxes that stayed empty, so the new penalty has mean at most $`\mathbf{E}\langle\hat{V}'\rangle+\frac{5}{4}\mu a_{\bot}`$. Apart from stops, the epoch therefore costs at most $\mu$ times

```math
\frac{5}{4}a_{\bot}-\frac{6}{7}(a_{\bot}+a_{=})-a_{\ne}.\qquad(2)
```

If $`a_{\bot}=a_{=}`$, this is at most zero. The only danger is that most boxes stay empty.

### Step 4: a test that notices empty boxes

Let $\Delta$ be $e'-H'$ without the coupling at $p$, so that it ignores this box. Split by the content of the box, the equation $s=(e'-H')\Xi$ reads

```math
\Delta\chi_{\bot}=\gamma\iota^{*}\psi'+s_{\bot},\qquad\Delta\chi_m=\gamma\iota^{*}\psi_m+s_m.\qquad(3)
```

Suppose for a moment that $s=0$ and there is only one value $m$. The first equation gives $`\langle\chi_m|\Delta|\chi_{\bot}\rangle=\gamma\Vert\psi'\Vert^2`$, and the second gives $\gamma\Vert\psi\Vert^2$ for the same number. These are the equal weights of Section 1.

With many values, the first equation speaks of a superposition over $m$, and the second of each $m$ by itself. That is just the difference between an unmeasured and a measured opening. So we turn the first equation into a test, and use the second to limit how often a measured opening can pass it. Put $\nu''=\nu+\frac{3}{2}$ and

```math
B(\varphi_1,\varphi_2,\varphi_3)=(g\varphi_1-\gamma D\iota\varphi_3,\ g\iota^{*}D\varphi_2-\Delta\varphi_3)/\nu'',
```

where $\varphi_1$ and $\varphi_2$ lie in the target of $\iota$, and $\varphi_3$ in its domain. The map $B$ encodes the first equation, and $`B^{*}`$ encodes the second. Neither depends on $m$.

If $s=0$, then $`(\psi,\psi',\sqrt{\delta}\chi_{\bot})`$ is in the kernel of $B$, so $(\psi,\psi',0)$ is close to the kernel. Each $(\psi_m,-D\iota\chi_m,0)$ is in the range of $`B^{*}`$, and so is orthogonal to the kernel. If the box is nearly always empty, that vector is nearly $`(\psi_m,\psi'_m,0)`$, which is what a measurement of $m$ leaves. The measurement then knocks the state out of the kernel, and Test notices.

To make this exact, put $\tau=(\gamma\delta/\nu'')^2$ and $`F=\tau(B^{*}B+\tau)^{-1}`$. Let $\mathrm{rej}$ be the weight with which Test for $F$ rejects $(\psi,\psi',0)$, and let $\mathrm{rej}'$ be that weight when $m$ is measured first. Both are summed over positions and histories, so they can be as large as $1/\mu$.

*Unmeasured.* By (3), the vector $`\chi'=(\psi,\psi',\sqrt{\delta}\chi_{\bot})`$ has $`B\chi'=(0,-\sqrt{\delta}s_{\bot})/\nu''`$, so $`\Vert B\chi'\Vert^2/\tau=\Vert s_{\bot}\Vert^2/g^2`$. The left side of Lemma 1 gives

```math
\mathrm{rej}\le u,\qquad\text{where }u=\sum\big(\delta\Vert\chi_{\bot}\Vert^2+\Vert s_{\bot}\Vert^2/g^2\big).
```

*Measured.* The pieces are now $`(\psi_m,\psi'_m,0)`$. By (3), the vector $\xi=(\nu''/g)(\psi_m,-\chi_m)$ has $`B^{*}\xi=(\psi_m,-D\iota\chi_m,s_m/g)`$, and $\tau\Vert\xi\Vert^2=\delta(\Vert\psi_m\Vert^2+\Vert\chi_m\Vert^2)$. We use the right side of Lemma 1 with $\frac{2}{3}\xi$. The piece minus $`\frac{2}{3}B^{*}\xi`$ is

```math
\Big(\frac{1}{3}\psi_m,\ \ \frac{5}{3}\psi'_m+\frac{2}{3}(D\iota\chi_m-\psi'_m),\ \ -\frac{2}{3}s_m/g\Big),
```

and the two terms in the middle are orthogonal. Let $u'$ be the sum of $\tau\Vert\xi\Vert^2+\Vert s_m\Vert^2/g^2$ over values, positions and histories. Since Test accepts with an effect of at most $1.03F$, the weight that it accepts is

```math
a_{\bot}+a_{=}-\mathrm{rej}'\le 1.03\Big(\frac{1}{9}a_{\bot}+\frac{25}{9}a_{=}+\frac{4}{9}a_{\ne}+\frac{4}{9}u'\Big).
```

Rearranged, this says $`1.862a_{=}\ge 0.885a_{\bot}-0.458(a_{\ne}+u')-\mathrm{rej}'`$, which is the factor of about 2.1 promised in Section 1. Multiplying by $6/(7\cdot 1.862)$ bounds (2):

```math
\frac{5}{4}a_{\bot}-\frac{6}{7}(a_{\bot}+a_{=})-a_{\ne}\le 0.211u'+0.461\,\mathrm{rej}'.\qquad(4)
```

### Step 5: the collapsing games

Collapsing says that $\mathrm{rej}'$ cannot be much larger than $\mathrm{rej}$. To use it, we need a first stage that prepares $(\psi,\psi',0)$. Guessing $p$ would lose a factor of $N$, so we let the transcript choose the position.

1. Run the whole program up to $\Xi$, and apply $\iota$.
2. Add an index $`1\le q<1/\mu`$, with amplitude $\sqrt{\mu}$ each, and idle on the remaining amplitude.
3. Keep the branch in which $\omega$ is active, opens a $q$-th empty position $p$, and finds $\bot$ or $\omega[p]$ in that box.
4. Move this last alternative to a three-valued register, which indexes the three components of the domain of $B$, and reset the box.
5. Write down $p$, erase $q$, which $\omega$ and $p$ determine, and measure $p$.

This leaves $\sqrt{\mu}(\psi,\psi',0)$. We now measure the chain $\omega[p]$ one link at a time, from the root down. In game $j\le k$, the first stage has also measured the links before link $j$, so the digest of link $j$ is classical. It copies link $j$ to $\mathsf{M}$ and passes on all its outcomes, or idles if the chain is shorter. The second stage erases $\mathsf{M}$, runs Test and outputs 1 on rejection. The $k$ differences telescope, so on average over all earlier outcomes,

```math
\mathbf{E}[\mu\,\mathrm{rej}']\le\mathbf{E}[\mu\,\mathrm{rej}]+k\,\mathrm{Clp}.\qquad(5)
```

We must still check that the second stage can run Test, which needs $`B^{*}B`$ to be realized. View the domain of $\iota$ as the clean part of its target, and let $B$ vanish on the rest of $\varphi_3$; this does not change $F$ on our vectors. Then $D\iota$ and $`\iota^{*}D`$ are block-encoded. The effect $(e'-\Delta)/\nu'$ is realized like $H'/\nu'$, but with probability $7/8$ on every state of the box at $p$. For that realization,

```math
\Delta=(e'-\nu'/2)+(\nu'/2)\,\alpha^{*}(1-2Y)\alpha.
```

The coefficients in $\nu''B$ thus sum to at most $\nu'+\gamma+2g\le\nu''$, and $`B=\alpha^{*}W\alpha`$ is block-encoded. Hence $`B^{*}B=\alpha^{*}(W^{*}\alpha\alpha^{*}W)\alpha`$ is realized, at two uses of $W$ per call. All the terms of $W$ share one controlled use of the unitary of $\iota$, then apply $D$ or the middle of the reflection, and then share one controlled inverse. So a call of this Test costs twice as much as a call of Fill.

### Step 6: add up

By (2) and (4), for each earlier outcome the epoch costs at most $`\zeta/(9J)+\mu(0.211u'+0.461\,\mathrm{rej}')`$. These terms are nonnegative, so we may drop $`1_{\mathcal{G}}`$ from them and apply (5). As $`0.461<\frac{1}{2}`$ and $\mathrm{rej}\le u$, this costs at most $`\frac{1}{2}k\,\mathrm{Clp}`$ and leaves $\mu(0.461u+0.211u')$. By (1), each position's share of the sum in parentheses is at most

```math
0.672\,\delta\sum\Vert\Xi\Vert^2+0.461\sum\Vert s\Vert^2/g^2\le 1.133\,\delta.
```

Over $N$ positions, and with the stops, the total is $`1.133\mu\delta N+\zeta/(9J)<\zeta/(2J)`$. ∎

Two things make the bound good. One dephasing serves all positions, so the calls are linear in $N$. And a game tests one of the few positions that the state itself opens, so the loss has no factor $N$.

The proof gives a little more than the statement. Every share of $\zeta$ is charged to an input of weight 1, so $\zeta$ may be multiplied by the total weight of the earlier outcomes. The last term may be replaced by $0.461$ times the sum of the signed differences of the $Jk$ games. Fill makes at most $J(n+2n_0)$ calls, and the games of epoch $i$ make only $i(n+2n_0)$ of them before Test.

The collapsing term cannot be dropped from the lemma. Take a prover with a single state, from which each run prepares a uniform superposition of $K$ colliding values for one position. The coupling then has strength only $\gamma/\sqrt{K}$. Once $\sqrt{K}$ is large against $1/\delta$, Dephase cannot resolve it, and the box stays empty.

## 5. Proof of Theorem 1, and corollaries

The IOP prover fills a table before each challenge, and sends that table as its string.

*Proof of Theorem 1.* The prover $P'$ draws the key, runs $U_0$, and measures $x$ and $`\mathrm{rt}_1`$, which decides whether $\mathcal{G}$ holds.

For round $i$, we set up Lemma 3 as follows. The isometry $\iota_i$ adds $\rho_i,\ldots,\rho_r$ in uniform superposition and applies $U_i,\ldots,U_r$. The transcripts $\omega$ are the accepted contents of all the challenge and message registers that extend the outcomes so far, and the $`V_{\omega}`$ are their basis projectors. The positions are the $N=\ell_i$ positions of $f_i$. A transcript opens those that the verifier reads on it, with its chains as values. Let $`V_{<i}`$ sum the $`V_{\omega}`$ whose positions in the earlier strings are all filled.

In round $i$, $P'$ runs Fill on the transcripts in $`V_{<i}`$, with $H=0$, error $\zeta/r$ and at most $\min(t,\ell_i)$ opened positions. This takes at most $J$ epochs. It sends the string $f_i$ of recorded symbols, with a default symbol elsewhere. Then it receives $\rho_i$, applies $U_i$ and measures the next message. After a stop, it sends default strings.

We track the probability of failure by a potential. Just before the $i$-th Fill, and at the end with $`\iota_{r+1}=1`$, put

```math
\mathrm{Pot}_i=\mathbf{E}\big[1_{\mathcal{G}}\big(1_{\text{stopped}}+1_{\text{running}}\langle 1-\iota_i^{*}V_{<i}\iota_i\rangle\big)\big].
```

It starts at $`\mathrm{Pot}_1=\Pr[\mathcal{G},P\text{ is rejected}]`$. Fill leaves the measured registers alone, by the last clause of Lemma 3, and turns $`V_{<i}`$ into $`V_{<i+1}`$ at the cost stated there. Drawing $\rho_i$ and measuring the next message costs nothing. These registers are only controls, so it is the same as measuring them after $\iota_i$, and $`V_{<i+1}`$ is diagonal in them. Hence

```math
\mathrm{Pot}_{r+1}\le\mathrm{Pot}_1+\zeta+\frac{1}{2}Jrk\,\mathrm{Clp}.
```

With probability $`\Pr[\mathcal{G}]-\mathrm{Pot}_{r+1}`$, the event $\mathcal{G}$ holds and the final transcript $\omega$ lies in $`V_{<r+1}`$, so that every position it opens is in a table. The entries are valid chains, so if a chain of $\omega$ differs from its entry, we hold a collision. Otherwise the IOP verifier, reading $f_1,\ldots,f_r$, repeats the queries and answers of $\omega$ by induction, and accepts.

A call of Fill is two runs, and a call of Test is four. With $J\ge 4$, this gives the constants 320 and 420. ∎

**Adaptive verifiers.** The queries to one string may depend on answers from a later string, to which the prover has not yet committed. Measuring such queries could disturb the prover in a way that collapsing does not excuse. For this reason [Chiesa et al.](https://eprint.iacr.org/2025/947) treat *semi-adaptive* verifiers, which have no such dependence, and leave the general case open (their Remark 2.1). Fill never measures a query. It measures boxes, and the energy accounts for that. The games do measure $p$, but they do so in Game 1 and Game 2 alike.

**Unequal rounds.** When the strings differ in length, it pays to give the longer ones more of the error. Let $\Lambda=\sum_i\sqrt{\ell_i}$, and give round $i$ the error $\zeta\sqrt{\ell_i}/\Lambda\ge\zeta/\Lambda$. In the counts of runs, $rL$ then becomes $\Lambda^2\le rL$. In exchange, $\Lambda$ replaces $r$ inside $J$, both in the runs and in the loss. If the lengths halve in each round, $`\Lambda^2<6L`$.

### Soundness and knowledge

Write $`\mathrm{err}=\zeta+\frac{1}{2}Jrk\,\mathrm{Clp}+\mathrm{Col}`$ for the loss in Theorem 1.

**Corollary 1 (soundness).** If no prover makes the IOP verifier accept a false $x$ with probability above $\varepsilon$, then $\Pr[x\text{ false},P\text{ is accepted}]\le\varepsilon+\mathrm{err}$, even if $x$ is chosen after the key.

*Proof.* Let $\mathcal{G}$ be "$`x`$ is false". ∎

This uses only the IOP's plain soundness, and no round-by-round property. If all sizes are polynomial and $h$ is collapsing against circuits with quantum advice, the error is $\varepsilon$ plus a negligible term. Indeed, $\zeta$ can be any inverse polynomial, and $\mathrm{Col}$ is negligible because putting a collision in superposition gives a collapsing advantage of $\mathrm{Col}/2$ (Lemma 24 of [Unruh](https://eprint.iacr.org/2015/361)).

An IOP extractor is *straight-line* if it works from one execution. It is *rewinding* if it gets $x$ and one copy of the prover's state after $x$, and may apply the prover's unitaries and their inverses. The second kind is the one in the definition of knowledge soundness for IOPs by [Chiesa et al.](https://eprint.iacr.org/2025/947)

**Corollary 2 (knowledge).** (a) Let a straight-line $\mathrm{Ext}$ take $x$, the strings and the challenges. Suppose that for every IOP prover, the probability that the verifier accepts and $\mathrm{Ext}$ outputs no witness is at most $\kappa$. Let $U_r$ also write a bit $\beta$, the result of any efficient test of the transcript and the state. Then $P'$ with $\mathrm{Ext}$ outputs a witness and an accepted transcript with $\beta=1$, and $\mathcal{G}$ holds, with probability at least

```math
\Pr[P\text{ is accepted},\beta=1,\mathcal{G}]-\kappa-\mathrm{err}.
```

(b) Let $\mathrm{Ext}$ be rewinding. Suppose that for every quantum IOP prover, of any size and with any initial state, the probability that $\mathrm{Ext}$ outputs a witness for $x$ is at least the probability of acceptance minus $\kappa$. Then $\mathrm{Ext}$ applied to $P'$ outputs a witness, and $\mathcal{G}$ holds, with probability at least $\Pr[P\text{ is accepted},\mathcal{G}]-\kappa-\mathrm{err}$. Each use of a unitary of $P'$ costs at most $1+320J^2rL/\zeta$ runs of $P$.

*Proof.* (a) In the proof of Theorem 1, take only the transcripts with $\beta=1$.

(b) Split $P'$ after its first step, in which it takes the key, runs $U_0$ and measures $x$ and $`\mathrm{rt}_1`$. Make each later round a unitary: a measurement becomes a copy to a fresh register, and the calls after a return or a stop are switched off by controls. The counts of calls are strict, so this is a circuit of fixed size, and the strings that it writes are distributed as before. For each value of the key, $x$ and $`\mathrm{rt}_1`$, the rest of $P'$ is an IOP prover for that $x$, whose initial state is the one that the first step leaves. Apply the hypothesis to it, and average over the values in $\mathcal{G}$. The extractor then succeeds on $\mathcal{G}$ with probability at least $\Pr[P'\text{ is accepted},\mathcal{G}]-\kappa$, and Theorem 1 bounds the first term. ∎

Both extractors depend on $\zeta$, and the first also on the test. Beyond $x$ and $`\mathrm{rt}_1`$, the transcript in (a) need not be distributed like a real one.

### Other vector commitments

Lemma 3 uses the form of the values only in its games, where it measures a chain link by link. If a commitment's collapsing game measures a whole value at once, the same proof works with $k=1$. We take commitments to be complete, so that a game can idle by sending an honest commitment and opening.

One such game is Definition 6.1 of [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334). The attacker sends a classical commitment and a classical set $Q$ of positions, together with registers that hold symbols and proofs. These are verified, and then either measured or not.

**Corollary 3 (separate openings).** Take a vector commitment that opens each position separately. Then Theorem 1 holds with $k=1$, where $\mathrm{Clp}$ is the advantage in that game for single positions $`Q=\{p\}`$, and $\mathrm{Col}$ is the probability of finding valid openings of one position to two symbols.

*Proof.* A value is a symbol with its proof, and one game measures both. At the end, only the symbols are compared. ∎

*Collapse position binding*, Definition 4.1 of [Chiesa et al.](https://eprint.iacr.org/2025/947), does not let us measure the proof. The attacker names a commitment and one position, and sends a superposition of valid openings that contain that position. Only the symbol there is either measured or not.

For Lemma 4 and Corollary 4, the argument uses any vector commitment, under one key and with one proof for each string. Every string has at least $t$ positions. The verifier pads its queries to exactly $t$ positions of each, and accepts only an opening of those positions. The games are those of collapse position binding, for that number of opened positions. We run $P'$ with bare symbols as values, in at most $R=1+320J^2rL/\zeta$ runs.

The tables fill as before, but the last step of the proof fails. A box holds no proof, so a final opening that disagrees with the table does not by itself violate binding. The missing proof did exist, however: a box can be filled only at a moment when the prover's registers hold a valid opening to its symbol. So we run the reduction backward and search for that moment by amplitude amplification. A program that can move coherently between openings to two different symbols can put them in superposition, and then notice if the symbol is measured.

**Lemma 4 (differing symbols).** In this setting, let $w$ be the probability that $P'$ does not stop, the final $\omega$ lies in $`V_{<r+1}`$, and some symbol of $\omega$ differs from its entry. Then $`w\le\zeta+8\,\mathrm{Clp}'`$, where $\mathrm{Clp}'$ is the advantage against collapse position binding of one program that makes at most $6R^2/\sqrt{\zeta}$ runs.

*Proof.* **One circuit.** Fix the key, and make $P'$ unitary. Challenges are prepared in superposition, a measurement becomes a copy to a fresh register, and the calls after a return or a stop are switched off by controls. Each position keeps one box through all epochs, and the table is the latest copy of the boxes. Let $\Phi$ be the final state.

The projector realized in round $i$ has the form $`W^{*}Y_0W`$, where $W$ applies the unitary of $\iota_i$, prepares ancillas and ignores the boxes. So a call that uses it can change a box only in one *step* $S=1-2Y_0\otimes Y_1$, between $W$ and $`W^{*}`$. Here $Y_1$ is a projector on control qubits, or on the qubit that records a measurement. Let round $i$ have $T_i$ steps and let $T=\sum_iT_i$, so that $2T+1\le R$.

**When was the box filled?** Fix a position $p$ of string $i$, and let $j\le T_i$ index the steps of round $i$. Let $\Pi_p$ project on the event that, for the table at step $j$, the transcript $\omega$ is active, $p$ is the chosen position, and its box holds $\bot$ or $\omega[p]$. These projectors are orthogonal for different $p$, and $S_j$ commutes with them. Switching the step off on $\Pi_p$ gives a unitary $`S'_j=\Pi_p+S_j(1-\Pi_p)`$. It commutes with measuring box $p$, as does every operation of $P'$ other than the $S_j$.

Let $\Phi_j$ be the state before step $j$, and let $`U'_j`$ be everything that follows this step, with $S'$ in place of $S$. Replacing $S_j$ by $`S'_j`$ from the last step to the first gives

```math
\Phi=\Phi'+\sum_jU'_j(S_j-1)\Pi_p\Phi_j,
```

where box $p$ is empty in $\Phi'$. So, with $\mathrm{Fil}=1-|\bot\rangle\langle\bot|$ on this box,

```math
\mathrm{Fil}\,\Phi=\sum_jU'_j\xi_{p,j},\qquad\xi_{p,j}=\mathrm{Fil}\,(S_j-1)\Pi_p\Phi_j,\qquad\sum_p\Vert\xi_{p,j}\Vert^2\le 4.
```

Let the *mark* $\mathrm{Mk}$ project on the event that the registers hold an accepted $\omega$ that opens $p$ to the symbol in its box. Then $`\mathrm{Mk}\,\xi_{p,j}=\xi_{p,j}`$. The filled part of the final state is thus a sum of marked states, each carried forward from one step.

**The marked states are within reach.** Let $Z_p\preceq\mathrm{Fil}$ project on the event of the lemma, with the boxes as entries and with $p$ as the first differing position. Put $\chi_p=Z_p\Phi$, so that $\sum_p\Vert\chi_p\Vert^2$ has mean $w$ over the key.

Consider the test that runs backward to a random step and looks for the mark. On the image of $Z_p$, let $\alpha$ add an index $j\le T_i$ and one more bit, in uniform superposition. Put $`\mathrm{Mk}_0=\mathrm{Mk}\otimes|0\rangle\langle 0|`$ on that bit, and

```math
U'=\sum_jU'_j\otimes|j\rangle\langle j|,\qquad Y=U'\,\mathrm{Mk}_0\,U^{\prime*},\qquad X=\alpha^{*}Y\alpha.
```

The extra bit ensures that $X\preceq\frac{1}{2}$. Section 3 applies, since it uses only that $\alpha$ is an isometry and that we can reflect about $`\alpha\alpha^{*}`$ and $Y$. We have $`X=B^{*}B`$ for $B=Y\alpha$. The vector $`\xi=\sqrt{2T_i}\sum_jU'_j\xi_{p,j}|j,0\rangle`$ satisfies $Y\xi=\xi$ and $`B^{*}\xi=\chi_p`$. So for $\tau=\zeta/(16T^2)$, the right side of Lemma 1 gives

```math
\sum_p\langle\chi_p|F|\chi_p\rangle\le\sum_i8\tau T_i^2\le\zeta/2.
```

Since $F\succeq\frac{1}{2}$ on the eigenvalues of $X$ below $\tau$, those eigenvalues carry a total weight of at most $\zeta$.

**The search.** Draw a uniform $`j'<n''=\lceil(2\tau)^{-1/2}\rceil`$, and put $`\Gamma=U^{\prime*}\mathrm{Rot}^{j'}`$. For a unit eigenvector $\chi$ with eigenvalue $\sin^2\theta$, the weight of $`\mathrm{Mk}_0`$ in $\Gamma\alpha\chi$ is $\sin^2((2j'+1)\theta)$. Its mean over $j'$ is $\frac{1}{2}-\sin(4n''\theta)/(4n''\sin 2\theta)$. For eigenvalues in $[\tau,\frac{1}{2}]$ we have $\sin^22\theta\ge 2\tau$, so this mean is at least $\frac{1}{4}$. The planes are orthogonal, and therefore $`\sum_p\Vert\mathrm{Mk}_0\Gamma\alpha\chi_p\Vert^2`$ has mean at least $(w-\zeta)/4$.

**The game.** The first stage prepares $\Phi$ and measures which $Z_p$ holds. It then measures $`\mathrm{rt}_i`$ and box $p$, and finds a symbol $m$ in the box. These last two measurements commute with $Z_p$, $U'$ and $\mathrm{Mk}$, so the weights above add over their outcomes. Let $\chi$ be the vector that is left.

The stage now searches in only one branch of a superposition. It applies $\alpha$, adds a qubit $|+\rangle$, applies $\Gamma$ where that qubit is 1, and measures the projector $`|0\rangle\langle 0|+|1\rangle\langle 1|\otimes\mathrm{Mk}_0`$. Any failure ends in the bit 0. Success leaves

```math
(|0\rangle\alpha\chi+|1\rangle\xi')/\sqrt{2},\qquad\xi'=\mathrm{Mk}_0\Gamma\alpha\chi.
```

In the register of the last message, both branches hold valid openings for $`\mathrm{rt}_i`$ that contain $p$. The symbol there is $m$ in branch 1, and never $m$ in branch 0.

The second stage applies $`\Gamma^{*}`$ where the qubit is 1, and outputs 1 if it then finds $|+\rangle$. If the symbol was not measured, the branches interfere, and this has weight $`\Vert\alpha\chi+\Gamma^{*}\xi'\Vert^2/4=(\Vert\chi\Vert^2+3\Vert\xi'\Vert^2)/4`$. If it was measured, they do not, and the weight is $(\Vert\chi\Vert^2+\Vert\xi'\Vert^2)/4$. The difference is $\Vert\xi'\Vert^2/2$, so the advantage is at least $(w-\zeta)/8$.

**The runs.** The unitary $U'$ costs at most $R-1$ runs, each controlled by $j$, so $\mathrm{Rot}$ costs at most $2R$. Since $`n''-1<R\sqrt{2/\zeta}`$, the total is at most $3R+4R^2\sqrt{2/\zeta}\le 6R^2/\sqrt{\zeta}$. ∎

**Corollary 4 (collapse position binding).** In this setting, Theorem 1 holds with values of $b=\lceil\log_2|\Sigma|\rceil$ bits and the loss

```math
2\zeta+\frac{1}{2}Jr\,\mathrm{Clp}+8\,\mathrm{Clp}'.
```

Both advantages are against collapse position binding. The programs for $\mathrm{Clp}$ make at most $420J^2rL/\zeta$ runs, and the one for $\mathrm{Clp}'$ at most $6R^2/\sqrt{\zeta}$. If instead string $i$ is always opened at exactly $t_i\le\min(t,\ell_i)$ positions, then 8 becomes $8r$, and $\mathrm{Clp}'$ is the largest of $r$ advantages.

*Proof.* In the games of Lemma 3, the position $p$ and the root are classical. The first stage hands over the registers that open string $i$, and the game measures the symbol $m$ in them, so $k=1$. Lemma 4 takes the place of the collision. For sizes $t_i$, split its program by round. ∎

### A forking lemma

The table can also be indexed by challenges. Filling it then collects accepted responses to many challenges after one prefix, which is what an extractor for a special-sound protocol needs. The collapsing game here concerns the response to a challenge that the first stage names. It checks that the response is accepted, measures it or not, and counts the output 1 only if the check passed, so a program idles by outputting 0. For protocols of three moves, this is Definition 24 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2019/190). That definition fixes the instance and has no key, so an initial state given as advice may hold two accepted responses to one first message and challenge. Against such states, a bound on $\mathrm{Clp}$ needs unique responses, or an instance or key that is drawn after the state is fixed (compare Section 6).

**Corollary 5 (forking).** Let a protocol end with a uniform challenge and a response. Let its verifier decide from the transcript, and accept the prover with probability $\eta$. Measure the earlier messages, then draw $N$ challenges, and put $`J=\lceil\log_{5/4}(2/\zeta)\rceil`$ for $`0<\zeta\le 1`$. In at most $1+320J^2N/\zeta$ runs, with $N$ boxes, we obtain accepted responses for a set $\mathcal{S}$ of indices with

```math
\mathbf{E}|\mathcal{S}|\ge N\Big(\eta-\zeta-\frac{1}{2}J\,\mathrm{Clp}\Big).
```

The games make at most $420J^2N/\zeta$ runs.

*Proof.* Let $\iota$ add a uniform index $p$, load challenge $p$ and run the prover. The pair of $p$ and an accepted response opens position $p$. The mean of $\hat{V}$ over the draw is $\eta$, and $\hat{V}^{\mathrm{tb}}\preceq|\mathcal{S}|/N$. Apply Lemma 3 with $t=k=1$, and count runs as in Theorem 1. ∎

In particular, $|\mathcal{S}|\ge k'$ with probability at least $`\eta-(k'-1)/N-\zeta-\frac{1}{2}J\,\mathrm{Clp}`$. The proof needs only that each challenge by itself is uniform. So for $k'$-special soundness we may draw $N$ distinct challenges, if there are that many. If the collapsing game draws the challenge itself, we plant it at a random index, which multiplies $\mathrm{Clp}$ by $N$.

## 6. Limits

**Constants.** In the example of Section 1, the factor $420J^2$ over the classical count is $2^{21.6}$. It comes from round choices of the parameters in Lemma 3, and the small cases of Section 7 suggest that there is room.

**Memory.** Our boxes are quantum, whereas the tables of the two state-repair reductions are classical. In the circuit model, our bound on size is therefore at least quadratic in $L$. It is the number of runs times $O(C)$ only if the size $C$ of the prover and verifier exceeds $L(t+b)$.

**The key.** If the hash has no key, the prover's initial state may already hold a collision, which can make the bounds vacuous.

**The error $\zeta$.** It falls only inversely with the number of runs. For extraction in strict time, there are known barriers to making it negligible. [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) consider classical black-box extractors that they call admissible, for Kilian's protocol on a language outside BPP. By their Theorem 1, such an extractor with at most $R'$ rewinds has knowledge error above $1/(8R^{\prime 2})$ if the PCP (the one-round IOP) makes logarithmically many queries, and above $1/R'$ if it is zero-knowledge. [Lombardi, Ma and Spooner](https://eprint.iacr.org/2021/1543) point out a quantum barrier for special-sound protocols (their Section 1.5). It applies to strict-time black-box extraction that is *guaranteed*, meaning that after an accepted run it fails with only negligible probability.

**Collapse position binding.** The game of Lemma 4 takes quadratically many runs, even if positions are opened separately. Whether linearly many suffice is open.

**Scope.** Our extractor does not preserve the prover's state, does not work jointly with the real transcript, and changes with $\zeta$. The results also do not cover expected time, trees of transcripts or Fiat–Shamir.

## 7. Prior work, tests and Lean

### Prior work

The table compares strict-time reductions for interactive BCS. Each also loses $\zeta$, except that Corollary 4 loses $2\zeta$.

| Source | Setting | Advantages lost | Runs |
| --- | --- | --- | --- |
| [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737), Theorem 2 | classical | 1 binding | $O(rL/\zeta)$ |
| As recalled by [Chiesa et al.](https://eprint.iacr.org/2025/947), Section 2.3.3 | classical | $r$ binding | $O(L/\zeta)$ |
| [Chiesa et al.](https://eprint.iacr.org/2025/947), Theorem 6.1 | quantum, collapse position binding, semi-adaptive verifier | $\sum_i\ell_i(t_i+5)$ | $\mathrm{poly}(rL/\zeta)$ |
| Corollary 4 | quantum, collapse position binding, adaptive verifier with padded queries | $Jr/2$; 8 or $8r$ for Lemma 4 | $420J^2rL/\zeta$; $6R^2/\sqrt{\zeta}$ for Lemma 4 |
| Theorem 1 | quantum, Merkle trees, collapsing hash, adaptive verifier | $Jrk/2$; 1 collision | $420J^2rL/\zeta$ |

Against the second row, Corollary 4 loses at most a factor $J/2+8$ in the number of advantages. Under the notions of collapsing in Theorem 1 and Corollary 3, the factor in runs is $420J^2r$. The third row leaves its polynomial unspecified, so it cannot be set against our quadratic game. Corollary 2(b) is the counterpart of their bound on the knowledge error, and is derived in the same way.

For one round, state repair already gives an expected time about linear in the length. Theorem 5.1 of [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334) is a forking lemma. In their notation, it turns $n$ challenges from a set $R_m$ into an expected number of at least $n(\eta-\eta_0)-n^2/|R_m|-\mathrm{negl}(\lambda)$ accepted transcripts, in expected time $\mathrm{poly}(\lambda)\cdot\tilde{O}(n/\eta_0)$. For Kilian's protocol, with a PCP of length $\ell$ and negligible error and a prover accepted with probability $\varepsilon$, they take $n=60\ell\log(2|\Sigma|)/\varepsilon$ and $\eta_0=\varepsilon/3$. With probability $\Omega(\varepsilon)$, they obtain a string that is accepted with probability at least $\varepsilon/20$. Substituting these choices gives the time about linear in $\ell$.

Compared with that analysis, Theorem 1 has an additive loss, a strict count of runs, $1/\zeta$ in place of $1/\varepsilon^2$, and an explicit count of advantages. It pays for these in quantum memory. Corollary 5 has the shape of their Theorem 5.1, but unlike their Theorem 4.3, it needs all the challenges at once. The earlier rewinding of [Unruh](https://eprint.iacr.org/2010/212), as extended by Don, Fehr, Majenz and Schaffner (their Theorem 25 and Lemma 29), takes fewer than $2k'$ runs, but it guarantees $k'$ accepted responses only with probability about $\eta^{2k'-1}$.

State repair also reaches goals that we do not. [Lombardi, Ma and Spooner](https://eprint.iacr.org/2021/1543) put phase estimation inside it. They obtain guaranteed extraction for Kilian's protocol in expected polynomial time, and state-preserving extraction for a variant (their Theorems 1.8 and 8.2). [Lai, Malavolta and Spooner](https://eprint.iacr.org/2022/889) handle special soundness over many rounds, and [Gunn, Ju, Ma and Zhandry](https://eprint.iacr.org/2022/1358) swap messages into quantum registers and repair the state of an augmented prover. Classically, Chiesa, Dall'Agnol, Guan and Spooner extract jointly with the real transcript (their Definition 3.4). In expected time, [the same authors with Yogev](https://eprint.iacr.org/2024/1434) make the classical cost of soundness for Kilian's protocol logarithmic in $1/\zeta$, and [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) remove $\zeta$ altogether, with one binding advantage and $O(L)$ runs (Theorem 2 of each).

Our tools are standard ones. Lemma 1 is the duality behind the effective spectral gap lemma of [Lee et al.](https://arxiv.org/abs/1011.3020) (FOCS 2011), and the sine window is a usual choice in phase estimation. Alternating two projective measurements, as Dephase does to return, is due to [Marriott and Watrous](https://arxiv.org/abs/cs/0506068), who estimate a probability of acceptance in this way. [Zhandry](https://eprint.iacr.org/2020/1191) applied their estimate to an attacker's success, and [Nagaj, Wocjan and Zhang](https://arxiv.org/abs/0904.1549) made it quadratically faster by phase estimation on a product of two reflections.

The games also follow earlier arguments. Step 5 of Lemma 3 measures a chain from the root down, as the proof of Claim 6.5 of Chiesa, Ma, Spooner and Zhandry does. The search in Lemma 4, with a random number of rotations, follows Lemma 2 of [Boyer, Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9605034). The last game of Lemma 4 is the argument by which [Lombardi, Ma and Spooner](https://eprint.iacr.org/2021/1543) show that an efficient attacker cannot turn an opening of a collapsing commitment into an opening to another message (their Lemma 4.2). [Chiesa et al.](https://eprint.iacr.org/2025/947) carry it over to vector commitments (their Lemma 4.5).

Two of our other pages treat Fiat–Shamir without state repair. [The quantum bound for logged proof-carrying data](logged-pcd-quantum-bound.md) assumes round-by-round knowledge and uses the same tools, as its Lemmas 1 (the *ridge identity*) and 2(a) and as Lemma 2(c) of [its supplement](logged-pcd-quantum-lemmas.md). Its Lemma 6 is a variant of our Lemma 3, applied with a nonzero $H$. [The second](table-filling-extraction.md) applies Lemma 3 as it stands, with a test for fresh challenges as $H$. Against classical provers, soundness alone needs fewer runs. For Kilian's protocol, [order $\sqrt{L}$ on average](../recursion/kilian-rewinds.md) suffice if the bound may lose a constant factor, and [one rerun](../short-proofs/kilian-bcs-soundness.md) at a larger loss.

### Tests

[Our programs](../../code/quantum-proofs/quantum-kilian-rewinding/) check the operator identities and inequalities of Lemmas 1 to 4 on small matrices, and run Fill as an exact channel for Theorem 1 and Corollary 5. The bounds hold in all these cases, and those for Fill are far from tight. On 12 two-round provers of dimension 3, with $L=5$, filling the tables loses at most about $0.002\zeta$. On a prover that opens one uniform position, the bound survives a window 128 times shorter than ours, and fails with one 512 times shorter. The collapsing term is needed: at $\zeta=1$, a prover with $10^6$ colliding values violates the bound for an epoch unless the game's advantage is counted.

### Lean

[The Lean proofs](../../lean/quantum-proofs/quantum-kilian-rewinding/) cover Lemma 1, the bounds of Lemma 2 (the last over returning histories), Lemma 3 for a fixed $h$, and Theorem 1 over finitely many keys (`main_form`), with the constants above. Spaces are finite-dimensional and the initial state is pure. $P'$ and the games are shown to be circuits that reach the prover and the hash only through runs, possibly inverted or controlled, and make at most the stated number of them. The cost of the other gates is argued only here. The games hand over valid preimages, and each challenge of $P'$ is uniform given what came before (`prover_challenge_legal`). Interactive BCS with binary Merkle trees is an instance for every IOP, hash and prover (`merkle_instance`), and for it Lean proves Corollary 1 (`merkle_soundness`) and Corollary 2(a) (`merkle_knowledge`). The prover that commits to a classical IOP prover's strings and opens them is accepted at least as often as that prover (`merkle_completeness`), and under any hash its games have advantage 0 and no collision is found (`merkle_honest`), while a constant hash provably breaks soundness. For Lemma 4, Lean proves the bound on $w$, without the count of runs, for any circuit whose steps, projectors and openings satisfy the relations in our proof. That $P'$ is such a circuit, and that its game is one of collapse position binding, is argued only on this page, as are the other corollaries.
