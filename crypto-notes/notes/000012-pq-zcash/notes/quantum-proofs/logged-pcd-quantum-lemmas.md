# Four lemmas behind the quantum bound for logged proof-carrying data

This page continues [the quantum bound for logged proof-carrying data](logged-pcd-quantum-bound.md), which we call the main page. There, hash-based proofs are merged in a tree, with wallet proofs as its *leaves* and merge proofs as its *nodes*, and the verifier derives every challenge from a log. The main page extracts the witness of one named leaf from a quantum attacker, with a main error that hardly depends on the depth. Here we prove four lemmas that it states.

- **Lemma 6** copies Merkle openings out of a quantum state into a table. It charges a small energy for each missing entry, and lets phase estimation move the entries in.
- **Lemma 8** shows that a variant of Ligero meets the main page's hypotheses, though with bodies of 2.4 GB it is far too large to use.
- **Lemma 9** charges less for classical queries. In the main error, $q_c$ of them cost no more than $\sqrt{q_c}/2$ quantum ones.
- **Lemma 10** rewinds a short segment of the run at a time. If segments can be run on demand and paths are cheap to check, the extractor's slowdown grows about as $\sqrt{q}$ rather than $q$, for $q$ queries.

The proofs are meant to be read beside the main page. We use its notation and numbering, and reuse the letters $n$, $g$, $\mu$ and $C'$ from one proof to the next. Our chief tool is its soft threshold $`F=\tau(SS^{*}+\tau)^{-1}`$. Lemma 1 writes the mean of $F$ as a minimum over vectors $\xi$ and as a maximum over vectors $\chi'$, so one well-chosen vector bounds it from either side. The procedure Test of Lemma 2(a) measures $F$ to within a factor of 1.03.

## 1. Filling a table (Lemmas 2(c) and 6)

The extractor has a *supply* of openings: it can apply an isometry $\iota$ and measure projectors $`V_{\omega}`$, with effects $`\check{V}_{\omega}=\iota^{*}V_{\omega}\iota`$. The result $\omega$ opens at most $N'$ of $N$ *places*, each by a chain of hash preimages $\omega[p]$. Lemma 6 gives a procedure, Fill, that copies openings into a table while keeping a given *energy* $0\preceq H\preceq\nu$ under control. Afterward, the mean of $H$ plus the probability that one more result opens an empty place is at most the mean of $H$ before, up to an error. That error, which also covers the probability that Fill stops with no output, is a chosen $\zeta$ plus *collapsing* advantages $\mathrm{Clp}(h_j)$ in telling whether a superposition of preimages has been measured.

To see the idea, take $H=0$ and a single place, which the supply always opens with the same value $m$. Charge a penalty $\mu$ while the table lacks it. Add a register, the *box*, and add to the energy a weak term $\mu'(|m\rangle\langle\bot|+|\bot\rangle\langle m|)$, which swaps an empty box with a full one. The eigenvectors are now $(|\bot\rangle\pm|m\rangle)/\sqrt{2}$, with energies $\mu\pm\mu'$. Start with an empty box and measure the energy. Its mean is still $\mu$, but either outcome leaves the box full with probability $1/2$. Copying the box into the table therefore halves the expected penalty, and we can spend the saving on raising $\mu$.

We fill the table in this roundabout way because measuring an energy conserves its mean, whatever $H$ it includes.

### Measuring the energy

We need a form of phase estimation that has a small mean square error, and that hands the state back afterward. A *call* is one controlled Grover rotation Rot or one measurement, as in Lemma 2, and a *history* lists all the outcomes of a procedure.

**Lemma 2(c) (Dephase).** Let $`X=\iota^{*}Y\iota`$ for an isometry $\iota$ and a projector $Y$, with $\frac{1}{4}\preceq X\preceq\frac{3}{4}$. Let $n\ge 2$ be a power of two, and $C\ge 1$ an integer. The procedure Dephase starts in the image of $\iota$ and makes at most $n+2C$ calls. It outputs an estimate $e$, and *returns* to the image of $\iota$ except with probability at most $(3/4)^C$. A returning history, with discarded ancillas measured, applies a function of $X$. On an eigenvector with eigenvalue $\sigma$, the mean of $(e-\sigma)^2$ is at most $(\pi/2n)^2$.

*Proof.* Prepare a register with amplitudes $\mu_j=\sqrt{2/n}\sin(\pi j/n)$ for $`0\le j<n`$, and apply $\mathrm{Rot}^j$. Measure the register in the Fourier basis, with outcome $g$, and put $e=\sin^2(\pi g/n)$.

On the plane of an eigenvector $\chi$ with $\sigma=\sin^2\theta$, Rot has eigenvalues $\exp(\pm 2\text{i}\theta)$. Multiplying by $\exp(2\pi\text{i}g/n)$ shifts $j$ cyclically, and $\mu_0=\mu_n=0$. So for either eigenvalue, the mean of $|\exp(2\pi\text{i}g/n)-\exp(\pm 2\text{i}\theta)|^2$ is $`\sum(\mu_{j+1}-\mu_j)^2=4\sin^2(\pi/2n)`$. The two real parts differ by $2|e-\sigma|$, which gives the bound on the error.

To return, measure $Y$ and then $`\iota\iota^{*}`$, at most $C$ times, until $`\iota\iota^{*}`$ gives 1. Each turn succeeds with probability $\sigma$ or $1-\sigma$, which is at least $1/4$, and then leaves a multiple of $\iota\chi$. ∎

### One epoch of Fill

*Proof of Lemma 6.* Let $`\#\omega`$ count the empty places that $\omega$ opens, and define the penalty

```math
\mathrm{Pen}_{\mu}=\sum_{\omega}\min(1,\mu\,\#\omega)\check{V}_{\omega}.
```

At $\mu=\zeta/2N'$ it is at most $\zeta/2$, and at $\mu\ge 1$ it is $\check{V}-\check{V}^{\mathrm{tb}}$, the effect of opening an empty place. Fill passes from one to the other in $`J=\lceil\log_{5/4}(2N'/\zeta)\rceil`$ *epochs*, each of which takes some $`\mu<1`$ to $5\mu/4$. The *cost* of an epoch is its probability of stopping plus the growth of the mean of $`H+\mathrm{Pen}_{\mu}`$. It suffices to bound this by $\zeta/2J+\frac{1}{2}\sum_j\mathrm{Clp}(h_j)$.

Put $\mu'=\mu/7$, $\vartheta=\zeta/(4J\mu N)\le 1/2$ and $\nu'=\nu+2$. Call $\omega$ *active* if $`\mu\,\#\omega<1`$, so that its penalty is below the cap, and let $V'$ sum the inactive $`V_{\omega}`$. For each empty place $p$, let $`\Theta_{p,m}`$ sum the active $`V_{\omega}`$ that open $p$ with value $m$, and let $`\Theta_p=\sum_m\Theta_{p,m}`$. Then $`\mathrm{Pen}_{\mu}=\check{V}'+\mu\sum_p\check{\Theta}_p`$. Give each empty place a box in quantum-addressable memory, with basis $|\bot\rangle$ and the $|m\rangle$, and add the *coupling* to the energy:

```math
H'=H+\mathrm{Pen}_{\mu}+\mu'\sum_{p,m}\check{\Theta}_{p,m}\otimes(|m\rangle\langle\bot|+|\bot\rangle\langle m|)_p.
```

After $\iota$, penalty and coupling give an active $\omega$ a sum of $`\#\omega`$ terms, each between $\mu-\mu'$ and $\mu+\mu'$. So $0\preceq H'\preceq\nu'$. We *realize* $H'/\nu'$, as an isometry followed by a projector, by choosing one of the opened empty places, each with amplitude $\sqrt{\mu}$.

The epoch starts with empty boxes, and runs Dephase for $\frac{1}{4}+H'/2\nu'$. It takes $n$ with $\pi\nu'/n\le\mu'\vartheta=\zeta/(28JN)$, and allows $C'$ turns, where $(3/4)^{C'}\le\zeta/6J$. If Dephase does not return, Fill stops with no output. Otherwise it measures the boxes into the table. The lemma's claims on time and invariant subspaces follow from this description.

Take an input of weight 1, and let $\Xi$ be the vector of a returning history, before the boxes are measured. It is a function of $H'$ applied to the input, and it is nearly an eigenvector. Precisely, let $e'$ be $2\nu'(e-\frac{1}{4})$ clipped to $[0,\nu']$, and put $\varrho=(e'-H')\Xi$. By Lemma 2(c), the sum of $\Vert\varrho\Vert^2$ over these histories is at most $(\mu'\vartheta)^2$.

### Where the energy goes

Fix an empty place $p$, and drop it from the notation. Split $\Xi$ by the content of its box, and put

```math
\Xi=\chi_{\bot}|\bot\rangle+\sum_m\chi_m|m\rangle,\qquad\psi=\Theta\iota\chi_{\bot},\qquad\psi'=\sum_m\Theta_m\iota\chi_m.
```

When an active result opens this place, the box is empty with weight $\Vert\psi\Vert^2$, holds the opened value with weight $\Vert\psi'\Vert^2$, and holds another value with weight $\sum_m\Vert\Theta\iota\chi_m\Vert^2-\Vert\psi'\Vert^2$. Let $\upsilon_0$, $\upsilon_1$ and $\upsilon_2$ be the sums of these three weights over places and histories.

The coupling at $p$ has mean $2\mu'\mathrm{Re}\langle\psi'|\psi\rangle\ge-\mu'(\Vert\psi\Vert^2+\Vert\psi'\Vert^2)$. The mean of $H'$ starts at $`\langle H+\mathrm{Pen}_{\mu}\rangle`$. It does not grow, since returning histories apply functions of $H'\succeq 0$. Measuring the boxes commutes with $H$ and the $`\check{V}_{\omega}`$, so

```math
\langle H+\mathrm{Pen}_{\mu}\rangle_{\text{before}}\ge\mathbf{E}\langle H+\check{V}'\rangle_{\text{after}}+\frac{6}{7}\mu(\upsilon_0+\upsilon_1)+\mu\upsilon_2.
```

The new penalty counts only the places that are still empty, so its mean is at most $\mathbf{E}\langle\check{V}'\rangle+\frac{5}{4}\mu\upsilon_0$. Stopping aside, the epoch therefore pays for itself unless empty boxes outweigh full ones by more than a factor of 2.

### Full boxes against empty ones

Let $\Delta$ be $e'-H'$ without the coupling at $p$, so that it ignores this box. Split by the content of the box, the definition of $\varrho$ reads

```math
\Delta\chi_{\bot}=\mu'\iota^{*}\psi'+\varrho_{\bot},\qquad\Delta\chi_m=\mu'\iota^{*}\Theta_m\psi+\varrho_m.
```

Suppose that $\varrho=0$ and that there is only one value $m$. Since $\Delta$ is self-adjoint, we can compute $`\langle\chi_m|\Delta|\chi_{\bot}\rangle`$ from either equation, and we find $\Vert\psi'\Vert=\Vert\psi\Vert$, as in the small case. With several values, the second equation concerns the separate pieces $\Theta_m\psi$, which are what measuring $m$ would leave. Collapsing says that no efficient test can tell $\psi$ from these pieces. So we turn the two equations into a test.

Put $g=\mu'\sqrt{\vartheta}$, $\nu''=\nu+3$, $\tau=(\mu'\vartheta/\nu'')^2$ and $`F=\tau(SS^{*}+\tau)^{-1}`$, where

```math
S(\xi_1,\xi_2)=(g\xi_1,\ g\Theta\iota\xi_2,\ -\mu'\iota^{*}\Theta\xi_1-\Delta\xi_2)/\nu''.
```

This map does not depend on $m$. By the first equation, the vector $`\chi'=(\psi,\psi',\sqrt{\vartheta}\chi_{\bot})`$ has $`S^{*}\chi'=(0,-\sqrt{\vartheta}\varrho_{\bot})/\nu''`$. By the second, $\xi=(\nu''/g)(\Theta_m\psi,-\chi_m)$ has $S\xi=(\Theta_m\psi,-\Theta\iota\chi_m,\varrho_m/g)$. With these vectors, the two forms of Lemma 1 give

```math
\langle F\rangle_{(\psi,0,0)}\ge\Vert\psi\Vert^2-\Vert\psi'\Vert^2-\vartheta\Vert\chi_{\bot}\Vert^2-\Vert\varrho_{\bot}\Vert^2/g^2,
```

```math
\langle F\rangle_{(\Theta_m\psi,0,0)}\le\Vert\Theta\iota\chi_m\Vert^2+\vartheta(\Vert\Theta_m\psi\Vert^2+\Vert\chi_m\Vert^2)+\Vert\varrho_m\Vert^2/g^2.
```

So, apart from the terms in $\vartheta$ and $\varrho$, a box that was rarely full would make $F$ accept $\psi$ and reject its pieces. Those terms sum to at most $2\vartheta\Vert\Xi\Vert^2+\Vert\varrho\Vert^2/g^2$ at one place, and to at most $3\vartheta N$ over all places and histories. Let $\upsilon$ be the weight that Test for $F$ accepts from $(\psi,0,0)$, minus the weight that it accepts with $m$ measured, again summed over places and histories. With Test's factor of 1.03,

```math
\upsilon_0\le 2.03\upsilon_1+1.03\upsilon_2+3.1\vartheta N+\upsilon.
```

Multiply this by $`g'=6/14.21<0.43`$, which has $2.03g'=\frac{6}{7}$, $1.03g'\le 1$ and $g'\ge\frac{5}{4}-\frac{6}{7}$. Then $\frac{5}{4}\upsilon_0-\frac{6}{7}(\upsilon_0+\upsilon_1)-\upsilon_2\le g'(3.1\vartheta N+\upsilon)$. So the epoch costs at most $\zeta/3J+g'\mu\upsilon$, and $\zeta/6J$ for stopping.

### The collapsing games

We finish by bounding $\mu\upsilon$, with games that serve all places at once. The first stage runs the whole program up to $\Xi$ and applies $\iota$. It adds an index $`1\le j'<1/\mu`$, with amplitude $\sqrt{\mu}$ on each value and the remaining amplitude on an idle branch. It keeps the branch where $\omega$ is active, opens a $j'$-th empty place $p$, and finds that place's box empty. It writes down $p$, erases $j'$ and measures $p$, which leaves $\sqrt{\mu}\psi$.

Now measure the links of $\omega[p]$ in order, with one game for each link and Test as the second stage. A branch whose chain has ended takes no part in the later games. The signed differences of these games add up to the mean of $\mu\upsilon$, which is therefore at most $\sum_j\mathrm{Clp}(h_j)$.

To run Test we must realize $`SS^{*}`$. The map $`\nu''S^{*}`$ is a combination of $1$, $\Theta\iota$, its adjoint, and the reflection that realizes $e'-\Delta$. These are all blocks of unitaries, and their coefficients have total size at most $\nu''$. So $`S^{*}=\iota_0^{*}\mathcal{U}\iota_0`$, where $\iota_0$ adds clean ancillas and the unitary $\mathcal{U}$ chooses a term in superposition. Hence $`SS^{*}=\iota_0^{*}(\mathcal{U}^{*}\iota_0\iota_0^{*}\mathcal{U})\iota_0`$, and the time of Test is of the order of one epoch. So each game has a first stage as long as the program up to its epoch, and a second stage as long as one epoch. ∎

## 2. A Ligero instance (Lemma 8)

A node must prove that a *word* $\Omega$ over the binary field $K$ holds its children's *bodies* (messages and Merkle openings), and that the *symbol* $y$ that it logs is $\langle a,\Omega\rangle$, where $a$ is a uniform challenge as long as the word. Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), suits this well. It proves arbitrary linear relations among the wires of a circuit, so the symbol is just one more. And its proofs grow as the square root of the circuit, so a large circuit has room for several of them. We use a three-round variant. It leaves out the randomized encodings and blinding codewords that make Ligero zero-knowledge (their Section 4.6), so a leaf's body shows combinations of its wires, the witness included, to whoever merges it.

### The protocol

Let $|K|=2^{\kappa}$, and fix a basis, so that an element of $K$ is a string of $\kappa$ bits. Lay the wires in $k_1$ rows of $k_0$ entries, where $k_0\le|K|/8$ is a power of two. Read each row as the values of a polynomial of degree below $k_0$ on a set $\mathcal{S}$ of $k_0$ points. Column $f(p)$ lists the values of these polynomials at $\theta_p$, one of $\ell=8k_0$ distinct points. This is a Reed–Solomon code of rate $1/8$.

The $s$ *slots* are groups of up to $\bar{n}$ children. A slot has its own rows, and two kinds of constraints on them.

- *Products.* A fixed list of triples of rows asks for $xy=z$ at every entry of each triple. Triples may share rows. A triple that names one row three times makes it a *row of bits*, since $x^2=x$ only for 0 and 1. The word of a slot is the list of the $k$ entries of its rows of bits.
- *Linear constraints.* The type fixes their coefficients. A constant term is a function of the slot's content $R$ and the hash keys, plus a fixed linear form in the *ports* $\mathrm{pt}\in K^{k_3}$, the part of the instance that stays out of the log.

All types share $K$, the dimensions and the triples, and differ only in their linear constraints.

1. The prover commits to $f$, and $m_1$ holds the root and the ports. The challenge is $\rho_1\in K$.
2. The prover sends a polynomial $m_2$ of degree below $k_0$, which should be the combination of the rows by the powers of $\rho_1$. The challenge is $\rho_2=(a,a')$, where $a'$ has one coefficient for each constraint. Combined by $a'$, the constraints of slot $c$ say that a quadratic map $`\mathrm{Qd}_c(\theta,\text{rows}(\theta))`$, of degree below $3k_0$ in $\theta$, sums over $\mathcal{S}$ to $`\mathrm{nv}_c+\langle\mathrm{wt}_c,\mathrm{pt}\rangle`$. Likewise, a linear map $`\mathrm{Ln}_c`$ sums to $\langle a,\Omega\rangle$.
3. For each slot the prover logs $y_c$, and puts in $m_3$ polynomials $g_c$ and $`g'_c`$ of degree below $3k_0$, which should be these two maps. The challenge $\rho_3$ gives $k_2$ uniform positions, whose columns the prover opens.

Polynomials are sent as lists of coefficients, exactly $k_0$ for $m_2$ and $3k_0$ for each $g_c$ and $`g'_c`$, so their degrees need no further test. The challenges are read from the bits of $G$, and are uniform because $|K|$ and $\ell$ are powers of two. A body lists one opening for each of the $k_2$ positions: the position, the column and the siblings on its path. Check compares each position with the record's. So a body alone says which column stands at which position, even if two columns have the same digest. If a position repeats, Check tests all its openings, and the first counts as the column.

The verifier computes the $`\mathrm{nv}_c`$ outside the circuit, together with $`\mathrm{nv}_0`$, which holds the positions, $\rho_1$, the coefficients of the maps at those positions, and the weights $`\mathrm{wt}_c`$. Only $`\mathrm{nv}_c`$ depends on the content of slot $c$. Call column $p$ *consistent* for slot $c$ if $m_2$, $g_c$ and $`g'_c`$ at $\theta_p$ equal the combination and the two maps of $f(p)$. The decision Dn tests, for each slot, that $g_c$ and $`g'_c`$ sum to $`\mathrm{nv}_c+\langle\mathrm{wt}_c,\mathrm{pt}\rangle`$ and $y_c$, and that every opened column is consistent.

A leaf uses the rows of the first slot. We assume that its relation is given by constraints on those rows, with the statement $x$ and the ports in the constant terms, such that all wires that meet them contain a witness at fixed entries, and every witness extends to wires that meet them. Any circuit over $K$ for the relation gives such constraints, as in the next subsection, if the slot has room for the witness and an entry of a triple for each product. Dn reads a leaf's record as one with $s$ slots, taking 0 for the maps, constants and symbols that it lacks. So Dn and Check are the same functions for all types, and records are bit strings of one length.

### The circuit of a node

A slot pads its content $R$ to $\bar{n}$ records with the *null record*. This has 0 for $\rho_1$ and for all maps, weights, constants and symbols, and opens the first column $k_2$ times. Its digests are those of zero polynomials, and of an $m_1$ with zero ports and the root of the tree of zero columns. The matching body passes Check.

The slice $`\mathrm{sl}_n(\Omega)`$ is the $n$-th run of entries of the word, as long as a body. A word is *valid* if all its entries are bits and Check accepts every slice with its record of the padded list. The slot's linear constraints run Check on each slice. A *form* is an affine function of wires over $K$, and costs nothing. A *product* of two forms takes one entry of a triple: linear constraints tie $x$ and $y$ to the forms, and $z$ is a new wire. A value of the record that must be multiplied is a constant form.

- *Hashes.* On bits, the sum in $K$ is XOR and the product is AND. So a Boolean circuit for a hash takes one product for each AND gate, and its output bits are forms. The key enters as constants. Linear constraints set the digest of each $m_i$ equal to $`\mathrm{dg}_i`$.
- *Paths.* Linear constraints set the bits of each position equal to those in the record. At each level, let $x$ be the digest so far, $x'$ its sibling and $b$ the bit of the position. The bitwise products $t=b(x+x')$ give the children $x+t$ and $x'+t$ in the right order. The last digest is set equal to the root in $m_1$.
- *The decision.* An element of $K$ is a form in its $\kappa$ bits. The sum of a polynomial over $\mathcal{S}$ is a form in its coefficients. Horner's rule evaluates $m_2$, $g_c$ and $`g'_c`$ at $\theta_p$, and the combination at $\rho_1$. Each coefficient of a map takes one product, and each triple takes one more.

The record enters only through constant terms. Each product has forms in earlier wires as its factors, so the word determines every wire that is used, and by induction these wires carry the values that Check computes. Hence the constraints can be met for a given word exactly when the word is valid.

Let digests have $w$ bits, let there be $k_T$ triples in all, and let each slot have $k_b$ rows of bits. A body has

```math
L=w+\kappa\big(k_3+(1+6s)k_0\big)+k_2\big(\kappa k_1+(w+1)\log_2\ell\big)
```

bits, and outside the hashes its check takes fewer than

```math
P=k_2\big((1+6s)k_0+2k_1+2k_T+sk_b+w\log_2\ell\big)+sk_3
```

products. [A program](../../code/quantum-proofs/logged-pcd-quantum-bound/ligero_check.py) builds these constraints at toy dimensions, with the sponge described below. It confirms the counts, finds the same wiring for different records, and accepts honest bodies and refuses altered ones just as Check does.

### The hypotheses hold

**Lemma 8 (an instance).**

- **(a)** These types meet Definition 1, and for every hash key they meet the round-by-round hypotheses (N) for nodes and (L) for leaves, with $r=3$, $i^{\circ}=2$, an efficient $`\Omega^{*}`$, and round errors

```math
\varepsilon_1=k_1\ell/|K|,\qquad\varepsilon_2=1/|K|,\qquad\varepsilon_3=(5/8)^{k_2}.
```

- **(b)** Let the hashes have circuits of at most $\gamma(L'+w)$ AND gates on inputs of $L'$ bits, and let $k_3\le k_0$ and $w\log_2\ell\le\kappa k_0$. There is a constant $c_0$, depending only on $s$ and $\bar{n}$, such that if $c_0(1+\gamma)\kappa k_2\le k_0\le|K|/8$, then for some $k_1\le k_0$ each slot of a node can check $\bar{n}$ bodies of its own size.
- **(c)** An efficient Acc tests (A1) to (A5). If a node can check bodies of its own size, honest provers pass it at every depth.

*Proof.* (a) The description gives all the data of Definition 1, and the symbols lie in $`\mathrm{cl}_3`$. Validity is efficient, does not call $G$, and implies Check for the records of $R$. It remains to choose the bad sets.

Let $B_1$ hold the $\rho_1$ whose combination agrees with a codeword on a set of at least $5k_0$ points, while some row agrees with no codeword on that set. Suppose that $B_1$ has more than $(k_1-1)\ell$ elements. Each gives a combination within relative distance $3/8$ of the code, which is inside the unique decoding radius $7/16$. With that many close combinations, the correlated agreement theorem of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) (Theorem 6.1) gives a codeword for each row, such that there are at most $3k_0$ *exceptional* points, where some row differs from its codeword.

For $\rho_1\in B_1$, the nearby codeword agrees with the combination of these codewords on at least $2k_0$ points, so the two are equal. Its set of agreement must contain an exceptional point. There $\rho_1$ cancels the rows' errors, so it is a root of a nonzero polynomial of degree at most $k_1-1$. Thus $|B_1|\le 3k_0(k_1-1)$, a contradiction. So $B_1$ has at most $(k_1-1)\ell$ elements. This is the *mutual correlated agreement* that [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) introduce and prove, with the same count, inside the unique decoding radius (their Section 4.2).

Next, let $A$ be the set of points where $m_2$ agrees with the combination. If $|A|\ge 5k_0$, interpolate each row through the first $k_0$ points of $A$, and read the *decoded wires* from these polynomials on $\mathcal{S}$. Otherwise take them to be 0. The word $`\Omega^{*}`$ of slot $c$ and the output of Ext are read from the decoded wires, which are an efficient function of $`\mathrm{pre}_2`$. If they break a constraint of slot $c$, let $B_2$ hold the $\rho_2$ for which they still meet the combined constraint, a fraction $1/|K|$. Otherwise $B_2$ is empty. If fewer than $5k_0$ columns are consistent for $c$, let $B_3$ hold the $\rho_3$ that open only those columns. Otherwise it is empty. Each $B_i$ depends only on $`\mathrm{pre}_i`$.

Take a good pair. Its record has the true $`\mathrm{nv}_0`$ and $`\mathrm{nv}_c`$, and we use no test of another slot. Since $\rho_3\notin B_3$, at least $5k_0$ columns are consistent, and they lie in $A$. Since $\rho_1\notin B_1$, each row agrees on all of $A$ with a codeword, which is the one that we interpolated. By their degrees, $g_c$ and $`g'_c`$ are then the two maps of the decoded rows. So the decoded wires meet the combined constraint, and $`y_c=\langle a,\Omega^{*}\rangle`$. Since $\rho_2\notin B_2$, they meet every constraint. In a node this makes $`\Omega^{*}`$ valid, and in a leaf it gives a witness. The keys change only constant terms, so sizes and errors are the same for every key.

(b) Give each slot $k'=\lfloor k_0/4s\rfloor$ rows of bits and $k'$ disjoint triples. Then $k_1=4sk'\le k_0$ and $k_T=2sk'$, and $L$ and $P$ are $O(\kappa k_2k_0)$. Check hashes three messages, $k_2$ columns and $k_2\log_2\ell$ pairs of digests, with at most $\gamma(L+3w+k_2w+2k_2w\log_2\ell)=O(\gamma\kappa k_2k_0)$ AND gates. A slot has room for $k'k_0\ge k_0^2/8s$ bits and as many products.

(c) Acc parses the path, compares records and first points, hashes the contents, tests the zero bits at every point, recomputes $`\mathrm{nv}_0`$ and $`\mathrm{nv}_{c_j}`$ for each proof from $G$, and runs Check on the top. An honest node lays out its children's bodies, and null bodies for the missing children. Its wires meet the constraints, and its polynomials are the true maps, so every column is consistent. In round $i$ it tries about $2^{b_i}$ nonces to get the zero bits, and in round 1 it skips those that would repeat the first point of a proof below it. ∎

So the instance meets every hypothesis that Theorem 1 puts on the proofs and on acceptance. With $k_2=\kappa$, no grinding, and $w$, $\gamma$ and $k_0$ polynomial in $\kappa$, the round errors and $1/|K|$ are negligible and all sizes are polynomial, as the asymptotic form of the theorem asks. The circuit may also test a predicate on the word, the content $R$ and the ports. Then $`\Omega^{*}`$ serves as the node's extractor in Theorem 2 of the main page, whose chains have $s=\bar{n}=1$.

### Sizes

The instance is very large. Take two slots with one child each, 16 ports, and grinding of 10, 16 and 10 bits. For $`2^{-b_i}\varepsilon_i\le 2^{-128}`$, a body opens $k_2=175$ columns. For the hashes take a sponge on the twelve-round Keccak permutation of [TurboSHAKE](https://eprint.iacr.org/2023/342), with digests and capacity of 576 bits, the length that Section 10 of the main page calls for. The key and a tag fill the first block, whose output is a constant.

The nonlinear step of Keccak multiplies neighbors among five bits. So ten rows with five triples hold five such bits and their five products in each column, and one permutation fills $12\cdot 320$ columns, or 38,400 wires. It absorbs 1,024 bits. With the bits themselves and the decision, a slot needs 40 wires for each bit of a body.

[The shortest body](../../code/quantum-proofs/logged-pcd-quantum-bound/ligero_sizes.py) for which a node can check its own size has the following dimensions.

| Quantity | Value |
|-|-|
| Entries of a row, $k_0$; columns, $\ell$ | $2^{22}$; $2^{25}$ |
| Rows, $k_1$ | 367,588 |
| Bits of a field element, $\kappa$ | 162 |
| Wires, and also constraints | $2^{40.5}$ |
| A body | 2.4 GB |

The size has a simple source. A body has about $k_2k_1+13k_0$ elements, and two slots need $2\cdot 40\cdot 162\approx 13{,}000$ wires for each. The product $k_0k_1$ can be that large only if the body has at least $4\cdot 13\cdot 175\cdot 13{,}000\approx 1.2\cdot 10^8$ elements. Digests and capacity of 256 bits would give 1.9 GB. If hashing cost no wires, and the word held field elements in place of bits, the decision alone would give 59 MB.

For each entry of the log, the verifier reads a coefficient of $a'$ for every constraint, and takes $2^{48.6}$ field products to evaluate the coefficients of the maps at the opened positions. On a path of 65 proofs that is $2^{46.5}$ coefficients and $2^{54.6}$ products.

## 3. Classical queries (Lemma 9)

The main error gets its factor $\Lambda^2=(2q+\sqrt{\bar{r}})^2$ from Lemma 3. We cannot tell which quantum query fixed the challenge at a point $z$, so we rewind to a random one. Each choice of a time to rewind to is a *frame*.

A classical query leaves behind its address, and a flag that marks it as classical. We can look up the first one that asked $z$ and rewind straight to it, so a single frame serves them all. Lemma 9 says that, with at most $q_c$ flags set and at most $q$ unset, we may take $\Lambda=2q+\sqrt{q_c+\bar{r}}$. At $q=0$ this gives $\Lambda^2=q_c+\bar{r}$, the linear loss that we expect of a classical attacker.

The lemma lowers only $\Lambda$. The time $T$ still covers all the queries, and the hashes must still withstand quantum programs. Take $q=0$ and $q_c=T=2^{122}$. Then $\Lambda$ is about $2^{61}$, as in Section 10 of the main page, but $T$ is $2^{62}$ times larger. For the short proof there, the programs [take time](../../code/quantum-proofs/logged-pcd-quantum-bound/bound_digits.py) $2^{237.3}$, and by that section's yardstick of a random function, the bound is vacuous for digests shorter than 729 bits or names shorter than 392.

*Proof of Lemma 9.* Let the experiment make $\bar{q}$ queries in all. Fix $z$, and let $I_t$ say that query $t$, of either kind, uses the address $z$. Let $`\mathrm{No}_t`$ say that no classical query up to $t$ asks $z$, so that $`\mathrm{Fi}_t=\mathrm{No}_{t-1}-\mathrm{No}_t`$ says that query $t$ is the first to do so. Let $`\mathrm{Qu}_{n,t}`$ say that query $t$ is the $n$-th with an unset flag. These projectors commute with $I_t$, and with the runs $`A_{t-1}`$ and $A_t$ from those times to the end.

The classical frame applies an operator $X$ to the oracle's cell $`\mathsf{C}_z`$ just before the first classical query to $z$, or at the end if there is none:

```math
X^{(*)}=\sum_t\mathrm{Fi}_tX^{(t-1)}+\mathrm{No}_{\bar{q}}X.
```

Give this frame the weight $\sqrt{q_c+\bar{r}}/\Lambda$. For each $n\le q$, take the two frames $`\sum_t\mathrm{Qu}_{n,t}X^{(t-1)}`$ and $`\sum_t\mathrm{Qu}_{n,t}X^{(t)}`$, just before and just after the $n$-th quantum query, each with weight $1/\Lambda$. Where there is no such query, they apply $X$ at the end.

Each frame is an orthogonal sum of the old ones. So it respects sums, products and adjoints, it fixes functions of the cell, and we can run it by computing $t$ and rewinding. Only Lemma 3 uses more than these properties, so we prove it again.

Let $P$ project the cell on the uniform state. The product $`I_t\mathrm{No}_t`$ vanishes when the flag of query $t$ is set, so

```math
P^{(t-1)}\mathrm{No}_{t-1}-P^{(t)}\mathrm{No}_t=P^{(t-1)}\mathrm{Fi}_t+(P^{(t-1)}-P^{(t)})\sum_n\mathrm{Qu}_{n,t}\mathrm{No}_tI_t.
```

Telescoping as in Lemma 3 now gives one term for each frame. The classical frame acts on $`(1-\mathrm{No}_{\bar{q}}+\mathrm{No}_{\bar{q}}\mathrm{Sh}_{\beta})\phi`$. The $`\langle 1-\mathrm{No}_{\bar{q}}\rangle`$ sum over $z$ to at most $q_c$, and the $`\langle\mathrm{Sh}_{\beta}\rangle`$ sum over sites to at most $\bar{r}$. The two frames for $n$ act on $`\sum_t\mathrm{Qu}_{n,t}\mathrm{No}_tI_t\phi`$, whose squared norms sum over $z$ to at most 1. Dividing each total by the weight of its frame and adding gives $\Lambda^2$. ∎

## 4. The clock (Lemma 10)

The main page's *filter* $`F_{\beta}`$ picks out lucky states, which would hardly ever be accepted again with a fresh challenge at the site $\beta$. To measure it, we rewind to a time $t$, chosen with weight $w_t$, and test with $\bar{P}^{(t)}$ whether the challenge is still uniform there. For fixed accuracy this takes on the order of $q$ calls, and each rewinds a whole run, of time $T$.

Instead, we can spread the state in superposition over about $2\sqrt{q}$ checkpoints of the run, with a *clock* register that names the checkpoint. Every time $t$ is then within one short segment of some branch. We must also test that the branches agree, but it is enough to compare neighbors, which are again one segment apart. The number of calls stays of order $q$, and each becomes much cheaper. The construction follows the electric networks of [Belovs](https://arxiv.org/abs/1302.3143) and the interpolated walks of [Krovi et al.](https://arxiv.org/abs/1002.2419)

### The new filter

Let $q\ge 1$ count all queries, since we do not combine the clock with Lemma 9. We assume that the run splits into $n=\lceil 2\sqrt{q}+\sqrt{\bar{r}}\rceil$ segments of at most $2q/n+1$ queries, and that a segment named by a register runs in time $2T/n$ (any other constant would do). Up to logarithmic factors, this holds for any run given as a list of $T$ steps, each a query to one block of a cell or one of a fixed finite set of gates, if the list and the experiment's register $\mathsf{A}$ also lie in the main page's quantum-addressable memory. Close a segment after $\lceil 2q/n\rceil$ queries or $\lceil 2T/n\rceil$ steps, which gives at most $n$ segments, and fetch each step and its operands by address.

Let $T_0$ bound the time to test a word's validity, to operate on one cell, and to evaluate the acceptance predicate Acc. Every call pays this too, so in the rest of this section $T$ stands for $T+nT_0$. Acc must test the path conditions (A1) to (A5) itself. It may read other verdicts from $\mathsf{A}$, but these are reliable only in the real final state $\phi$, and not for a path measured after extraction.

The clock's values are the *vertices* $0,\ldots,n$. A time $`t<q`$ belongs to the vertex $`j(t)<n`$ of its segment, and $j(q)=n$. A state with the clock is a *list* $\psi=(\psi_0,\ldots,\psi_n)$. We write every entry as it would be at the end of the run, but for $`j<n`$ we store $\psi_j$ rewound to the start of segment $j$. The isometry $\mathcal{J}\chi=(\chi,\ldots,\chi)/\sqrt{n+1}$ spreads a state over the vertices. Define $X_g$ by

```math
\langle\psi|X_g|\psi\rangle=\frac{1}{8}\sum_{j<n}\Vert\psi_{j+1}-\psi_j\Vert^2+\frac{1}{4}\Vert(1-\Pi_{\beta})\psi_n\Vert^2+g\sum_tw_t\Vert\bar{P}^{(t)}\psi_{j(t)}\Vert^2.
```

The first terms are the *hops*, which vanish if the branches agree. The second is the *end*, which vanishes if the last branch is accepted and shows $\beta$. The last are the *marks*, the old tests for a uniform challenge, scaled down by $g$. So $`X_g=SS^{*}`$, where $`S^{*}\psi`$ lists the vectors $`(\psi_{j+1}-\psi_j)/\sqrt{8}`$, $`(1-\Pi_{\beta})\psi_n/2`$ and $`\sqrt{gw_t}\bar{P}^{(t)}\psi_{j(t)}`$.

On $`\mathcal{J}\Pi_{\beta}\chi`$ only the marks remain, and they give $g/(n+1)$ times the mean of the old test. We scale the old threshold $`\tau_{\beta}`$ by the same factor. A larger $g$ needs fewer calls, so we want it as large as Lemma 3 allows.

Let $b$ be the number of grinding bits at $\beta$, and $\bar{b}=\max b_i$. Choose $`0<\varpi\le 1`$, the relative loss that we accept in Lemma 3, and $q'\ge q+2^{3+\bar{b}/2}\bar{r}$. Put

```math
g_0=\frac{2^{-b/2}\varpi\Lambda^2}{20(n+1)q'},\qquad\tau=\frac{g_0\tau_{\beta}}{n+1},\qquad F_{\beta}=\tau\,\Pi_{\beta}\mathcal{J}^{*}(X_{g_0}+\tau)^{-1}\mathcal{J}\Pi_{\beta}.
```

We can realize $X_g$ for every $g\le g_0$. The sum of $`\frac{1}{2}\Vert\psi_{j+1}-\psi_j\Vert^2`$ over even $j$ is the mean of a projector. So is the sum over odd $j$, and the end gives a third projector. Each has weight $1/4$ in $X_g$. Since $\Lambda\le 2q'$, $n^2\ge 4q$ and $n\ge 3$, the marks at a vertex $`j<n`$ weigh at most $g_0(2q/n+2)\cdot 2/\Lambda\le 1/5$, and the mark at $n$ weighs at most $1/10$. The weights at any vertex sum to less than 1, so choosing a term in superposition gives $`X_g=\iota_0^{*}Y\iota_0`$. A call runs one segment forward and back, and $\mathcal{J}$ costs $T$.

**Lemma 10 (clock, precise form).** In this setting, let $`\tau_{\beta}\le 1`$, $\tau\le\eta'\le 1/8$ and $4(n+1)\sqrt{\tau}\le 1$, and put $\varkappa=|K|-1$. With the new filters, Lemma 3 holds with the bound $(1+\varpi)\tau_0\Lambda^2$, Lemma 4 holds unchanged, and Lemma 7 holds with

```math
\eta=6\eta'+5/\varkappa+5(n+1)\sqrt{\tau}.
```

The filters' Tests and the read of Lemma 7 take time

```math
T_1=\tilde{O}\bigg(T\Big(\frac{s_{\beta}q'}{2^{b/2}\varpi\tau_0\Lambda^2}\Big)^{1/2}\bigg).
```

Before proving this, we derive the form on the main page. Take $\varpi=1/32$ at test sites and $\varpi=1$ at read sites. Then Theorem 1 holds with this $\eta$, and with $1.07\Lambda^2(\hat{\varepsilon}+3\tau_0)$ as its first term. For a depth $d\ge 1$ and a slack $\delta\le 1$, take

```math
\tau_0=\frac{\delta}{10\Lambda^2},\qquad\zeta=d\zeta'=\frac{\delta}{4},\qquad\eta'=\frac{\delta}{36d},\qquad q'\ge\frac{1250\,d^2\cdot 2^{\bar{b}/2}}{\delta}.
```

Then $5d(n+1)\sqrt{\tau}\le\delta/100$, and the parts of the slack sum to at most $0.998\delta$. The main page's lower bound on $q$ lets us take $q'=2q$, and so $T_1=\tilde{O}(T\sqrt{q/\delta})$ for constant $`s_{\beta}`$.

### Bad challenges (Lemma 4)

*Proof of Lemma 10.* From here on $S$ is taken at $g_0$. Let $D$ say that the challenge lies in a set of density at most $\varepsilon$, and let $`\chi=\Pi_{\beta}\chi`$. The hops and the end vanish on $\mathcal{J}D\chi$, so $`\Vert S^{*}\mathcal{J}D\chi\Vert^2\le g_0\varepsilon\Vert D\chi\Vert^2/(n+1)`$. For any $\xi$,

```math
\Vert D\chi\Vert^2=\langle\mathcal{J}D\chi|\mathcal{J}\chi-S\xi\rangle+\langle S^{*}\mathcal{J}D\chi|\xi\rangle\le\Vert D\chi\Vert\big(\Vert\mathcal{J}\chi-S\xi\Vert+(\varepsilon\tau/\tau_{\beta})^{1/2}\Vert\xi\Vert\big).
```

Cauchy–Schwarz and Lemma 1 give $`D\Pi_{\beta}\preceq(1+\varepsilon/\tau_{\beta})F_{\beta}`$, as before.

### Forks (Lemma 3)

We must show that lucky states are still rare. Put $`\chi=\Pi_{\beta}\phi`$. By Lemma 1, it is enough to write $\mathcal{J}\chi=S\bar{\xi}$ with $\bar{\xi}$ short. The main page builds $\chi$ from one piece for each time, $`\xi_t=(ZP)^{(t)}(I_{t+1}-I_t)\phi`$, where $Z$ tests the grinding bits. Here each piece enters at its own vertex, and the hops carry it to the others, like a current along a wire. The new cost is the energy of that current.

Let $`\chi_j=\sum_{j(t)\le j}\xi_t`$ collect the pieces up to vertex $j$. This is 0 if there is no such $t$. Otherwise the main page's telescoping gives $`\chi_j=Z(1-P^{(t)})\phi+(ZP)^{(t)}I_{t+1}\phi`$ for the last such $t$, and $`\Pi_{\beta}\chi_n=\chi`$. For any list $\psi$, summation by parts gives $`\sum_t\langle\psi_{j(t)}|\xi_t\rangle+\sum_{j<n}\langle\psi_{j+1}-\psi_j|\chi_j\rangle=\langle\psi_n|\chi_n\rangle`$, and also

```math
\frac{1}{n+1}\sum_j\psi_j=\psi_n-\sum_{j<n}\frac{j+1}{n+1}(\psi_{j+1}-\psi_j).\qquad(\ddagger)
```

Together,

```math
\frac{\langle\psi|\mathcal{J}\chi\rangle}{\sqrt{n+1}}=\sum_t\langle\psi_{j(t)}|\xi_t\rangle+\sum_{j<n}\langle\psi_{j+1}-\psi_j|\chi_j-\frac{j+1}{n+1}\chi\rangle-\langle(1-\Pi_{\beta})\psi_n|\chi_n\rangle.
```

Since $\xi_t=\bar{P}^{(t)}\xi_t$, the three parts pair $\psi$ with the marks, the hops and the end. So $\mathcal{J}\chi=S\bar{\xi}$ for a vector $\bar{\xi}$ whose component at mark $t$ is $((n+1)/(g_0w_t))^{1/2}\xi_t$, and

```math
\langle F_{\beta}\rangle\le\tau\Vert\bar{\xi}\Vert^2\le\tau_{\beta}\sum_t\Vert\xi_t\Vert^2/w_t+8g_0\tau_{\beta}\sum_{j\le n}(\Vert\chi_j\Vert+\Vert\chi\Vert)^2.
```

The first part sums over the sites to at most $\tau_0\Lambda^2$, as on the main page.

For the second, we show that each query adds little to $\Vert Z(1-P^{(t)})\phi\Vert^2$. This is the mean at time $t$ of $Z+Z'$, where $Z'=(1-P)Z(1-P)-Z$, and it starts at 0. The mean of $Z$ is constant in time. $Z'$ lives on the plane of the uniform state $|+\rangle$ and $Z|+\rangle$, with trace $-2^{-b}$ and determinant $-2^{-b}(1-2^{-b})$, so its eigenvalues span at most $2^{1-b/2}$. Query $t$ changes its mean only on $I_t\phi$. Hence $`\Vert Z(1-P^{(t)})\phi\Vert^2\le 2^{1-b/2}\sum_{t'=1}^q\langle I_{t'}\rangle`$. With $(\mu_1+\mu_2+\mu_3)^2\le\frac{5}{4}\mu_1^2+10\mu_2^2+10\mu_3^2$, we get

```math
(\Vert\chi_j\Vert+\Vert\chi\Vert)^2\le\frac{5}{2}\cdot 2^{-b/2}\sum_{t'=1}^q\langle I_{t'}\rangle+10\cdot 2^{-b}\langle I_{t+1}\rangle+10\langle\Pi_{\beta}\rangle.
```

The average of this over $j$ is multiplied by $`8g_0\tau_{\beta}(n+1)=\frac{2}{5}\cdot 2^{b/2}\varpi\tau_0\Lambda^2/(q's_{\beta})`$. Over all sites, the three terms then give $\varpi\tau_0\Lambda^2/q'$ times at most $q$, $4\bar{r}$ and $4\cdot 2^{\bar{b}/2}\bar{r}$. These three numbers sum to at most $q'$.

### The read (Lemma 7)

Lemma 7 says that a *read* of a node returns a valid word (with effect $`E_{\lambda}`$) nearly as often as the node's symbol is true (with projector $M$), lucky states aside. We go by way of a second filter $`F'_g`$, which weighs the states that are hard to read.

Let $\iota$ be the main page's $`\iota_{\lambda}`$ without the register $|w\rangle$. Let $`X'_g=\tilde{S}\tilde{S}^{*}`$ have the same hops as $X_g$, and the end $`1-\iota\iota^{*}`$. Its mark $t$ sums the parts at time $t$ of the $`Q_{\Omega}`$ for valid words, and so tests whether the Fourier value of $a$ names one. With $\tau$ fixed as above, put $`F'_g=\tau\iota^{*}\mathcal{J}^{*}(X'_g+\tau)^{-1}\mathcal{J}\iota`$.

**A state that is hard to read has a false symbol, or is lucky.** Fix a valid $\Omega$ and a unit vector $`\chi=\Pi_{\lambda}\chi`$. Write $\mathcal{J}\chi=S\xi+\psi$, with $\xi$ optimal in Lemma 1. We carry this decomposition over to $\tilde{S}$ at $g_0$, with the isometry $`\iota_{\Omega}=\varkappa^{-1/2}\sum_{\gamma\ne 0}\mathrm{ph}(\gamma\langle a,\Omega\rangle)\otimes|\gamma\rangle`$. It has $`\iota^{*}\iota_{\Omega}=\Pi_{\lambda}M'`$, where $M'=M-(1-M)/\varkappa$. So it maps the hops and the end into those of $`X'_{g_0}`$. It does the same for the marks, because the projector $P_a$ on a uniform $a$ satisfies $P_a\succeq\bar{P}$. Hence $`\iota_{\Omega}S\xi=\tilde{S}\tilde{\xi}`$ with $\Vert\tilde{\xi}\Vert\le\Vert\xi\Vert$.

Also $`\iota_{\Omega}\chi=\iota M'\chi+\chi'`$, where $`\iota^{*}\chi'=0`$. The hops and the end can absorb $\chi'$: by (‡), $\mathcal{J}\chi'=\tilde{S}\xi'$ with $\Vert\xi'\Vert^2\le(n+1)(8n/3+4)\le 4(n+1)^2$. Therefore

```math
\mathcal{J}\iota\chi=\tilde{S}(\tilde{\xi}-\xi')+\iota_{\Omega}\psi+\mathcal{J}\iota(1-M')\chi.
```

The last two terms are the residual in Lemma 1. Its squared norm is at most $\Vert\psi\Vert^2+(1+1/\varkappa)^2\Vert(1-M)\chi\Vert^2+2\Vert M'(1-M')\Vert$, and the last norm is at most $(\varkappa+1)/\varkappa^2$. So it exceeds $\Vert\psi\Vert^2+\Vert(1-M)\chi\Vert^2$ by at most $4/\varkappa+3/\varkappa^2\le 5/\varkappa$. Since $\tau\Vert\xi\Vert^2\le 1$, we also have $\tau\Vert\tilde{\xi}-\xi'\Vert^2\le\tau\Vert\xi\Vert^2+4(n+1)\sqrt{\tau}+4(n+1)^2\tau$. So, on the image of $`\Pi_{\lambda}`$,

```math
F'_{g_0}\preceq 1-M+F_{\beta}+5/\varkappa+5(n+1)\sqrt{\tau}.
```

**The other states can be read.** It remains to find a read with $`E_{\lambda}\succeq 1-6\eta'-F'_{g_0}`$. The main page's Search will not do, because it might end on a hop, and only a mark names a word. We isolate the marks by differentiating in their strength $g$. Realize $`X'_g`$ as $`\iota_0^{*}Y\iota_0`$, let $Y'\preceq Y$ be the marks, and put

```math
\Upsilon_g=\sqrt{\tau}\,Y'\iota_0(X'_g+\tau)^{-1}\mathcal{J}\iota.
```

Since $`\iota_0^{*}Y'\iota_0=g\,\partial_gX'_g`$, we have $`\Upsilon_g^{*}\Upsilon_g=-g\,\partial_gF'_g`$. As $g$ falls from $g_0$ to 0, $`F'_g`$ rises to 1. So the weight that $\Upsilon_g$ puts on the marks, integrated over $\ln g$, is exactly $`1-F'_{g_0}`$. We approximate this integral by a sum, apply its terms in superposition, and amplify.

Let $C'$ be the least odd number for which $\sigma_0=\sin^2(\pi/2C')$ has $`1/\sigma_0\ge\ln(1/(\tau_{\beta}\eta'))`$. Put $k'=\lceil(1+3\eta')/(\sigma_0\eta')\rceil$ and $g_i=g_0(1+\eta')^{-i}$. The mean $\upsilon(g)$ of $`F'_g`$ in any state is convex and decreasing, so $`\upsilon(g_i)-\upsilon(g_{i-1})\le-\eta'g_i\upsilon'(g_i)\le(1+\eta')(\upsilon(g_{i+1})-\upsilon(g_i))`$. Summing,

```math
F'_{g_{k'}}-F'_{g_0}\preceq\eta'\sum_{i=1}^{k'}\Upsilon_{g_i}^{*}\Upsilon_{g_i}\preceq 1+\eta'.
```

Only the marks see $\mathcal{J}\iota\chi$, so the second form of Lemma 1 gives $`F'_g\succeq 1-g/(g_0\tau_{\beta})`$. Since $k'\ln(1+\eta')\ge 1/\sigma_0$, it follows that $`F'_{g_{k'}}\succeq 1-\eta'`$.

To apply the $`\Upsilon_{g_i}`$, put $i$ in a uniform superposition, and form $g_i$ as a product over the bits of $i$. Run the circuit of Test for $`X'_{g_i}`$, and project on its acceptance and on $Y'$. Without truncation, an accepting Test applies $\sum_j(1-\mu)\mu^j\mathrm{Rot}^j$, where $1-\mu=2\sqrt{\mu\tau}$ and $1+\mu=2\sqrt{\mu(1+\tau)}$ (Appendix A of the main page). On an eigenvector of $`X'_{g_i}`$ with eigenvalue $\sigma=\sin^2\theta$, the amplitude in $Y$ is

```math
\sum_j(1-\mu)\mu^j\sin((2j+1)\theta)=\frac{(1-\mu)(1+\mu)\sin\theta}{4\mu(\tau+\sigma)}=\frac{\sqrt{\tau+\tau^2}\sin\theta}{\tau+\sigma}.
```

So this step applies $`\sqrt{1+\tau}\,\Upsilon_{g_i}`$. Truncate the sum to $n'$ terms, where $\mu^{n'}\le\eta'/(7\sqrt{k'\eta'})$. That changes the operator by at most $2\mu^{n'}/(1-\mu^{n'})\le 0.3\eta'/\sqrt{k'\eta'}$. The step's effect $X''$ therefore satisfies

```math
1-2\eta'-F'_{g_0}\preceq k'\eta'X''\preceq(1+1.3\eta')^2\le 1+3\eta'.
```

In particular $X''\preceq\sigma_0$, so we can amplify without overshooting. Before projecting, apply the Grover rotation of this whole step $(C'-1)/2$ times. The ratio $\sin C'\theta/\sin\theta$ decreases up to $\theta=\pi/2C'$, so the success is $`E_{\lambda}\succeq X''/\sigma_0`$. With $\sigma_0k'\eta'\le 1+4\eta'$, this is at least $`1-6\eta'-F'_{g_0}`$.

The marks split by the word $\Omega$, so this read is a supply, whose isometry $`\iota_{\lambda}`$ includes $\mathcal{J}$ and the added registers. Like Test, it makes $\tilde{O}(1/\sqrt{\tau})$ calls of time $O(T/n)$ each, which gives $T_1$. ∎

## 5. What the clock saves

Section 10 of the main page [evaluates the bounds](../../code/quantum-proofs/logged-pcd-quantum-bound/bound_digits.py) with $T=q=2^{60}$, $d=64$ and $\delta=1/8$. For a short proof with illustrative parameters, which belong to no proved instance, the clock cuts the time of the programs that the hash must withstand from $2^{175.3}$ to $2^{155.9}$, and, with a random function as the yardstick for the hash, the digest length below which the bound is vacuous from 543 to 485 bits. At $\hat{\varepsilon}=2^{-127}$, over a field large enough to neglect the term $5d/(|K|-1)$ in the main page's form of Lemma 10, the bound on the error for one named leaf is then 0.16, mostly the slack $\delta$, plus the hash terms. It comes to 0.28 if each hash advantage is $2^{-18.6}$.

These figures need a path check of about $T/n=2^{29}$ steps. The Ligero instance takes $2^{54.6}$, and there the clock makes the programs $2^{6}$ times slower. A check that only read the $2^{46.5}$ coefficients would gain a factor of 4. The time $T$ must also cover the honest parties and the rule that names the leaf.

## What Lean checks

[The Lean development](../../lean/quantum-proofs/logged-pcd-quantum-bound/README.md) proves the inequalities of Lemmas 2(c), 6, 9 and 10 for explicit programs in finite dimensions, with Dephase's error bounded on returning histories only. For Lemma 8(a) it proves the correlated agreement theorem, the round errors, and (L) and (N) given that wires which meet a leaf's constraints contain a witness, and wires which meet a node's hold slices that pass Check. It models neither time nor the circuit for Check, so the node's property and parts (b) and (c) rest on the proof above.
