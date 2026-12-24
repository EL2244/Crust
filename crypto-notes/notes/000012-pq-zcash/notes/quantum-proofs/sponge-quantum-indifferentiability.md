# A sharper bound for the quantum indifferentiability of the sponge

[Proofs against quantum attackers](../../12-quantum-proofs.md) often treat a hash as a random function. But a sponge such as SHAKE is built from a public permutation, which an attacker can run forward or backward, in superposition. Does that give the attacker anything?

The usual way to answer no is *indifferentiability*. One builds a *simulator* that, given a random function, fakes a permutation whose sponge appears to be that function. An attacker against the sponge can then run the simulator itself, and so becomes an attacker against the random function. [Alagic, Carolan, Majenz and Tokat](https://eprint.iacr.org/2025/731) prove that the sponge on a uniformly random permutation is indifferentiable against quantum attackers. At rate $r$ and capacity $c$, their bound lasts up to about $2^{\min(r,c)/9}$ queries of a fixed length.

Here we prove, in the same ideal model, a bound that lasts up to about $2^{c/3}$ at every rate. At SHAKE256's capacity of 512 bits, that is $2^{171}$ queries against $2^{57}$, both before constants. Precisely, a quantum distinguisher whose queries cost $s$ calls to the permutation has advantage at most

```math
22\,s^{3/2}\,2^{-c/2}+9\,s^{3/2}\,2^{-(r+c)/2},
```

and the simulator answers each query with just two queries to the random function (Theorem 1). So a random function's bounds carry over to the sponge, both for collision resistance and for *collapsing*, its quantum strengthening (Corollary 24). Hashes of several rates on one permutation are covered at their least capacity. The proof rests on [Carolan's](https://eprint.iacr.org/2025/1734) compressed permutation oracle and on [Kim's](https://eprint.iacr.org/2026/2135) bound for its error, of which we give an elementary proof (Theorem 4). The same argument shows that prefix-free Merkle–Damgård chains over a random function are indifferentiable, with a bound of the same order (Theorem 25).

## The idea

A sponge's state has two parts. Message blocks are added into the *outer* part, of $r$ bits, and output is read from it. Only the permutation touches the *inner* part, of $c$ bits. Hashing a string of two blocks, $a$ and $b$, takes two calls to the permutation:

```math
(a,0)\mapsto(\rho_a,\kappa_a),\qquad(\rho_a\oplus b,\kappa_a)\mapsto(\rho_{ab},\kappa_{ab}).
```

The hash of $a$ is $\rho_a$, and the hash of $ab$ is $`\rho_{ab}`$.

The classical proof samples the permutation lazily and keeps a table of such pairs. As long as inner parts do not repeat, each one names the string that led to it, and the pairs reached from the zero state form a tree of strings. A simulator that sees $\kappa_a$ in a query knows that the attacker is extending $a$. It works out $b$, and answers with the random function's value at $ab$ and a fresh inner part. With $t$ pairs in the table, a random inner part repeats an old one with probability $`O(t\,2^{-c})`$, so $s$ queries go wrong with probability $`O(s^2\,2^{-c})`$.

A quantum attacker would notice such a table, since writing down a query measures it. A *compressed oracle* keeps the table in superposition instead, and lets a pair drop out when nothing depends on its value any longer. So in each world the attacker is entangled with something hidden. In the real world it is the permutation's table, and in the ideal world it is the random function and the simulator's memory. If an *isometry*, a linear map that preserves length, takes one joint state to the other while acting on the hidden side alone, then the attacker cannot tell the worlds apart.

The difficulty is that the simulator never sees queries to the hash. Suppose that the attacker asks for the hash of $ab$ and nothing else. The real table now holds both pairs above. In the ideal world the random function has been read at $ab$, but its value at $a$ is untouched and the simulator's memory is empty. Our map has to erase the first pair, and do so reversibly.

Two observations make this possible. The first pair stays in the table only because its value appears in the input of the second. If we file each pair under its string rather than its input, then nothing depends on $(\rho_a,\kappa_a)$. That value is left in a nearly uniform superposition, which we can map to "untouched". And we lose nothing by forgetting that $a$ was in the table, because $a$ is a prefix of $ab$. A tree is determined by its leaves, and our map always leaves a trace at a leaf.

This gives one isometry from tables to states of the ideal world, and we show that it nearly commutes with every query. The error at query $t$ is $`O(t^{1/2}\,2^{-c/2})`$, the square root of the classical probability, and the errors add up to $`O(s^{3/2}\,2^{-c/2})`$.

## 1. Statement

**The sponge.** Fix $r,c\ge 1$ and a cap $\ell\ge 1$ on the number of blocks, which keeps all registers finite and can be removed afterward (Section 5). Put $N=2^{r+c}$ and $\theta=2^{-c/2}$. Identify $[N]$ with $`\{0,1\}^{r+c}`$, and write a state as $x=(\bar{x},\hat{x})$, with outer part $`\bar{x}\in\{0,1\}^r`$ and inner part $`\hat{x}\in\{0,1\}^c`$. Adding to a state or a register always means XOR.

Let $\mathcal{W}$ be the set of nonempty strings of at most $\ell$ blocks of $r$ bits. We write $|w|$ for the number of blocks of $w$, $`w_{\le i}`$ for its prefix of $i$ blocks, and $\varepsilon$ for the empty string. For a permutation $\pi$ of $[N]$, the state $`u_{\pi}(w)`$ after absorbing $w$ and the output $`F_{\pi}(w)`$ are given by

```math
u_{\pi}(\varepsilon)=0,\qquad u_{\pi}(wm)=\pi(u_{\pi}(w)\oplus(m,0)),\qquad F_{\pi}(w)=\overline{u_{\pi}(w)}.
```

This one function also covers long outputs, because squeezing is the same as absorbing zero blocks. Suppose that the padding $\text{pad}$ is injective and that the last block of $\text{pad}(M)$ is always nonzero. Then the strings $`\text{pad}(M)\,0^{rj}`$ for $j\ge 0$ are distinct, and $`F_{\pi}(\text{pad}(M)\,0^{rj})`$ is output block $j$ of the sponge on $M$, whenever $|\text{pad}(M)|+j\le\ell$.

**The two worlds.** A *distinguisher* $A$ is a quantum algorithm whose initial state is independent of its oracles. It makes two kinds of query, each in superposition and under a quantum control bit.

- A *construction query of length* $k\le\ell$ goes to a function $`f:\mathcal{W}\to\{0,1\}^r`$. It names a string $w$ with $|w|\le k$ and a set $`\Sigma\subseteq\{1,\ldots,|w|\}`$, and adds $`f(w_{\le i})`$ to a register $z_i$ for each $i\in\Sigma$. So one query can read several output blocks.
- A *primitive query* goes to the permutation. It acts on registers $|b,x,z\rangle$, which hold a direction $`b\in\{0,1\}`$, a point and the output.

In the *real world*, $`f=F_{\pi}`$, and a primitive query adds $\pi(x)$ to $z$ if $b=0$ and $\pi^{-1}(x)$ if $b=1$. In the *ideal world*, $f=F$ is a uniform function, and primitive queries are answered by a simulator $\mathsf{S}^F$, a unitary that keeps a state of its own and can query $F$.

The *cost* of $A$ counts $1$ for each primitive query and $2k-1$ for each construction query of length $k$. That is the number of calls to $\pi$ that it takes to absorb $k$ blocks and then erase the intermediate states. $A$ may measure as it goes, and choose the kind and the length of each query from the outcomes. Its cost is then that of its dearest run.

We compare the two worlds through *purifications* of the final state of $A$, which are pure states of a larger system that restrict to it.

**Theorem 1 (indifferentiability).** There is a simulator $\mathsf{S}$ that answers each primitive query with two queries to $F$, such that the following holds. Let $\pi$ be a uniform permutation of $[N]$, $`F:\mathcal{W}\to\{0,1\}^r`$ a uniform function, and $A$ a distinguisher of cost $s$. Then the final states of $`A^{F_{\pi},\pi}`$ and $A^{F,\mathsf{S}^F}$ have purifications at Euclidean distance at most

```math
\delta(s)=22\,s^{3/2}\,2^{-c/2}+9\,s^{3/2}N^{-1/2}.
```

For $s\ge 2^{10}$ the constant $22$ can be replaced by $12$.

A distance between purifications bounds the advantage. It also bounds the change in the *square root* of the probability of any outcome, which says much more about rare events. An event that is impossible in the ideal world has probability at most $\delta(s)^2$ in the real one.

**Corollary 2 (probabilities).** For every event $\mathcal{E}$ determined by the final registers of $A$,

```math
\left|\sqrt{\Pr[\mathcal{E}:A^{F_{\pi},\pi}]}-\sqrt{\Pr[\mathcal{E}:A^{F,\mathsf{S}^F}]}\right|\le\delta(s),
```

and the distinguishing advantage of $A$ is at most $\delta(s)$.

*Proof.* Let $\psi,\psi'$ be the purifications and $\Pi$ the projector of $\mathcal{E}$, which acts on the registers of $A$. Then $`|\,\Vert\Pi\psi\Vert-\Vert\Pi\psi'\Vert\,|\le\Vert\psi-\psi'\Vert`$. The advantage is at most the trace distance of the two pure states, $(1-|\langle\psi,\psi'\rangle|^2)^{1/2}$. This is the distance from $\psi$ to the line through $\psi'$, so it is at most $\Vert\psi-\psi'\Vert$. ∎

**Remark 3 (using the theorem).** A security game is *single-stage* if its attacker keeps its whole state from start to finish. The game and the attacker together are then a distinguisher. Let the honest parties hash only inputs within the cap, counting the blocks that they squeeze, so that each of their calls is a construction query. Let the attacker make $q$ primitive queries, and let $s$ be $q$ plus the cost of those calls. By Corollary 2, the square root of the winning probability exceeds by at most $\delta(s)$ that of an attacker who makes $2q$ queries to a random function.

A random oracle on messages fixes only part of $F$, namely the bits that it outputs at the strings $`\text{pad}(M)\,0^{rj}`$. It gives one stream of bits for each message, so of two calls on one message the shorter output is a prefix of the longer. The simulator supplies all the other bits of $F$ from a compressed random function of its own, and makes at most one query to the oracle for each query to $F$. To find $M$ and $j$ from a string, it strips the zero blocks and inverts the padding, which must be efficient if time counts.

## 2. The compressed permutation oracle

[Zhandry's](https://eprint.iacr.org/2018/276) compressed oracle is the quantum form of lazy sampling. Hold a random function in registers, one for each input, each in the uniform superposition. A register that is still in that state is entangled with nothing, so we relabel the state as $\bot$, for "not in the table". A query *decompresses* one register by undoing the relabeling, reads it, and *compresses* it again. Carolan's oracle does the same for a permutation, where a new value must avoid those already in use.

A *record* is a partial injection $[N]\rightharpoonup[N]$, and the oracle's state is a superposition of records. For a record $J$ undefined at $x$, let $`|+_{x,J}\rangle`$ be the uniform superposition of its extensions $|J[x\to y]\rangle$, over $`y\notin\text{Im}\,J`$. The *compression* $`\mathsf{pC}_x`$ exchanges $|J\rangle$ and $`|+_{x,J}\rangle`$ for each such $J$, and fixes the orthogonal complement. The *lookup* $`\mathsf{P}_x`$, on a record $I$, adds $I(x)$ to the output register if $`x\in\text{Dom}\,I`$, and otherwise does nothing. A forward query is

```math
\mathsf{cpO}_x=\mathsf{pC}_x\,\mathsf{P}_x\,\mathsf{pC}_x,
```

and an inverse query is its conjugate by $|I\rangle\mapsto|I^{-1}\rangle$. Each query adds at most one pair to the record.

A lookup that finds nothing looks like a lookup that finds zero. To tell them apart we use Kim's *marked* queries (Section 2.3 of [that paper](https://eprint.iacr.org/2026/2135)), which add $(1,I(x))$ in place of $I(x)$. The extra bit is the *flag*. A marked query to an actual permutation adds $(1,\pi^{\pm 1}(x))$.

The compressed oracle is not a perfect imitation of a permutation, but it is a very good one.

**Theorem 4 (records, after Kim).** Let $N\ge 64$, and let an algorithm whose initial state is independent of the oracle make $q$ coherently controlled forward or inverse queries, ordinary or marked. Then its final states with a uniform permutation, and with $\mathsf{cpO}$ started on the empty record, have purifications at distance at most $4q/\sqrt{N}$.

[Carolan](https://eprint.iacr.org/2025/1734) (Theorem 5.19) proves a bound of $O(q^3N^{-1/4})$ in trace distance, for ordinary queries and $N$ a power of 4. The bound above is Kim's Theorem 1, which covers all $N$ and $q\le N/4$. [Carolan and Majenz](https://arxiv.org/abs/2609.28469) (Theorem 4.2) prove a bound of the same order, about $60/\sqrt{N}$ for each query, and extend it to ideal ciphers. Our proof follows the plan of Kim's Section 3, and replaces its representation theory of $S_N$ by the direct counting of Lemmas 6 to 9.

## 3. Proof of Theorem 4

A uniform permutation is purified by the uniform superposition of all permutations. Learning a record $I$ leaves the superposition $v_I$ of the permutations that agree with it, so we would like to identify $v_I$ with the basis state $|I\rangle$. But the $v_I$ are not orthogonal, or even linearly independent: summing over all the values at a new point gives back the smaller record.

The remedy is to keep only the combinations of records in which such sums vanish. On those, the identification is nearly an isometry once it is rescaled (Lemma 8), and $`\mathsf{pC}_x`$ is nearly the same as conditioning on the value at $x$ (Lemma 9). The states $v_I$ and the spaces that they span come from [Rosmanis](https://arxiv.org/abs/2103.08975), and the vanishing sums from Kim's Lemma 2. [Foxman et al.](https://eprint.iacr.org/2026/1510) (Section 7) also study spaces of distinct tuples with vanishing sums.

### Harmonic vectors

Fixing one value of a permutation leaves a bijection on $N-1$ points, so we work with any two sets $X,Y$ of $n$ elements. Let $`\mathbf{I}_t`$ be the set of partial injections $X\rightharpoonup Y$ of size $t$, and put $`\mathcal{D}_t=\mathbb{C}^{\mathbf{I}_t}`$. Write $J+(x,y)$ for $`J\cup\{(x,y)\}`$. For $`I\in\mathbf{I}_t`$, define

```math
v_I=\frac{1}{\sqrt{(n-t)!}}\sum_{\tau\supseteq I}|\tau\rangle,\qquad\Phi|I\rangle=v_I,\qquad\mathcal{A}_t=\Phi\mathcal{D}_t,
```

where $\tau$ ranges over bijections $X\to Y$. For $`x\notin\text{Dom}\,J`$ we have $`\sum_yv_{J+(x,y)}=\sqrt{n-|J|}\,v_J`$, and symmetrically for $`y\notin\text{Im}\,J`$. In particular $`\mathcal{A}_{t-1}\subseteq\mathcal{A}_t`$.

**Definition 5 (harmonic vectors).** A vector $`h\in\mathcal{D}_t`$ is *harmonic* if, for all $`J\in\mathbf{I}_{t-1}`$,

```math
\sum_yh(J+(x,y))=0\ \text{ for each }x\notin\text{Dom}\,J,\qquad\sum_xh(J+(x,y))=0\ \text{ for each }y\notin\text{Im}\,J.
```

Let $`\mathcal{V}_t`$ be the space of harmonic vectors, with $`\mathcal{V}_0=\mathcal{D}_0`$, and put $`\mathcal{V}_{\le q}=\bigoplus_{t\le q}\mathcal{V}_t`$.

For $t=1$, a harmonic vector is a matrix whose rows and columns sum to zero, such as $h=|(x,y)\rangle-|(x,y')\rangle-|(x',y)\rangle+|(x',y')\rangle$. Two of these records that share an input or an output have orthogonal images, since no bijection extends both. Two that share neither have images with inner product $1/(n-1)$. So $\Vert\Phi h\Vert^2=4+4/(n-1)$, which is $\Vert h\Vert^2$ times $n/(n-1)$. At size $t$ the factor will be $n/(n-t)$, up to a small error.

What makes harmonic vectors easy to compute with is that a sum over the many values outside a set can be traded for a sum over the few inside it.

**Lemma 6 (trading sums).** Let $`h\in\mathcal{V}_t`$ and $`J\in\mathbf{I}_{t-k}`$, let $`x_1,\ldots,x_k\notin\text{Dom}\,J`$ be distinct, and let $`Y_0\subseteq Y\setminus\text{Im}\,J`$. The sum of $h(J+(x_1,y_1)+\cdots+(x_k,y_k))$ over distinct $`y_i\notin Y_0\cup\text{Im}\,J`$ equals $(-1)^k$ times the sum over distinct $y_i\in Y_0$. The same holds with $X$ and $Y$ exchanged.

*Proof.* Let $\Xi_i$ be the sum with $y_1,\ldots,y_i$ in $Y_0$ and the other values outside it. In $`\Xi_i+\Xi_{i+1}`$ the value $`y_{i+1}`$ ranges over everything that the others leave free. Since $h$ is harmonic, $`\Xi_i=-\Xi_{i+1}`$. ∎

**Lemma 7 (inner products).** Let $`h\in\mathcal{V}_t`$, let $j$ be an integer with $0\le t+j\le n$, and let $`I\in\mathbf{I}_{t+j}`$. Then

```math
\langle v_I|\Phi h\rangle=\sum_{k=0}^{\min(t,\,n-t-j)}\gamma_{j,k}\sum_{J\subseteq I,\ |J|=t-k}\ \sum_{\sigma}h(J\cup\sigma),\qquad\gamma_{j,k}=\frac{(n-t-j-k)!}{\sqrt{(n-t)!\,(n-t-j)!}},
```

where $\sigma$ ranges over the partial injections of size $k$ from $\text{Dom}(I\setminus J)$ to $\text{Im}(I\setminus J)$.

*Proof.* For $`I'\in\mathbf{I}_t`$, the inner product $`\langle v_I|v_{I'}\rangle`$ vanishes unless $I\cup I'$ is a partial injection. In that case $I'=J\cup J'$, where $J=I\cap I'$ and $J'$ avoids $`\text{Dom}\,I`$ and $`\text{Im}\,I`$. Counting the bijections that extend both shows that the inner product is $`\gamma_{j,|J'|}`$. Write the sum over $J'$ of size $k$ as $1/k!$ times a sum over ordered $k$-tuples of inputs and of outputs. Apply Lemma 6 to the outputs, with $Y_0=\text{Im}(I\setminus J)$, and then to the inputs. The two signs cancel. ∎

For $j=0$, the two inner sums choose $k$ pairs of $I$ and permute their outputs in every way. Let $`\mathsf{M}_k`$ be this operator on $`\mathcal{D}_t`$, so that $`(\mathsf{M}_kh)(I)=\sum_J\sum_{\sigma}h(J\cup\sigma)`$. It preserves the domain of a record, and $`\mathsf{M}_0=1`$ and $`\mathsf{M}_1=t`$. Its row sums are $\binom{t}{k}k!$, so $`\Vert\mathsf{M}_k\Vert\le t^k`$.

The operator is also positive, since $`\mathsf{M}_k=\sum|\omega\rangle\langle\omega|`$. This sum has a term for each $`J\in\mathbf{I}_{t-k}`$ and each pair of $k$-subsets $`X'\subseteq X\setminus\text{Dom}\,J`$ and $`Y'\subseteq Y\setminus\text{Im}\,J`$, with $`\omega=\sum_{\sigma}|J\cup\sigma\rangle`$ over the bijections $\sigma:X'\to Y'$.

Now fix $`q<N/3`$. For $`n\in\{N-1,N\}`$ and $t\le q$, define the scale factor, the rescaled map and the error by

```math
\nu_t^{(n)}=\frac{n}{n-t},\qquad\Psi=(\nu_t^{(n)})^{-1/2}\,\Phi\ \text{ on }\mathcal{V}_t,\qquad\eta=\frac{q^2}{(N-2q)(N-3q)}.
```

**Lemma 8 (a near isometry).** Let $`n\in\{N-1,N\}`$ and $t\le q$.

1. $|\langle\Phi\xi,\Phi h\rangle-\nu_t^{(n)}\langle\xi,h\rangle|\le\eta\Vert\xi\Vert\Vert h\Vert$ for $`\xi\in\mathcal{D}_t`$ and $`h\in\mathcal{V}_t`$.
2. $`\Phi\mathcal{V}_t\perp\mathcal{A}_{t-1}`$, and $`1\le\Psi^{*}\Psi\le 1+\eta`$ on $`\mathcal{V}_{\le q}`$.
3. $`\Psi\mathcal{V}_{\le t}=\mathcal{A}_t`$.

*Proof.* (1) Lemma 7 with $j=0$ says that $`\langle\Phi\xi,\Phi h\rangle=\sum_k\gamma_{0,k}\langle\xi,\mathsf{M}_kh\rangle`$. The terms $k\le 1$ give the factor $1+t/(n-t)=\nu_t^{(n)}$. The terms $k\ge 2$ form a positive operator of norm at most $`\sum_{k\ge 2}(t/(n-2t+1))^k\le\eta`$.

(2) For $`j<0`$ there is no $\sigma$ in Lemma 7, since $`|I\setminus J|=j+k<k`$. So $`\Phi\mathcal{V}_t\perp\mathcal{A}_{t-1}`$. Harmonic vectors of different sizes thus have orthogonal images, and within one size the bounds follow from the proof of (1).

(3) The orthogonal complement of $`\mathcal{V}_t`$ in $`\mathcal{D}_t`$ is spanned by the vectors $\sum_y|J+(x,y)\rangle$ and $\sum_x|J+(x,y)\rangle$, whose images lie in $`\mathcal{A}_{t-1}`$. Now use induction on $t$. ∎

### Conditioning on one value

Let $X=Y=[N]$ and fix a query point $x$. A query to the true permutation is a plain lookup on records that are defined at $x$, so we want to rewrite each state in terms of such records.

Let $`\mathcal{V}_t^x`$ consist of the vectors $\xi=\sum_y\sum_J\xi_y(J)|J+(x,y)\rangle$ in which each $\xi_y$ is harmonic of size $t$ for the sets $`X\setminus\{x\}`$ and $`Y\setminus\{y\}`$. Put $`\mathcal{V}_{\le t}^x=\bigoplus_{t'\le t}\mathcal{V}_{t'}^x`$, and let $\Psi^x=(\nu_t^{(N-1)})^{-1/2}\Phi$ on $`\mathcal{V}_t^x`$.

The bijections $\tau$ with $\tau(x)=y$ correspond to the bijections $`X\setminus\{x\}\to Y\setminus\{y\}`$, and $`v_{J+(x,y)}`$ corresponds to the vector $v_J$ for these smaller sets. So we can apply Lemma 8 with $n=N-1$ for each $y$. It gives $`1\le\Psi^{x*}\Psi^x\le 1+\eta`$ on $`\mathcal{V}_{\le q}^x`$, and $`\mathcal{A}_t\subseteq\Psi^x\mathcal{V}_{\le t}^x\subseteq\mathcal{A}_{t+1}`$ for $t\le q$.

There is therefore a unique map $`\Lambda:\mathcal{V}_{\le q}\to\mathcal{V}_{\le q}^x`$ with $\Psi^x\Lambda=\Psi$. It is the exact way to decompress at $x$, since it changes the records without changing the superposition of permutations that they stand for. Carolan's operator is close to it.

**Lemma 9 (decompression).** $`\Vert\Lambda-\mathsf{pC}_x\Vert^2\le((N-1)^{-1}+4\eta)\sqrt{1+\eta}`$ on $`\mathcal{V}_{\le q}`$.

*Proof.* For $`h\in\mathcal{V}_t`$ write $h=h^x+h'$, with $h^x$ supported on the records defined at $x$ and $h'$ on the others. Let $`\mathsf{E}|J\rangle=|+_{x,J}\rangle`$. Since $h$ is harmonic, $h^x$ is orthogonal to the range of $\mathsf{E}$, and so $`\mathsf{pC}_xh=h^x+\mathsf{E}h'`$.

We show that $\langle\Psi^x\xi,\Psi h\rangle$ is close to $`\langle\xi,\mathsf{pC}_xh\rangle`$ for every $`\xi\in\mathcal{V}_{\le q}^x`$, and then take $\xi=\Lambda h$. Start with $`\xi\in\mathcal{V}_{t+j-1}^x`$, which is supported on records of size $t+j$, and compute $\langle\Phi\xi,\Phi h\rangle$. Three cases are immediate.

- For $`j<0`$ it vanishes, by Lemma 8(2).
- For $j\ge 2$ it vanishes by Lemma 8(2) with $n=N-1$, because the component of $\Phi h$ with $\tau(x)=y$ lies in the space $`\mathcal{A}_t`$ of the remaining points.
- For $j=0$ it equals $\nu_t^{(N)}\langle\xi,h^x\rangle$ up to $\eta\Vert\xi\Vert\Vert h\Vert$, by Lemma 8(1).

For $j=1$, Lemma 7 gives $`\sum\gamma_{1,k}\,h(J\cup\sigma)\,\overline{\xi(J\cup\beta)}`$. Here $\beta$ has size $k+1$ and uses one more input and one more output than $\sigma$, say $`\text{Dom}\,\beta=\text{Dom}\,\sigma\cup\{x'\}`$ and $`\text{Im}\,\beta=\text{Im}\,\sigma\cup\{y'\}`$. If $x\in\text{Dom}(J\cup\sigma)$, the sum over $x'$ vanishes because the $\xi_y$ are harmonic. Otherwise $x'=x$, and the terms with $\beta(x)\ne y'$ vanish in the same way after summing over $y'$. There remains

```math
\sum_k\gamma_{1,k}\sqrt{N-t}\;\langle\xi,\mathsf{E}\mathsf{M}_kh'\rangle.
```

The terms $k\le 1$ give $\nu_t^{(N-1)}\langle\xi,\mathsf{E}h'\rangle$, and the others at most $`\sum_{k\ge 2}(t/(N-2t))^k\Vert\xi\Vert\Vert h\Vert\le\eta\Vert\xi\Vert\Vert h\Vert`$.

Now rescale, putting $\Psi^x\xi$ and $\Psi h$ in place of $\Phi\xi$ and $\Phi h$. The error terms do not increase. The main terms have the factors $\sqrt{N/(N-1)}$ on $h^x$ and $\sqrt{1+t/(N(N-1-t))}$ on $\mathsf{E}h'$, and both lie in $[1,1+\frac{1}{2(N-1)}]$.

Finally, let $`h\in\mathcal{V}_{\le q}`$, $\xi=\Lambda h$ and $p=\Vert\Psi h\Vert^2=\langle\Psi^x\xi,\Psi h\rangle$. Sum over the components of $h$ of each size. Their vectors $h^x$ and $\mathsf{E}h'$ are all pairwise orthogonal, so

```math
\text{Re}\langle\xi,\mathsf{pC}_xh\rangle\ge p-\left(\frac{1}{2(N-1)}+2\eta\right)\Vert\xi\Vert\Vert h\Vert.
```

Both $\Vert\xi\Vert^2$ and $\Vert h\Vert^2$ are at most $p$, and $p\le(1+\eta)\Vert h\Vert^2$. The claim follows by expanding $`\Vert\xi-\mathsf{pC}_xh\Vert^2`$. ∎

*Proof of Theorem 4.* Unit vectors are at distance at most $2$, so we may assume $q\le\sqrt{N}/2$. (This step is what sets the constant 4.) Purify the permutation by the state $`v_{\emptyset}`$. All spaces and operators are now tensored with the registers of the algorithm, whose own operations commute with $\Psi$. Let $`h_i\in\mathcal{V}_{\le i}`$ be the preimage under $\Psi$ of the state after $i$ queries. Then $h_0$ has the empty record, and $\Vert h_i\Vert\le 1$.

Both oracles are block diagonal in the control bit, the direction and the query point, so we fix these. A forward query $`\mathcal{O}_x`$ to the permutation, ordinary or marked, satisfies $`\mathcal{O}_x\Psi^x=\Psi^x\mathsf{P}_x`$, and $`\mathsf{P}_x`$ preserves each $`\mathcal{V}_t^x`$. So for $`h\in\mathcal{V}_{\le i}`$ with $`i<q`$, the vector $`\mathcal{O}_x\Psi h=\Psi^x\mathsf{P}_x\Lambda h`$ lies in $`\mathcal{A}_{i+1}`$. Its preimage $\tilde{h}$ satisfies $`\Lambda\tilde{h}=\mathsf{P}_x\Lambda h`$, and hence

```math
\Vert\tilde{h}-\mathsf{cpO}_xh\Vert=\Vert\mathsf{pC}_x\tilde{h}-\mathsf{P}_x\mathsf{pC}_xh\Vert\le\Vert(\mathsf{pC}_x-\Lambda)\tilde{h}\Vert+\Vert(\Lambda-\mathsf{pC}_x)h\Vert.
```

Lemma 9 bounds both terms. Inverse queries are symmetric, and the errors of successive queries add because $\mathsf{cpO}$ is unitary.

It remains to turn $h_q$ into an exact purification. With $`\Gamma=\Psi^{*}\Psi`$, the isometry $`\Gamma^{-1/2}\Psi^{*}`$ on $`\mathcal{A}_q`$ maps the final state to $\Gamma^{1/2}h_q$, which is within $\eta/2$ of $h_q$. The total distance is at most

```math
2q\,((N-1)^{-1}+4\eta)^{1/2}(1+\eta)^{1/4}+\eta/2\le 3.2\,q/\sqrt{N},
```

because $N\ge 64$ and $q\le\sqrt{N}/2$ give $N\eta\le 0.352$ and $`\eta/2\le 0.006\,q/\sqrt{N}`$. ∎

## 4. Reflections

From here on, every compression is a reflection that exchanges $\bot$ with a uniform superposition. We need two facts about it: it hardly changes if a few values are left out of the superposition, and it hardly moves a state that is confined to a few values.

For orthogonal unit vectors $e$ and $a$, let $\text{Sw}(a)=1-|e-a\rangle\langle e-a|$ be the reflection that exchanges them. Consider a register with basis $`X\cup\{\bot\}`$, and take $e=|\bot\rangle$. For nonempty $B\subseteq X$, let $|B\rangle$ be the uniform superposition over $B$, and put $C_B=\text{Sw}(|B\rangle)$. We write $C=C_X$, $|+\rangle=|X\rangle$ and $`C_{\emptyset}=1`$.

**Lemma 10 (leaving values out).** Let $a,b$ be unit vectors orthogonal to $e$, with $\langle a,b\rangle=\sqrt{1-\zeta}$ and $0\le\zeta\le 1/2$. Then $\Vert\text{Sw}(a)-\text{Sw}(b)\Vert\le 1.5\sqrt{\zeta}$. In particular $`\Vert C_{B'}-C_B\Vert\le 1.5\sqrt{\zeta}`$ if $B\subseteq B'$ and $|B|\ge(1-\zeta)|B'|$.

*Proof.* Put $\mu=1-\sqrt{1-\zeta}$, so that $\zeta=2\mu-\mu^2$ and $\mu\le 0.3$. Since $\Vert e-a\Vert^2=\Vert e-b\Vert^2=2$ and $\langle e-a,e-b\rangle=2-\mu$, the difference has norm $\sqrt{4\mu-\mu^2}$. Its square is $\zeta$ times $(4-\mu)/(2-\mu)$, and that factor is at most $2.25$. ∎

**Lemma 11 (moving a few values).** Let $Q$ be a projector with $Qe=0$. Then $`\Vert(\text{Sw}(a)-1)Q\Vert=\sqrt{2}\,\Vert Qa\Vert`$.

*Proof.* $(\text{Sw}(a)-1)Q=|e-a\rangle\langle a|Q$. ∎

## 5. The simulator

The simulator follows the classical strategy, with two compressed tables. The table $K$ holds the inner parts of the tree's nodes, whose outer parts come from $F$. The table $O$ holds the values at points off the tree.

There is a register $`K_{w,\rho}`$ with basis $`\{0,1\}^c\cup\{\bot\}`$ for each $w\in\mathcal{W}$ and $`\rho\in\{0,1\}^r`$, and a register $O_x$ with basis $`[N]\cup\{\bot\}`$ for each $x\in[N]$. All start in $|\bot\rangle$, and an *entry* is a register that is not in that state. The inner part of $w$ is filed under $\rho=F(w)$, so that the simulator can read a node's whole value from its own table, without asking $F$. To break ties, we fix total orders on $`\mathcal{W}\times\{0,1\}^r`$, $\mathcal{W}$ and $[N]$.

The basic operation reports the simulated sponge state at a string $w$, or some function of that state.

**Definition 12 (reading a node).** For $w\in\mathcal{W}$, $`B\subseteq\{0,1\}^c`$ and a function $g$, let $R_w^B[g]$ be the following unitary.

1. Query $\rho=F(w)$ into a register initialized to $0$.
2. Apply $C_B$ to $`K_{w,\rho}`$.
3. Add $g(\rho,\kappa)$ to the output register, where $\kappa$ is the content of $`K_{w,\rho}`$, read as $0$ if it is $\bot$.
4. Apply $C_B$ again, and query $F(w)$ again to erase $\rho$.

Write $R_w[g]$ for $`B=\{0,1\}^c`$ and $`R_w^{\kappa^{*}}[g]`$ for $`B=\{0,1\}^c\setminus\{\kappa^{*}\}`$, and omit $g$ when it is the identity. The marked form also adds $1$ to a flag bit.

Why leave out a value $`\kappa^{*}`$? The simulator decides what to do by searching $K$ for the query's inner part $`\kappa^{*}`$, and afterward it must erase that decision by searching again. So its answer must neither create nor remove an entry equal to $`\kappa^{*}`$. The price is small: by Lemma 10, $`\Vert R_w^{\kappa^{*}}[g]-R_w[g]\Vert\le 3\theta`$.

**A forward query at $x$.** Put $`\kappa^{*}=\hat{x}`$.

- If $`\kappa^{*}=0`$, the query starts a string. Apply $`R_{\bar{x}}^{\kappa^{*}}`$.
- Otherwise, if $`K_{w,\rho}=\kappa^{*}`$ for some $(w,\rho)$ with $`|w|<\ell`$, take the least such pair. The query extends $w$ by the block $m=\bar{x}\oplus\rho$. Apply $`R_{wm}^{\kappa^{*}}`$.
- Otherwise the query is off the tree. Apply $C\mathsf{P}C$ to $O_x$, where $\mathsf{P}$ adds the content of $O_x$, unless it is $\bot$, to the output register.

**An inverse query at $`y=(\rho^{*},\kappa^{*})`$.**

- If $`K_{w,\rho^{*}}=\kappa^{*}`$ for some $w$, take the least such $w$, and write $w=vm$ with $m$ its last block. The answer is the state at the parent $v$, with $m$ added. So add $(m,0)$ if $v=\varepsilon$, and apply $`R_v^{\kappa^{*}}[(\rho,\kappa)\mapsto(m\oplus\rho,\kappa)]`$ if not.
- Otherwise, if $O_x=y$ for two or more $x$, add the least such $x$.
- Otherwise apply $V\mathsf{P}'V$ to the table $O$. The lookup $\mathsf{P}'$ adds the $x$ with $O_x=y$, if there is one. The compression $V$ takes each basis state $|J\rangle$ in which no register contains $y$, and exchanges it with the uniform superposition of $|J[x\to y]\rangle$ over $`x\notin\text{Dom}\,J`$. It is the identity if there is no such $x$, and on the orthogonal complement.

The operators $`R^{\kappa^{*}}`$ preserve the set of registers $`K_{w,\rho}`$ with content $`\kappa^{*}`$, and $V$ preserves the states with at most one register $O_x=y$. So the choice of case can be computed and then uncomputed. Each query is a unitary that makes two queries to $F$ and adds at most one entry.

**Removing the cap.** A query acts on a string of one block, or on a child or the parent of a string that has an entry. So after $t$ queries every entry of $K$ is named by a string of at most $t$ blocks. A distinguisher of cost $s$ makes at most $s$ primitive queries, and its construction queries have length at most $s$. Against it, the simulator that omits the test $`|w|<\ell`$ acts exactly as the one for $\ell=s$. Since $\delta(s)$ does not depend on $\ell$, Theorem 1 holds for strings of any length, with that one simulator.

**Running time.** After $q$ queries there are at most $q$ entries, each named by a point or by a string of at most $\ell$ blocks, where $\ell=q$ if there is no cap. Keep them in a list of $q$ slots, sorted by name, so that each basis state of the tables has one encoding. A reversible pass over the list finds the least entry that matches a query, or moves an entry to a work register and back. On that register, $C_B$ needs only a circuit that prepares $|B\rangle$. For $V$, move out the point with value $y$ and replace it by its rank among the points outside the remaining list, which takes another pass. So every compression comes down to preparing a uniform superposition over the integers below a bound, which takes $\text{poly}(r+c,\log 1/\epsilon)$ gates for an error $\epsilon$. A query thus takes $\tilde{O}(q\ell)$ operations on blocks, in a plain circuit, and adds $O(\epsilon)$ to $\delta(s)$.

## 6. Proof of Theorem 1

We pass from the real world to the ideal one in three moves. First we replace the permutation by the compressed oracle. Then we replace that by an *intermediate oracle*, under which the pairs reached from the zero state always form a tree. Last, we map its states to the ideal world by an isometry.

Put $\zeta_t=(2t+2)\theta^2$. This will bound the fraction of values that we leave out when the table holds $t$ pairs. We may assume $`12s^{3/2}\theta<2`$, since otherwise Theorem 1 is trivial. Then $N\ge 64$, $s\le N/4$, and $\zeta_t\le 1/2$ for $`t<s`$.

### 6.1 Construction queries as primitive queries

A construction query of length $k$ on $`w=m_1\cdots m_{|w|}`$ can be answered by running the sponge and then erasing its intermediate states. The following procedure does so, with fresh work registers $Z_1,Z_2,\ldots$ that afterward count as part of the purifying system.

1. For $i=1,\ldots,|w|-1$, make a marked forward query at $`u_{i-1}\oplus(m_i,0)`$ into $Z_i$. Here $u_0=0$, and $u_i$ is the answer in $Z_i$.
2. Make a forward query at $`u_{|w|-1}\oplus(m_{|w|},0)`$. Its output register has $`z_{|w|}`$ as its outer part if $|w|\in\Sigma$. All its other bits are in the uniform superposition, which no addition changes.
3. For each $i\in\Sigma$ with $`i<|w|`$, add the outer part of $Z_i$ to $z_i$.
4. Repeat the queries of step 1 in reverse order.

For $i>1$, the query at $`u_{i-1}\oplus(m_i,0)`$ is controlled on the flag of $`Z_{i-1}`$. The procedure always makes $2k-1$ controlled queries, some of which are switched off when the string is shorter than $k$.

With a true permutation all the flags are set, and the procedure equals the construction query. The distinguisher thus becomes an algorithm that makes $s$ primitive queries, and by Theorem 4 we may replace $\pi$ by $\mathsf{cpO}$ at distance $4s/\sqrt{N}$.

### 6.2 The intermediate oracle

A *database* is a partial function $J:[N]\rightharpoonup[N]$, which unlike a record need not be injective. A point $x\in[N]$ is *rooted in* $J$ if the sponge can reach it within $\ell$ blocks using pairs of $J$. That is, there are $x_1,\ldots,x_d=x$ with $d\le\ell$ and $`\hat{x}_1=0`$, such that $`x_i\in\text{Dom}\,J`$ and $`\hat{x}_{i+1}=\widehat{J(x_i)}`$ for all $`i<d`$. A shortest such sequence does not contain $x$ before its end. So for $`x\notin\text{Dom}\,J`$, the point $x$ is rooted in $J[x\to y]$ if and only if it is rooted in $J$.

A new node must not merge two branches of the tree, or attach an existing pair to it. So we make its inner part avoid the set

```math
L(J)=\{0\}\ \cup\ \{\hat{x}':x'\in\text{Dom}\,J\}\ \cup\ \{\widehat{J(x')}:x'\in\text{Dom}\,J\text{ is rooted in }J\},
```

which has at most $2|J|+1$ elements. Nor must an inverse query put a new pair on the tree. The intermediate oracle leaves out these choices, and otherwise makes no effort to stay injective.

**Definition 13 (the intermediate oracle).** The oracle $\mathsf{H}$ acts on the span of the databases, with one register for each point.

- For a forward query at $x$, let $J$ be the restriction of the database to $`[N]\setminus\{x\}`$. Apply $`C_B\mathsf{P}_xC_B`$ to register $x$, where $`B=\{y:\hat{y}\notin L(J)\}`$ if $x$ is rooted in $J$, and $B=[N]$ otherwise. A marked query uses the marked form of $`\mathsf{P}_x`$.
- For an inverse query at $y$, if some rooted point has value $y$, add the least such point. Otherwise, if two or more points have value $y$, add the least one. Otherwise apply $V'\mathsf{P}'V'$, where $V'$ is defined like $V$, but with $x$ ranging over the points outside $`\text{Dom}\,J`$ that are not rooted in $J$.

Each query acts unitarily on every block of a partition of the basis, so it is unitary. It adds at most one pair.

**Lemma 14 (the price of fresh inner parts).** On the span of the records of size at most $`t<s`$, a query to $\mathsf{H}$ and the same query to $\mathsf{cpO}$ differ in norm by at most $3\sqrt{\zeta_t}+3\sqrt{t/N}$.

*Proof.* For a forward query, fix the rest $J$ of the record. On register $x$ the operator $`\mathsf{pC}_x`$, extended by the identity, is $`C_{[N]\setminus\text{Im}\,J}`$. Compare both it and $C_B$ with $`C_{[N]}`$ by Lemma 10. The missing fractions are at most $t/N$ and $\zeta_t$, and each operator occurs twice.

For an inverse query at $y$, fix the record $J$ without its pair of value $y$. On the span of $|J\rangle$ and the $|J[x\to y]\rangle$, both oracles have the form $C_B\mathsf{P}'C_B$. For $\mathsf{cpO}$, the set $B$ holds all the points outside $`\text{Dom}\,J`$, of which there are at least $3N/4$. For $\mathsf{H}$ it leaves out the rooted ones, of which there are at most $(t+1)2^r$. That is a fraction of at most $\zeta_t$. ∎

**Definition 15 (collision-free databases).** A database $J$ is *collision-free* if the inner parts $\widehat{J(x)}$, for $`x\in\text{Dom}\,J`$ rooted in $J$, are nonzero and pairwise distinct.

The oracle $\mathsf{H}$ preserves the span of the collision-free databases. At a rooted point, the values in $B$ have inner parts outside $L(J)$, and the values outside $B$ are left unchanged. Every other change is at a point that is not rooted.

**Filing pairs under their strings.** A *tree* is a prefix-closed subset of $\mathcal{W}$. A string $w$ is *internal* in a tree $E$ if $wm\in E$ for some block $m$. Collision-free databases correspond bijectively to triples that consist of

- a tree $E$;
- values $G_w=(\rho_w,\kappa_w)$ for $w\in E$, with the $\kappa_w$ nonzero and pairwise distinct;
- a partial function $O$ on the points whose inner part is neither $0$ nor any $\kappa_w$ with $`|w|<\ell`$.

The string $w=vm$ stands for the point $(m\oplus\rho_v,\kappa_v)$, where $`(\rho_{\varepsilon},\kappa_{\varepsilon})=(0,0)`$.

From now on we hold such a database in registers $G_w$ for $w\in\mathcal{W}$ and $O_x$ for $x\in[N]$. Each has basis $`[N]\cup\{\bot\}`$, and the lookup $\mathsf{P}$ acts on it as in Section 5. We say that a basis state of these registers, whatever its values, *has tree* $E$ if $`E=\{w:G_w\ne\bot\}`$ is a tree.

If $x$ is rooted and $\hat{x}\ne 0$, there is exactly one $w\in E$ with $`|w|<\ell`$ and $\kappa_w=\hat{x}$. A forward query at $x$ leaves $G_w$ unchanged, and acts on the register of the child $w'=w(\bar{x}\oplus\rho_w)$. If $w'$ is internal, its inner part appears in its own children's inputs, so it lies in $L(J)$ and the query is a plain lookup $\mathsf{P}$. In effect, internal nodes are stored uncompressed, and all the other strings compressed.

### 6.3 An isometry to the ideal world

At a string $w$, the real world holds a value $(\rho,\kappa)$ in $G_w$. The ideal world holds $\rho$ in the random function and $\kappa$ in the simulator's table. We translate one string at a time.

Purify $F$ by registers $F_w$, each in the uniform superposition $|+\rangle$. Let $`\mathcal{H}_w`$ be the space of $F_w$ and all the $`K_{w,\rho}`$, and let $`|0_w\rangle=|+\rangle_{F_w}\otimes|\bot\cdots\bot\rangle`$ be its initial, untouched state. To give $\bot$ somewhere to go, we extend $`\mathcal{H}_w`$ by one more unit vector $`|*\rangle_w`$, orthogonal to the rest. This vector has no entries. All the operators $R_w^B[g]$, marked or not, and the queries to $F(w)$ act on it as the identity.

We use three isometries from $G_w$ into $`\mathcal{H}_w`$, the first of which is defined only on values other than $\bot$. In these formulas, the registers $`K_{w,\rho'}`$ with $\rho'\ne\rho$ hold $\bot$.

```math
\iota|\rho,\kappa\rangle=|\rho\rangle_{F_w}\otimes|\kappa\rangle_{K_{w,\rho}},
```

```math
U|\rho,\kappa\rangle=|\rho\rangle_{F_w}\otimes C|\kappa\rangle_{K_{w,\rho}},\qquad U|\bot\rangle=|*\rangle_w,\qquad U'=UC_{[N]}.
```

The map $\iota$ simply moves a value across. The map $U$ also compresses its inner part, and suits an internal node. It sends the uniform superposition $|[N]\rangle$ to $|0_w\rangle$, which is how the pair of the block $a$ disappears in our two-block example. The map $U'$ decompresses $G_w$ first, and suits all the other strings. It has $U'|\bot\rangle=|0_w\rangle$, so it maps every state orthogonal to $|\bot\rangle$ to a state orthogonal to $|0_w\rangle$. That is the trace left at a leaf.

**Definition 16 (the isometry).** On states with tree $E$, let $T$ be the tensor product of $U$ at the internal strings, $U'$ at all other strings, and the identity on $O$. For $w\in E$, let $T_w$ be the same product with $\iota$ at $w$.

**Lemma 17 (trees stay distinct).** Let $E\ne E'$ be trees. The image of a state with tree $E$, under $T$ or some $T_w$, is orthogonal to the image of a state with tree $E'$, under $T$ or some $`T_{w'}`$. In particular $T$ is an isometry, and it maps the empty database to the initial state of the ideal world.

*Proof.* Let $v$ be a longest string that lies in just one of the two trees, say $v\in E\setminus E'$. It is not internal in $E$: a child of $v$ in $E$ would be longer, and so would lie in $E'$, which is prefix-closed. So at $v$ the first image is orthogonal to $|0_v\rangle$, while the second is $|0_v\rangle$. ∎

Under these maps, reading a node in the real world is exactly the simulator's operation $R_w$.

**Lemma 18 (reading commutes with the maps).** $U\mathsf{P}=R_wU$ and $`U'\,C\mathsf{P}C=R_w\,U'`$. The same holds for marked queries, and for $R_w[g]$ when $\mathsf{P}$ adds $g(G_w)$.

*Proof.* On $|\rho,\kappa\rangle$, both $U\mathsf{P}$ and $R_wU$ add $(\rho,\kappa)$ to the output, and on $|\bot\rangle$ neither adds anything. The second identity follows from the first, since $U'C=U$. ∎

The simulator also has to *find* a node, by searching $K$ for its inner part, and $U$ and $U'$ have compressed that part. Fortunately, compression hardly disturbs a definite value. The next lemma says that the search almost always sees a node that matches, and almost never sees one that does not.

**Lemma 19 (finding a node).** Fix $`\kappa^{*}`$, and let $Q$ be the projector of $G_w$ onto the values with inner part $`\kappa^{*}`$, or onto a single value $`(\rho^{*},\kappa^{*})`$. Let $Q^K$ be the projector of $`\mathcal{H}_w`$ onto the states with an entry $`K_{w,\rho}=\kappa^{*}`$, for some $\rho$ in the first case and for $`\rho=\rho^{*}`$ in the second. For $`W\in\{U,U'\}`$:

1. $`\Vert(W-\iota)Q\Vert\le 2\sqrt{2}\,\theta`$;
2. $\Vert Q^KW\chi\Vert\le\theta\Vert\chi\Vert$ for all $\chi$ with $Q\chi=0$ and $\langle\bot|\chi\rangle=0$.

*Proof.* (1) Lemma 11 for $C$ on $`K_{w,\rho}`$, applied separately for each $\rho$, gives $`\Vert(U-\iota)Q\Vert=\sqrt{2}\,\theta`$. Lemma 11 for $`C_{[N]}`$ gives $`\Vert(U'-U)Q\Vert\le\sqrt{2}\,\theta`$.

(2) If a state $\chi'$ of $`K_{w,\rho}`$ is orthogonal to $`|\kappa^{*}\rangle`$ and $|\bot\rangle$, then $`\langle\kappa^{*}|C|\chi'\rangle=-\theta\langle+|\chi'\rangle`$. This gives the bound for $U$. For $U'$ we have $`U'\chi=U\chi-\langle[N]|\chi\rangle\,(|0_w\rangle-|*\rangle_w)`$, and the last two vectors have no entries. ∎

### 6.4 One primitive query

This is the heart of the proof. The intermediate oracle chooses what to do from the values in $G$, and the simulator from what it finds in $K$. Up to small errors, the simulator finds the node that $\mathsf{H}$ uses (Step 1), it finds no other (Step 2), and the two then do the same thing (Step 3).

**Proposition 20 (one primitive query).** Let $\psi$ be a unit vector supported on collision-free databases of size at most $`t<s`$, and let $\mathsf{H}$ and $\mathsf{S}$ denote one primitive query to the intermediate oracle and to the simulator. Then

```math
\Vert\mathsf{S}T\psi-T\mathsf{H}\psi\Vert\le 9.14\,\theta\sqrt{t+1}+3\sqrt{\zeta_t}+3\theta.
```

*Proof.* All the operators are block diagonal in the direction and the query point, so we fix these. A forward query with $`\kappa^{*}=0`$ acts on a string of one block and needs no search, so Step 3 below gives the claim by itself.

Otherwise, let $\alpha$ name the node that matches the query. For a forward query it ranges over the pairs $(w,\rho)$ with $`|w|<\ell`$, and $`\psi_{\alpha}`$ is the component of $\psi$ with $`G_w=(\rho,\kappa^{*})`$. For an inverse query it ranges over the strings $w$, and $`\psi_{\alpha}`$ is the component with $G_w=y$. In both cases we add a symbol $\emptyset$ for the component with no match. A collision-free database has at most one match, so $`\psi=\sum_{\alpha}\psi_{\alpha}`$. Put $`T_{\alpha}=T_w`$ and $`T_{\emptyset}=T`$.

On the ideal side, let $`\Pi_{\alpha}`$ project onto the states in which the least matching entry of $K$ is the one that $\alpha$ names, and $`\Pi_{\emptyset}`$ onto those with none. Then $`\mathsf{S}=\sum_{\alpha}\mathsf{S}_{\alpha}\Pi_{\alpha}`$, where $`\mathsf{S}_{\alpha}`$ is what the simulator does in that case, and $`\mathsf{S}_{\alpha}`$ commutes with $`\Pi_{\alpha}`$.

*Step 1.* We claim that $`\Vert\sum_{\alpha}(T-T_{\alpha})\psi_{\alpha}\Vert\le 2.83\,\theta\sqrt{t}`$. By Lemma 17 it suffices to consider one tree $E$. Sum over $\rho$ first, apply Lemma 19(1) to each $w\in E$, and apply the Cauchy–Schwarz inequality to these at most $t$ terms.

*Step 2.* We claim that $`\Vert\sum_{\alpha}(1-\Pi_{\alpha})T_{\alpha}\psi_{\alpha}\Vert\le 1.74\,\theta\sqrt{t}`$. The $`\Pi_{\alpha}`$ commute with the projectors onto $|0_v\rangle$, so it again suffices to consider one tree. The vector $`(1-\Pi_{\alpha})T_{\alpha}\psi_{\alpha}`$ is supported on basis states that have $n\ge 1$ matching entries other than the one that $\alpha$ names. A fixed set of matching entries occurs in at most $n+2\le 3n$ of these vectors, because $\alpha$ must be one of its members or $\emptyset$. Since $`T_{\alpha}`$ is a tensor product, Lemma 19(2) bounds the expectation of $n$ in $`T_{\alpha}\psi_{\alpha}`$ by $`t\theta^2\Vert\psi_{\alpha}\Vert^2`$. By Cauchy–Schwarz, the squared norm of the sum is at most $3t\theta^2$.

*Step 3.* We claim that $`\Vert\sum_{\alpha}\Pi_{\alpha}(\mathsf{S}_{\alpha}T_{\alpha}-T_{\alpha}\mathsf{H})\psi_{\alpha}\Vert\le 3\sqrt{\zeta_t}+3\theta`$. The terms are orthogonal, so it suffices to bound each one relative to $`\Vert\psi_{\alpha}\Vert`$.

- Take a forward query and $\alpha=(w,\rho)$. The query may add the child $w'$ to the tree or remove it. The only factor of $T$ that this can change is the one at $w$, and $T_w$ has $\iota$ there either way. If $w'$ is internal, then $`R_{w'}T_w=T_w\mathsf{P}`$ by Lemma 18, and $\mathsf{H}$ acts as $\mathsf{P}$. If not, then $`R_{w'}T_w=T_w\,C\mathsf{P}C`$, and $\mathsf{H}$ differs from $C\mathsf{P}C$ by at most $3\sqrt{\zeta_t}$. Finally, $`\Vert\mathsf{S}_{\alpha}-R_{w'}\Vert\le 3\theta`$.
- Take an inverse query and $\alpha=w=vm$. If $v=\varepsilon$, both sides add $(m,0)$. Otherwise $v$ is internal, so Lemma 18 applies at $v$, and the only error is the $3\theta$ for leaving out $`\kappa^{*}`$.
- If $\alpha=\emptyset$, both queries act on $O$. They coincide in the forward direction, and by Lemma 10 they differ by at most $3\sqrt{\zeta_t}$ in the inverse direction.

*Conclusion.* By Steps 1 and 2, $T\psi$ is within $`(2.83+1.74)\,\theta\sqrt{t}`$ of $`\sum_{\alpha}\Pi_{\alpha}T_{\alpha}\psi_{\alpha}`$. The simulator maps this vector to $`\sum_{\alpha}\Pi_{\alpha}\mathsf{S}_{\alpha}T_{\alpha}\psi_{\alpha}`$, which Step 3 compares with $`\sum_{\alpha}\Pi_{\alpha}T_{\alpha}\mathsf{H}\psi_{\alpha}`$. The query does not change which node matches, so $`\mathsf{H}\psi_{\alpha}=(\mathsf{H}\psi)_{\alpha}`$. Steps 1 and 2, applied to $\mathsf{H}\psi$ with its databases of size at most $t+1$, then take us to $T\mathsf{H}\psi$. ∎

### 6.5 One construction query

In the ideal world a construction query goes straight to $F$. But we may pretend that it runs the procedure of Section 6.1, with the operator $`R_{w_{\le i}}`$ in place of the query at $`u_{i-1}\oplus(m_i,0)`$, under the same control and with the same output register. Whatever this writes in the simulator's table, it erases again.

**Lemma 21 (the ideal procedure).** In the ideal world, the product of these operators and of the additions in step 3 equals the construction query to $F$, and the work registers return to $0$.

*Proof.* The vectors $`|*\rangle_v`$ never occur in the ideal execution. So after step 1 all the flags are set, and the outer part of $Z_i$ is $`F(w_{\le i})`$. Step 3 then adds $`F(w_{\le i})`$ to $z_i$. The operator of step 2 acts trivially on $K$, because the inner part of its output register is in the uniform superposition, and so it adds $F(w)$ to $`z_{|w|}`$ if $|w|\in\Sigma$. Together these two steps act as the construction query to $F$, which commutes with every $R_v$. Each controlled $R_v$ is an involution, and step 4 applies them in reverse order, so step 4 cancels step 1. ∎

It remains to compare the two procedures query by query. The ideal one knows which string it is extending. The real one knows only the previous answer, and extends the right string provided that this answer is still in the database. That is nearly certain, and we make it certain by projecting.

Let $\Pi^{(i)}$ be the projector onto the states in which the flag of $Z_i$ is $0$ or $`G_{w_{\le i}}`$ equals the answer in $Z_i$. The *projected execution* is the execution with $\mathsf{H}$ in which $\Pi^{(i)}$ is applied after the $i$-th query of step 1.

**Lemma 22 (one construction query).** In the projected execution:

1. each application of $\Pi^{(i)}$ changes the state by at most $2/\sqrt{N}$;
2. each query of the procedure, for block $i$ and on a state $\psi$ supported on databases of size at most $t$, satisfies $`\Vert R_{w_{\le i}}T\psi-T\mathsf{H}\psi\Vert\le 5.7\,\theta+3\sqrt{\zeta_t}`$.

*Proof.* We use induction on $i$ to show that, unless it is switched off, query $i$ acts on $`G_{w_{\le i}}`$. This is clear for $i=1$. After query $i$, on the branch with flag $1$ and answer $y$ in $Z_i$, that register is in the state $C_B|y\rangle$. Since $\Vert C_B|y\rangle-|y\rangle\Vert\le\sqrt{2/|B|}\le 2/\sqrt{N}$, this gives (1). Until query $i$ is repeated in step 4, the later queries act on longer strings and are block diagonal in the basis of $`G_{w_{\le i}}`$. So the register keeps the value $y$ to which it was projected, and $\mathsf{H}$ acts on $`G_{w_{\le i+1}}`$ in query $i+1$ and in its repetition.

For (2), both sides act trivially if the controlling flag is $0$, and $i=1$ is the case $`\kappa^{*}=0`$ of Proposition 20. Otherwise the parent and its value are written in the registers of $w$ and $`Z_{i-1}`$, which keep the components $`\psi_{\alpha}`$ orthogonal. So by Lemma 19(1), exchanging $T$ for $`T_{\alpha}`$ costs only $`2\sqrt{2}\,\theta`$, once before the query and once after. The forward case of Step 3 in the proof of Proposition 20 adds $3\sqrt{\zeta_t}$. ∎

### 6.6 Summation

The operations of $A$ and the additions of step 3 commute with $T$. Errors add from query to query, and because all the oracles are unitary, each comparison is needed only on the states of one of its two executions. We sum Lemma 14 along the execution with $\mathsf{cpO}$, whose databases are records. We sum Proposition 20 and Lemma 22 along the projected execution, whose databases are collision-free, and by Lemma 21 the other side of that comparison is the ideal world.

Before query $t+1$, the databases have size at most $t$. With its share of Theorem 4, that query contributes at most

```math
6\sqrt{\zeta_t}+9.14\,\theta\sqrt{t+1}+3\theta+3\sqrt{t/N}+4/\sqrt{N}\ \le\ 17.7\,\theta\sqrt{t+1}+3\theta+3\sqrt{t/N}+4/\sqrt{N}.
```

There are also fewer than $s/2$ projectors. Each contributes $4/\sqrt{N}$, since we compare the projected execution both with the unprojected one and with the ideal one.

Since $`\sum_{j\le s}\sqrt{j}\le\frac{2}{3}s^{3/2}+\frac{1}{2}\sqrt{s}`$, the terms in $\theta$ sum to at most $`(11.8\,s^{3/2}+8.9\sqrt{s}+3s)\,\theta`$. This is at most $22s^{3/2}\theta$ for $s\ge 2$, and at most $12s^{3/2}\theta$ for $s\ge 2^{10}$. For $s=1$ the single term is $`20.7\,\theta`$. The remaining terms sum to at most $(2s^{3/2}+6s)/\sqrt{N}\le 9s^{3/2}/\sqrt{N}$.

Finally, extend $T$ to an isometry on the span of all databases. It acts on the purifying system only, so it maps the purification given by Theorem 4 to another purification of the final state of $`A^{F_{\pi},\pi}`$. That purification is within $\delta(s)$ of the final state of the ideal world.

We have taken $A$ to be unitary, with the kind and length of each query fixed in advance. If it measures and chooses, record each outcome in the purifying system and argue by induction on the tree of outcomes. Each error above is at most a multiple of the length of the vector that it acts on. With each projector charged to the calls of its query, the multiple depends only on the cost so far. So a branch ends with at most the error that it inherits, plus its length times the terms still to come. The branches are orthogonal, and they share out the squares of errors and of lengths. Minkowski's inequality then bounds the total by the same sum. ∎

## 7. Bounds by size, collisions and collapsing

A reduction usually counts calls to the permutation plus blocks hashed. So let the *size* of a program be the number of its primitive queries plus the sum of the lengths of its construction queries, and put

```math
\Delta(t)=90\,t^{3/2}\,2^{-c/2}.
```

**Corollary 23 (by size).** Let $\mathsf{S}$ be the simulator of Theorem 1, which depends only on $r$, $c$ and $\ell$. Every distinguisher $A$ of size at most $t$, and more generally of cost at most $2t$, has advantage at most $\Delta(t)$. If its size is at most $t$, then $A^{F,\mathsf{S}^F}$ is a program that starts independent of $F$ and makes at most $2t$ queries to $F$.

*Proof.* Size $t$ gives cost $s\le 2t$, and $N^{-1/2}\le\theta$, so $\delta(s)\le 31(2t)^{3/2}\theta\le\Delta(t)$. Now use Corollary 2. A primitive query takes two queries to $F$, and a construction query at most one for each block. These are controlled queries, but each can be made with one plain query: when the control is $0$, swap the output register for one in the uniform superposition. ∎

We now carry two properties of a random function over to the sponge. Let $\text{cut}$ keep $\lambda$ fixed bits of an $r$-bit string, let $\text{pad}$ map messages injectively into $\mathcal{W}$, and consider the hash $h_f=\text{cut}\circ f\circ\text{pad}$. One construction query of length $\ell$ adds $h_f(M)$ to a register, if we put the unwanted output bits in the uniform superposition. In the ideal world this is one query to $F$.

The first property is collision resistance. A *finder* outputs two messages, and wins if they differ and have the same value of $h_f$. Let $`\text{Col}_F(q)`$ be the largest winning probability of a finder that starts independent of a uniform $F$ and queries it at most $q$ times.

The second is *collapsing*, [Unruh's](https://eprint.iacr.org/2015/361) quantum strengthening of collision resistance (Definition 22 there). It says that an attacker who holds a superposition of preimages of a digest cannot tell whether it has been measured, and it is used in reductions that rewind a quantum prover. We use Unruh's [game with $k$ sessions](https://eprint.iacr.org/2016/508) (Definition 8 there).

1. Stage 1 outputs classical digests $d_1,\ldots,d_k$, registers $X_1,\ldots,X_k$ whose basis is the set of messages, and a state. The program is *valid* if each $X_i$ surely holds preimages of $d_i$ under $h_f$.
2. Either all the $X_i$ are measured, or none is.
3. Stage 2 receives the registers and the state, and outputs a bit.

The *gap* is the change that measuring makes to the probability of output $1$, averaged over the oracle. Let $`\text{Clp}_F(q_1,q_2)`$ be the largest absolute gap of a valid program that starts independent of a uniform $F$, and queries it at most $q_1$ and $q_2$ times in its two stages. Stage 1 passes on its whole state, so this game is still single-stage in the sense of Remark 3.

**Corollary 24 (collisions and collapsing).** In the real world:

1. a finder of size at most $t-2\ell$ wins with probability at most $`\text{Col}_F(2t-2)+\Delta(t)`$;
2. a valid program whose stages have sizes at most $t_1-k\ell$ and $t_2$ has an absolute gap of at most $`\text{Clp}_F(2t_1,2t_2)+2\Delta(t_1+t_2)`$.

*Proof.* (1) Append two construction queries of length $\ell$ that test the output. This gives a distinguisher of size at most $t$, to which we apply Corollary 23. The ideal finder makes at most $2(t-2\ell)\le 2t-2$ queries to $F$.

(2) A program that is valid in the real world need not be valid in the ideal one, so we add a test. After stage 1, for each $i$, add $h_f(X_i)$ to a fresh register that holds $d_i$, and measure these $k$ registers. If some outcome is not $0$, *drop* the run, which means that the final bit is $0$. Otherwise go on, measuring the $X_i$ or not. This gives two distinguishers of size at most $t_1+t_2$. In the real world all the outcomes are $0$ and the state is unchanged, so their probabilities of output $1$ differ by the gap. Each probability moves by at most $\Delta(t_1+t_2)$ when we pass to the ideal world.

There, let stage 1 include the simulator and the test, and pass the simulator's registers on as part of its state. On a dropped run let it output $k$ copies of a fixed message and its digest, at the cost of one more query. This program is valid, since outcome $0$ projects each $X_i$ onto preimages of $d_i$. Its gap is the difference of the two ideal probabilities, and its stages make at most $2(t_1-k\ell)+k+1\le 2t_1$ and $2t_2$ queries to $F$. ∎

**Digests of several blocks.** At a small rate, one block is too short a digest. Let $\text{pad}$ be as in Section 1, with $|\text{pad}(M)|+j-1\le\ell$ for every message $M$, and let the hash keep $\lambda\le rj$ fixed bits of the first $j$ output blocks. One construction query of length $\ell$ still adds it to a register. In the ideal world these blocks form a uniform function $F'$ from messages to $rj$ bits, and the other values of $F$ are independent of it. Testing a digest takes one query to $F'$, and so does each query to $F$, as in Remark 3. So Corollary 24 and the bounds below hold with $`\text{Col}`$ and $`\text{Clp}`$ counting queries to $F'$, which takes the place of $F\circ\text{pad}$.

**The resulting bounds.** The function $F\circ\text{pad}$ is uniform, and the other values of $F$ are independent of it. So we can use our bounds for a truncated random function, which are Lemma Y in Section S3 of [a supplement to the quantum ledger reductions](quantum-ledger-reductions-segments.md). Put $p=2^{-\lambda}$, and let $kp\le 2^{-16}$. Then

```math
\text{Col}_F(q)\le\frac{4(q+4)^3p}{3(1-4p)},\qquad\text{Clp}_F(q_1,q_2)\le\left(2(q_1+2)^3+68k(q_2+1)^2\right)p.
```

Beside these, $\Delta(t)$ has the order of the *square root* of $`t^3\,2^{-c}`$, which matters when we want a small probability. For collisions the root can be removed. By the first bound of Corollary 2, part (1) also holds with $`(\text{Col}_F(2t-2)^{1/2}+\Delta(t))^2`$, which is $O(t^3(2^{-\lambda}+2^{-c}))$. The gap is a difference between two probabilities that need not be small, so the same step does not help there. Theorem M of [the collapsing bound for sponges](sponge-collapsing-bound.md) works directly with the same records and harmonic vectors. Its part (a) has the same order for collisions, and its part (b) removes the root on the capacity term of the gap.

**Other start values, and several hashes.** A fixed start value $v_0\ne 0$ changes nothing. The permutation $\pi'(x)=\pi(x\oplus v_0)\oplus v_0$ is uniform, a query to it in either direction is one query to $\pi$, and the states of the sponge on $\pi$ from $v_0$ are $`u_{\pi'}(w)\oplus v_0`$. A protocol may also use several domain-separated hashes. If they share the permutation, the capacity, the start value and one injective map into $\mathcal{W}$, then they are the single function $`F_{\pi}`$, truncated in several ways.

**Several rates.** Hashes of different rates that share the permutation, the start value and the padding pad10\*1 are covered too, at the least capacity among them. Let $r$ be the largest rate, and let each narrower outer part be the first bits of this one. A sponge of rate $`r'<r`$ is then $`F_{\pi}`$ on its blocks extended by $r-r'$ zeros, with each output block cut to $r'$ bits, and a call has the same number of blocks as before. The padding ends each padded message with a $1$, so the last $1$ of a string sits at position $r'$ of its block and tells the rates apart. The strings that different rates read are therefore distinct, squeezed blocks included, and in the ideal world their values are independent. With one random oracle for each hash, the simulator of Remark 3 answers a query to $F$ with at most one controlled query to each. This is the argument of [Bertoni, Daemen, Peeters and Van Assche](https://eprint.iacr.org/2011/499) (Theorem 3), and it holds unchanged for queries in superposition. The functions of FIPS 202 that share a rate are kept apart by their suffix bits.

## 8. Chains over a random function

The same isometry handles Merkle–Damgård chains. The proof is shorter, because a random function has no inverse and Zhandry's compressed oracle is exact for it.

**Chains.** Let $X$ be a finite set of points and $`Y=\{0,1\}^n`$, and let the *inner part* $\hat{y}$ of a value $y\in Y$ be $c\le n$ fixed bits of it. Let $\mathcal{W}$ now be any finite prefix-closed set of nonempty strings of blocks. Some of the strings that have no extension in $\mathcal{W}$ are *inputs*, and all the other strings are *inner*. A *chain* assigns a point $x(m)$ to each string $m\in\mathcal{W}$ of one block, and a point $x(vm,\kappa)$ to each longer string $vm\in\mathcal{W}$ and each $`\kappa\in\{0,1\}^c`$. We ask three things of it.

- The points $x(m)$ are distinct.
- For $\kappa\ne 0$, the point $x(vm,\kappa)$ is none of the $x(m')$, and it determines $\kappa$, which we call its *slot*.
- For $\kappa\ne 0$, the point $x(vm,\kappa)$ and the string $v$ determine $m$.

For a function $h:X\to Y$, put $u_h(m)=h(x(m))$ and $`u_h(vm)=h(x(vm,\widehat{u_h(v)}))`$, and let $F_h$ be the restriction of $u_h$ to the inputs. A primitive query adds $h(x)$, at cost $1$. A construction query of length $k$ and width $j$ names inputs $w^1,\ldots,w^j$ of at most $k$ blocks that differ only in their last block. It adds each $F_h(w^i)$ to a register $z_i$, at cost $2(k-1)+j$.

Merkle–Damgård hashing with a prefix-free padding and start value $0$ is the case $c=n$, $x(m)=(0,m)$ and $x(vm,\kappa)=(\kappa,m)$. The inputs are the padded messages, up to a cap on their length, and $\mathcal{W}$ holds their nonempty prefixes. Any other start value can take the place of $0$ throughout. The [chain of one-block BLAKE2b calls](chained-blake2b-oracles.md) that builds the oracles of our ledgers is another case, with $n=512$ and $c=320$.

**Theorem 25 (chains).** There is a simulator $\mathsf{S}$ that answers each primitive query with one query to $F$, such that the following holds. Let $h:X\to Y$ be a uniform function, $F$ a uniform function from the inputs to $Y$, and $A$ a distinguisher of cost $s$. Then the final states of $A^{F_h,h}$ and $A^{F,\mathsf{S}^F}$ have purifications at Euclidean distance at most $`22\,s^{3/2}\,2^{-c/2}`$.

*Proof.* We follow Sections 5 and 6, with $\theta=2^{-c/2}$, $\zeta_t=(2t+2)\theta^2$ and $C=C_Y$, and give what changes. We may assume $`22s^{3/2}\theta<2`$, so that $\zeta_t\le 1/2$ for $`t<s`$.

*The simulator.* It has a register $K_w$ for each inner string $w$ and a register $O_x$ for each point, all with basis $`Y\cup\{\bot\}`$ and all starting in $|\bot\rangle$. For an inner $w$, the operator $R_w^B$ applies $C_B$ to $K_w$, adds its content to the output, reading $\bot$ as $0$, and applies $C_B$ again. We write $R_w$ for $B=Y$ and $`R_w^{\kappa^{*}}`$ for $`B=\{y:\hat{y}\ne\kappa^{*}\}`$, which differ by at most $3\theta$. For an input $w$, both symbols mean the addition of $F(w)$. The marked forms add $1$ to a flag as well.

A query at $x=x(m)$ applies $R_m$. For any other $x$, say that an inner string $v$ *fits* $x$ if $`x=x(vm,\kappa^{*})`$ for some $m$ and some $`\kappa^{*}\ne 0`$, and that it *matches* if moreover the content of $K_v$ has inner part $`\kappa^{*}`$. If some string matches, the simulator takes the least one and applies $`R_{vm}^{\kappa^{*}}`$, which preserves the set of matches. Otherwise it applies $C\mathsf{P}C$ to $O_x$.

*The real world.* Purify $h$ by one register in the state $|Y\rangle$ for each point, and apply $C$ to all of them. They then start in $|\bot\rangle$, and a query at $x$, ordinary or marked, is exactly $`C\mathsf{P}_xC`$. This takes the place of Theorem 4, with no error. A construction query runs the procedure of Section 6.1 on the points $x(m_1)$ and, for $i\ge 2$, $`x(w_{\le i},\hat{u}_{i-1})`$. It makes step 2 once for each input $w^i$, with $z_i$ as the output register, and it has no step 3.

*The intermediate oracle.* A string *lies in* a database $J$ if all the points of its chain, computed with $J$ in place of $h$, are in $`\text{Dom}\,J`$. A string *reaches* a point in $J$ if it has one block or its parent lies in $J$, and its chain ends at that point. Let $L(J)$ hold $0$, the slots of the points in $`\text{Dom}\,J`$, and the inner parts of the values of the inner strings that lie in $J$. It has at most $2|J|+1$ elements. At a point $x$, with $J$ the rest of the database, $\mathsf{H}$ applies $`C_B\mathsf{P}_xC_B`$, where $`B=\{y:\hat{y}\notin L(J)\}`$ if an inner string reaches $x$ in $J$, and $B=Y$ otherwise. By Lemma 10 this is within $3\sqrt{\zeta_t}$ of the real query, on databases of size at most $t$.

Call $J$ *collision-free* if the inner parts of the values of the inner strings that lie in $J$ are nonzero and pairwise distinct. Then no point is reached by two strings, by the three conditions on a chain. As in Section 6.2, $\mathsf{H}$ preserves the span of these databases, and we file each as a tree $E\subseteq\mathcal{W}$ with values $G_w$, and a partial function $O$ on the points that no string reaches. At an internal string $w$, the inner part of $G_w$ is the slot of a child's point, so $\mathsf{H}$ is a plain lookup.

*The isometry.* For an inner $w$, let $`\mathcal{H}_w`$ be the space of $K_w$, with $|0_w\rangle=|\bot\rangle$, $\iota|y\rangle=|y\rangle$ and $U|y\rangle=C|y\rangle$. For an input $w$, which is never internal, let it be the space of $F_w$, with $|0_w\rangle=|Y\rangle$ and $U|y\rangle=|y\rangle$. In both cases add the vector $`|*\rangle_w`$, on which every $R_w^B$ is the identity, and put $`U|\bot\rangle=|*\rangle_w`$ and $U'=UC$. Then $U|Y\rangle=U'|\bot\rangle=|0_w\rangle$, and Definition 16 and Lemmas 17 and 18 hold, with $T_w$ defined for inner $w$ only. Lemma 19 holds for inner $w$, with $Q$ and $Q^K$ the projectors onto the values with inner part $`\kappa^{*}`$, because $\Vert Q|Y\rangle\Vert=\theta$.

*One query.* In Proposition 20, let $\alpha$ range over the inner strings $v$ that fit $x$, and let $`\psi_{\alpha}`$ be the component in which $G_v$ has inner part $`\kappa^{*}`$. A collision-free database has at most one such $v$. Steps 1 and 2, the forward cases of Step 3 and the conclusion then give the same bound. Lemmas 21 and 22 also carry over, and a projection now costs at most $`\sqrt{2/|B|}\le 2\theta`$.

*Summation.* Query $t+1$ contributes at most $`6\sqrt{\zeta_t}+9.14\,\theta\sqrt{t+1}+3\theta`$, and each of the fewer than $s/2$ projections contributes $4\theta$. The total is at most $`(11.8\,s^{3/2}+8.9\sqrt{s}+5s)\,\theta\le 22s^{3/2}\theta`$ for $s\ge 2$, and $`20.7\,\theta`$ for $s=1$. ∎

Corollary 2 and Remark 3 apply to this distance in the same way. The cap on the length can be removed as in Section 5, by keeping the strings of at most $s$ blocks. The simulator runs in the time of that section, given efficient ways to read the slot of a point, to tell inputs from inner strings, and to find $m$ from $x(m)$ or from $v$ and $x(vm,\kappa)$, or see that there is none.

The classical theorem for prefix-free encodings is due to [Coron, Dodis, Malinaud and Puniya](https://doi.org/10.1007/11535218_26). [Zhandry](https://eprint.iacr.org/2018/276) introduced the compressed oracle for its quantum form, and argues through two games (Section 5 and Appendix D). In the *indistinguishability* game the distinguisher queries only the primitive. In the *consistency* game it compares the random oracle with the construction run on the simulator. Later work finds a gap in the analysis of each.

- For consistency, [Alagic, Carolan, Majenz and Tokat](https://eprint.iacr.org/2025/731) (Section 7.6) observe that searching the database can leave states in which a decompressed register is empty. They expect their method to repair this at the price of a looser bound. [Guo and Guo](https://eprint.iacr.org/2026/1347) bound this game at the order above, which matches generic quantum collision search.
- For indistinguishability, Guo and Guo show that adaptive queries move the simulated state onto databases that the analysis excludes, and conclude that a full proof needs further ideas.

Theorem 25 compares the two worlds in one step, and two of its parts bear on these gaps. The empty registers need no bound of their own, because the flags and the vectors $`|*\rangle_w`$ carry them through the isometry. The other part is the map $U$. Zhandry's encoding of the real database files the last pair of a chain under its string, and leaves the inner pairs as they are. Let an attacker compute a chain of two blocks with primitive queries, and then erase the first value by repeating its query. The encoding now holds nearly $|Y\rangle$ in a register where the simulator holds $|\bot\rangle$. Our isometry has $U$ at that string, because it is internal, and $U|Y\rangle=|\bot\rangle$.

## 9. Limits, tests and related work

**What the theorem covers.** Theorem 1 is about the sponge as a mode. Its permutation is uniformly random, so it says nothing about a fixed permutation such as Keccak's. Nor does it apply to a hash that is evaluated inside a proof's circuit, since a hash whose code is used is no longer an oracle.

It concerns one permutation and absorption by XOR, and it covers several rates only at their least capacity (Section 7). Theorem 25 likewise takes the function $h$ to be uniformly random, and says nothing about a compression function that is built from a block cipher, as BLAKE2b's is. So it covers the BLAKE2b chain only with each call taken as a random function.

**Composing with it.** As [Ristenpart, Shacham and Shrimpton](https://eprint.iacr.org/2011/339) show, indifferentiability carries security over in general only for single-stage games. Our simulator keeps a coherent state from the first query to the last, and the attacker may not start with advice that depends on $\pi$. [Carolan, Poremba and Zhandry](https://eprint.iacr.org/2024/1727) show that indifferentiability does not cover such advice in general, and that the single-round sponge with $r\le c$ meets a stronger notion that does.

Notes [000001](../../../000001-threshold-ml-dsa/ideas/methods/quantum.md), [000005](../../../000005-pq-voprf/README.md), [000006](../../../000006-faest/README.md) and [000007](../../../000007-verified-ml-dsa/README.md) model SHAKE as a random oracle with quantum access. For a single-stage game, Remark 3 gives the price of taking Keccak-f as a random permutation instead. ML-DSA uses SHAKE128 and SHAKE256 on one permutation, so Theorem 1 covers it only at SHAKE128's capacity of 256 bits, for all its calls (Section 7). There $\delta(s)$ is about $2^{-28}$ for $s=2^{64}$, above $2^{-5}$ for $s=2^{80}$, and void from $s=2^{83}$, where $s$ also counts the honest parties' hashing.

By Section 5, a reduction that runs the simulator for $q$ queries spends time $\tilde{O}(q^2\ell)$ on it. That is free in a bound that counts only queries, but it enters any composition with a computational assumption. The proof also gives no better bound when the queries are made in a few parallel rounds.

**Tests and Lean.** [Scripts](../../code/quantum-proofs/sponge-quantum-indifferentiability/) recompute the constants, and compute the norms in Lemmas 8, 9, 14, 19 and 22(2) and in Proposition 20 exactly, on permutations of up to 12 points and on sponges and chains with capacities of 2 to 5 bits. In the larger cases, the norm for Proposition 20 is taken only over databases with at most one pair off the tree, which the query touches. Another runs whole distinguishers of cost 2 to 9 in both worlds, and finds final states at distance below $`3\cdot 2^{-c/2}`$. [The Lean development](../../lean/quantum-proofs/sponge-quantum-indifferentiability/) proves Theorem 1 with this simulator and these constants, Corollary 2, Theorem 4, Theorem 25 and the advantage bound of Corollary 23 (`sponge_simulator`, `records`, `chain_simulator`). Its distinguishers start in a pure state on finite registers, and may measure and choose their queries from the outcomes. The sponge of FIPS 202 and the BLAKE2b chain are instances (`fips_instance`, `blake2b_chain`). The Lean proof follows Section 6 with a simpler intermediate oracle than Definition 13, in which a new pair avoids every inner part in the record, and its README lists the differences. Remark 3, the removal of the cap, the running time, Corollary 24 and the cases of several blocks and several rates are argued on paper.

**Other bounds.** Indifferentiability is due to [Maurer, Renner and Holenstein](https://eprint.iacr.org/2003/161). [Carstens, Ebrahimi, Tabia and Unruh](https://eprint.iacr.org/2018/257) give evidence against its quantum form, by a theorem that rests on a conjecture and concerns an advantage of exactly zero. [Bertoni, Daemen, Peeters and Van Assche](https://doi.org/10.1007/978-3-540-78967-3_11) prove the classical theorem, with advantage $`O(q^2\,2^{-c})`$, in "On the Indifferentiability of the Sponge Construction" (Eurocrypt 2008). [Note 000001](../../../000001-threshold-ml-dsa/proofs/sponge.md) proves a classical bound in Lean for five functions of three rates on one permutation, with a sharper term because SHAKE128 absorbs only one block there. [Alagic, Carolan, Majenz and Tokat](https://eprint.iacr.org/2025/731) prove the quantum one, also by an isometry between the two worlds. For $q$ quantum queries of at most $\ell$ blocks, their Theorem 7.22 gives

```math
O\left(\ell^2\,(q^9\,2^{-\min(r,c)})^{1/2}+\ell^3\,(q^5\,2^{-\min(r,c)})^{1/4}\right).
```

At fixed $\ell$, and before constants, this is below $1$ up to $2^{\min(r,c)/9}$ queries. Theorem 1 reaches $2^{c/3}$, and the classical bound $2^{c/2}$. When the cap allows strings of a little over $c$ bits, the last two are about the numbers of hashes that a generic search takes to find two strings with the same inner part, on a quantum and on a classical computer. [Czajkowski et al.](https://eprint.iacr.org/2017/771) (Section 7) describe the quantum search. It matches Theorem 1 only at constant advantage. In the units above, $s\le(2\ell-1)q$, so Theorem 1 gives $`O((\ell q)^{3/2}\,2^{-c/2})`$, while $q$ hashes find such a pair with probability of order $`q^3\,2^{-c}`$. At fixed $\ell$ that is the order of $\delta(s)^2$, and whether the advantage can be bounded at that order is open.

[Czajkowski et al.](https://eprint.iacr.org/2017/771) also prove that the sponge is collapsing when it is built on a random function, or on a random permutation that can be queried only forward. [Czajkowski, Majenz, Schaffner and Zur](https://eprint.iacr.org/2019/428) study the quantum indifferentiability of the sponge on a random function, and derive collapsing from indifferentiability, as Corollary 24 does. With inverse queries allowed, [Carolan and Poremba](https://eprint.iacr.org/2024/414) prove that the single-round sponge is one-way, and [Majenz, Malavolta and Walter](https://eprint.iacr.org/2024/1140) that it is preimage resistant. [Cojocaru et al.](https://eprint.iacr.org/2025/738) treat a constant number of rounds by lifting classical bounds. [Unruh](https://eprint.iacr.org/2023/770) defined a compressed permutation oracle and left its soundness as a conjecture, and Carolan's oracle of Section 2 modifies it to keep records injective. [Carolan](https://eprint.iacr.org/2025/1734) bounds preimage and collision search with the compressed permutation oracle, and both [Kim](https://eprint.iacr.org/2026/2135) and [Carolan and Majenz](https://arxiv.org/abs/2609.28469) sharpen those bounds to give tight query complexities. The latter give explicit constants (their Theorem 5.5), and [the collapsing bound](sponge-collapsing-bound.md#related-work) compares them with ours.
