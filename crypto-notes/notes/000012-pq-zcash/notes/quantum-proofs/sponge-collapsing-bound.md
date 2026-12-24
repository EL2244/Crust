# A collapsing bound for sponges with no square root on the capacity

To extract a witness from a quantum prover, a reduction must read the openings of its hash commitments and then keep running it. Reading is a measurement, and a measurement can disturb the prover. [Unruh](https://eprint.iacr.org/2015/361) found the property that makes it safe. A hash is *collapsing* if an attacker who publishes a digest, and holds a superposition of its preimages, cannot tell whether that superposition has been measured. We call the attacker's advantage the *collapsing gap*.

How large can the gap be for a sponge, the construction behind SHA-3 and SHAKE? We take its permutation to be uniformly random, and let a quantum attacker query it in both directions. Say that the sponge has capacity $c$ and outputs $s$ bits, no more than its rate, and that the attacker makes $t_1$ queries before the measurement and $t_2$ after it. Inputs have bounded length, and each count includes the queries needed to hash the longest one. We prove that the gap is

```math
O\left(\frac{t_1^3+t_2^2}{2^s}+\frac{(t_1+t_2)^3}{2^c}\right).
```

This is no larger in order than the bound on finding a collision. Theorem M gives the constants, and covers many digests at once and parallel queries. Its main bounds are proved in Lean.

Another route to such a bound is [indifferentiability](sponge-quantum-indifferentiability.md), which replaces the sponge by a random function. That route gives the square root of the capacity term. The difference matters because rewinding is slow: the programs that [our reductions for a shielded ledger](quantum-ledger-reductions.md) build can make some $2^{150}$ queries. At $c=512$ and $t_1=t_2=2^{150}$, with the terms in the digest length set to zero, the bound is $2^{-22}$ through indifferentiability and $2^{-57}$ here. The digest must be long too. With those terms, our bound is below $2^{-56}$ for $s=512$ and vacuous for $s\le 450$. For $s=256$ it is vacuous once $t_1$ passes $2^{85.2}$. [Chapter 12](../../12-quantum-proofs.md) has the background on these reductions.

The appendix uses the same tools on another question: how pseudorandom is a sponge that takes a key as a prefix, when there are many keys?

## The idea

A superposition of preimages is easy to get: hash a superposition of many inputs, and measure the digest. Look at just two of its branches, $|m\rangle+|m'\rangle$. Measuring the input has the same effect as flipping the sign of $|m'\rangle$ with probability one half. To notice a sign, the attacker must make the two branches interfere, and they can interfere only if nothing else in the world remembers which is which.

But the permutation remembers. In [Zhandry's](https://eprint.iacr.org/2018/276) *compressed oracle*, a random function is simulated by a superposition of short lists of the input–output pairs that the attacker has learned. [Carolan](https://eprint.iacr.org/2025/1734) and [Kim](https://eprint.iacr.org/2026/2135) have made this work for permutations. We call such a list a *record*. Unless the attacker has run into a collision, the record holds exactly one chain of pairs that ends in the digest, and that chain spells out the input. So the state is really

```math
|m\rangle\,|\text{chain of }m\rangle+|m'\rangle\,|\text{chain of }m'\rangle.
```

In effect, the oracle has measured the input already.

To bring the branches together, the attacker has to change which chains end in the digest. A query can complete such a chain or erase one, but only with a small amplitude. And one such move is not enough. Either one branch must both lose its own chain and gain the other's, or each branch must move once. So the gap is a product of two small amplitudes. An argument that bounds the distance between two states sees only one of them, and that is where a square root comes from.

## 1. The theorem

**The sponge.** Let $\pi$ be a uniform permutation of the $n=2^b$ strings of $b$ bits. The *inner part* $\mathrm{in}(v)$ of a string is a fixed set of $c$ of its bits, and the rest is the *outer part*. An injective padding turns each input into between 1 and $\ell$ blocks $m_i$, which are zero on the inner bits. From a fixed start $v_0$, the sponge computes

```math
x_i=v_{i-1}\oplus m_i,\qquad v_i=\pi(x_i).
```

The digest is $\mathrm{cut}(v_i)$ for the last $i$, where the truncation $\mathrm{cut}$ keeps any $s$ fixed bits. A random string has a given digest with probability $p=2^{-s}$, and a given inner part with probability $p_c=2^{-c}$.

**The attacker.** It starts in a state that is independent of $\pi$. A query adds $\pi(x)$ or $\pi^{-1}(x)$ to a register. The direction, the address $x$ and a control bit may all be in superposition. A query in place, $|x\rangle\mapsto|\pi^{\pm 1}(x)\rangle$, can be made from two of these.

**The collapsing game.** We use [Unruh's game with $k$ sessions](https://eprint.iacr.org/2016/508) (Definition 8), which for $k=1$ is [the original game](https://eprint.iacr.org/2015/361) (Definition 22).

1. Stage 1 of the attacker outputs $k$ classical digests, and $k$ registers that hold preimages of them with certainty.
2. Either all $k$ registers are measured, or none is.
3. Stage 2 continues from there and outputs a bit.

The *gap* is the change that measuring makes to the probability of output 1, averaged over $\pi$. The bounds also hold, with the same counts, if the digests are still classical, the registers may hold any inputs of the allowed lengths, and the challenger first tests the registers against the digests, with output 0 when the test fails: the proof hashes the inputs anyway, and keeps the outcome of the test in one more bit.

**Counting queries.** The proof hashes the attacker's inputs itself, so the counts leave room for that. A collision finder makes $t-2\ell$ queries. In the collapsing game the stages make $t_1-k\ell$ and $t_2-k\ell$ queries, and $t=t_1+t_2$. Throughout, $t\le n/2^{12}$ and

```math
\nu=7(t+1)^{1.5}\,2^{-b/2}.
```

This term is the price of keeping a record of a permutation.

**Theorem M (collisions and collapsing).** Let

```math
a^2=1.34(t+1)^3(p+p_c),\qquad u=1.74\sum_{j=t_1+1}^{t+1}\sqrt{kp+jp_c},
```

and let $a_1$ be $a$ with $t_1$ in place of $t$.

(a) A finder outputs a collision with probability at most $(a+\nu)^2$.

(b) The absolute value of the gap is at most

```math
a_1^2+6a_1u+3u^2+7\nu.
```

It is also at most

```math
2Y+16.1(t+2)^3p_c+7\nu,
```

where $Y$ is the value of $a_1^2+6a_1u+3u^2$ at $p_c=0$, and $`Y\le(2.7(t_1+1)^3+37k(t_2+1)^2)\,p`$.

(c) If $\ell=1$ and $c\ge s$, then (a) and (b) hold with 0 in place of $p_c$.

Here $a_1$ and $u$ are the small amplitudes of the idea: $a_1$ for a collision in stage 1, and $u$ for a change of chains in stage 2. They appear only in products of two.

The one square root that is left sits in $\nu$, and it is on the whole width $b$. If $\min(s,c)\le b/2$, as it is whenever the digest comes from the outer part, then $7\nu\le 49(t+1)^{1.5}(p+p_c)$, which the other terms absorb up to a constant. At Keccak's width, $b=1600$, we have $`7\nu<2^{-539}`$ even for $t=2^{170}$.

### Parallel attackers

An attacker with many machines makes its queries in *layers*, each a batch of simultaneous queries. Let the layers have widths $w_i\le w$ that are fixed in advance, and let them include the queries that the proof adds. What counts is then $\sigma=\sum_i\sqrt{w_i}$, or the same sums $\sigma_1$ and $\sigma_2$ over each stage. For $t$ queries in $d$ layers, $\sigma^2\le td$. So the $t^3$ in the collision bound becomes about $t^2d$, at the price of a factor $\ell$ on the capacity term.

**Theorem M (continued).** Put $\tau=t+w$ and $\varrho=kp+tp_c$.

(d) Let the queries come in layers as above. If $w^2t(p+p_c)\le 2^{-16}$, then (a) holds with

```math
a=\sigma\sqrt{\tau}\left(2.47\sqrt{p+p_c}+3.52\sqrt{\ell p_c}\right).
```

If that condition holds at $t_1$, and $w^2\varrho\le 2^{-16}$, then the first bound of (b) holds with $a_1$ given by the same formula at $\sigma_1$ and $t_1$, and

```math
u=(\sigma_2+w)\left(3.1\sqrt{kp}+2.53\sqrt{(k+2)\ell\tau p_c}\right).
```

For $\ell=1$ we may take $a=2.47\sigma\sqrt{tp+p_c}$ and $u=3.1(\sigma_2+w)\sqrt{k(p+p_c)}$.

A layer wider than $w$ is split into pieces of width $w$. After the split, $t'$ queries in $d$ layers still have $\sigma^2\le t'd$, provided that $w\ge 4t'/d$, and $\sigma\le t'/\sqrt{w}+d\sqrt{w}/4$ for any $w$.

The form $t^2d$ has a limited range when the layers are few, since at $w=4t/d$ the first condition of (d) reads $t^3(p+p_c)\le 2^{-20}d^2$. Take $s=256$ and negligible capacity terms. If $d\le 2^{41}$, the condition fails before $a$ reaches 1. At $d=2^{20}$ it holds up to $t=2^{92}$, while the form $t^2d$ would keep $a$ below 1 up to $2^{116.7}$. With the largest $w$ that the condition allows, $a$ reaches 1 near $t=2^{106.7}$.

### Which hashes this covers

The cap $\ell$ applies to every input that the registers or the finder may hold, including those that the attacker chooses. Within that cap the model is flexible.

- Domain-separation tags are part of the padding. Uses of the hash that share $v_0$, $c$ and one injective map to blocks are a single function.
- Every other use of $\pi$ is made of queries, and counts in $t$. That includes other truncations, other rates, long outputs and constants derived from $\pi$.
- A longer digest that contains the $s$ bits obeys the same bounds, since its preimages are also preimages of the shorter one.

The theorem does not cover several start values, several truncations in one game, sponges that absorb by overwriting, tree modes, or attackers with advice about $\pi$.

## 2. Keeping a record of a permutation

Put $\pi$ in a register of its own, in the uniform superposition over all permutations. The attacker cannot tell this from a random $\pi$, and the whole run becomes one pure state. We want to describe that state by short lists.

A *record* $D$ is a set of pairs $xy$, each standing for $\pi(x)=y$. Thinking of a permutation matrix, we call $x$ the pair's *row* and $y$ its *column*, and a record uses no row or column twice. Records form an orthonormal basis of one space, and permutations of another. The map $V$ sends $|D\rangle$ to the normalized uniform superposition of all $\pi\supseteq D$. We write $C+xy$ for the record $C$ with one more pair, and $`[\,\cdot\,]`$ for the projector onto the basis states that satisfy a predicate.

The difficulty is that many superpositions of records describe the same state. Every permutation sends $x$ somewhere, so "nothing is known" and "$`\pi(x)`$ is some $y$, uniformly" are the same thing:

```math
V|\emptyset\rangle=\frac{1}{\sqrt{n}}\sum_y V|xy\rangle.
```

This holds for every row, and likewise for every column. We choose the description from which all such sums have been removed. A vector $\psi$ on records of size $j$ is *harmonic* if

```math
\sum_y\psi(C+xy)=0\qquad\text{and}\qquad\sum_x\psi(C+xy)=0
```

for every record $C$ of size $j-1$, and for every row $x$ or column $y$ that $C$ leaves free. A sum of harmonic vectors of different sizes, up to $t$, is also called harmonic.

The first lemma says that this is a good choice. Harmonic vectors describe every state that short records describe, and $V$ almost preserves their length. Put $\varepsilon=t/(n-2t)$.

**Lemma 1 (harmonic vectors).** Let $\psi$ be harmonic of size $`j<n/2`$. If $`|D|<j`$, then $V\psi$ is orthogonal to $V|D\rangle$. If $|D|=j$, then $\langle VD|V\psi\rangle=(G\psi)(D)$, where the operator $G$ preserves the set of rows that a record uses and $1\preceq G\preceq 1+j/(n-2j)$. So every harmonic $\psi$ of sizes up to $t$ has

```math
\lVert\psi\rVert^2\le\lVert V\psi\rVert^2\le(1+\varepsilon)\lVert\psi\rVert^2.
```

Moreover, every $V|D\rangle$ with $|D|\le j$ equals $V\psi$ for a harmonic $\psi$ of size at most $j$.

*Proof.* The inner product $\langle VD|VD'\rangle$ is zero unless some permutation contains both records. In that case $D'=C+E$, where $C\subseteq D$ and $E$ avoids the rows and columns of $D$, and the inner product depends only on the sizes. So we fix $C$, put $i=|E|=j-|C|$, and evaluate the sum of $\psi(C+E)$ over such $E$.

Order the pairs of $E$ and fix their rows. Let $\Sigma_e$ be the sum of $\psi(C+E)$ over the choices of columns in which the first $e$ are columns of $D-C$ and the others avoid $D$. In $`\Sigma_e+\Sigma_{e+1}`$, column number $e+1$ runs over everything that is free, so this sum is zero. Hence $\Sigma_0=(-1)^i\Sigma_i$. The same step for rows gives the same sign, and the two signs cancel. So we may let $E$ run *inside* the rows and columns of $D-C$.

If $`|D|<j`$, then $D-C$ has too few rows to hold $E$, and the sum is empty. If $|D|=j$, then $E$ matches the rows and columns of $D-C$ with each other afresh. Therefore

```math
G=\sum_{A}\frac{(n-j-|A|)!}{(n-j)!}\sum_{\kappa}\,(D\mapsto D\circ\kappa),
```

where $A$ runs over the sets of rows of $D$, and $\kappa$ over the permutations of $A$. Each inner sum is $|A|!$ times a projector. The empty set contributes 1, and the sets of size $i$ together contribute between 0 and $(j/(n-j))^i$. This geometric series sums to at most $1+j/(n-2j)$.

For the last claim, the orthogonal complement of the harmonic vectors is spanned by the row sums $\sum_y|C+xy\rangle$ and the column sums $\sum_x|C+xy\rangle$. The map $V$ sends each of them to a multiple of $V|C\rangle$, so induction on the size applies. ∎

Once we know that $\pi(x)=y$, the rest of $\pi$ is a permutation on $n-1$ points. We will need that a harmonic vector stays nearly harmonic when a row and a column are deleted. The next lemma does this for rows alone, or for columns alone. Call a function on tuples of distinct letters *null* if it sums to zero over each position, with the other positions fixed.

**Lemma 2 (deleting a letter).** Let $\varphi$ be a null function on tuples of $j\le n/2$ distinct letters out of $n$, and let $\varphi'$ be its restriction to the tuples without the letter $z$. Then $\varphi'$ is within distance

```math
\sqrt{\frac{\lVert\varphi\rVert^2-\lVert\varphi'\rVert^2}{n-2j+1}}
```

of a null function on the other $n-1$ letters.

*Proof.* Let $\alpha_i$ be $\varphi$ with $z$ fixed in position $i$. It is a null function of the other positions, and the sum of $\varphi'$ over position $i$ is $-\alpha_i$. The list $\alpha=(\alpha_1,\ldots,\alpha_j)$ has $\lVert\alpha\rVert^2=\lVert\varphi\rVert^2-\lVert\varphi'\rVert^2$.

We repair $\varphi'$ by adding $L\beta=\sum_i\beta_i$, where each $\beta_i$ is a null function of all the positions but $i$. The sum of $L\beta$ over position $i$ is

```math
(L^{\ast}L\beta)_i=(n-j)\beta_i-\sum_{i'\ne i}\kappa_{ii'}\beta_{i'},
```

where $`\kappa_{ii'}`$ renames a position. So $L^{\ast}L$ maps lists of null functions to such lists, and on them $L^{\ast}L\succeq n-2j+1$. Solve $L^{\ast}L\beta=\alpha$. Then $\varphi'+L\beta$ is null, and $\lVert L\beta\rVert^2=\langle\beta|\alpha\rangle\le\lVert\alpha\rVert^2/(n-2j+1)$. ∎

### What a query does to a record

Write the answer register in the Fourier basis, with value $\eta$. A forward query at $x$ is then the sign $O=(-1)^{\eta\cdot\pi(x)}$. An inverse query is the same with rows and columns exchanged.

On records, fix $x$ and $\eta$, and fix the *rest* $C$, which is the part of the record outside row $x$. The records with this rest span a *cell*. The cell is either empty, written $\bot$, or holds a *value* $y$, which is any column that $C$ leaves free. Let $|{+}\rangle$ be the uniform superposition of the values. Let $\mathsf{K}$ swap $|\bot\rangle$ with $|{+}\rangle$, and fix everything orthogonal to both. Let $O$ multiply the value $y$ by $(-1)^{\eta\cdot y}$, and send $|\bot\rangle$ to 0. The *recorded query* is

```math
O'=\mathsf{K}O\mathsf{K}.
```

It fills an empty cell with a uniform value, applies the sign, and empties the cell again as far as it is still uniform. To keep records short, we put $O'=0$ on the cells with $|C|\ge t$, or with $|C|\ge t_1$ during stage 1. If $\eta=0$ or the control bit is 0, the query is idle and $O'=1$. In every case $O'$ is a Hermitian contraction.

The next lemma says that $O'$ tracks the true query closely, and that a pair which the attacker knows is almost surely in the record.

**Lemma 3 (the record is accurate).** Let $\delta=2\sqrt{(t+1)/(n-2t)}$, and let $\psi$ and $\psi'$ be harmonic, of sizes up to $t$.

(a) If $\psi$ has size below $t$ (below $t_1$ in stage 1) and $V\psi'=OV\psi$, then $\lVert\psi'-O'\psi\rVert\le 2\delta\lVert V\psi\rVert$.

(b) If $V\psi$ is supported on permutations with $\pi(x)=y$, then $\lVert[xy\notin D]\psi\rVert\le\left(\delta+\sqrt{2/(n-t)}\right)\lVert\psi\rVert$.

*Proof.* We show that once $\mathsf{K}$ has filled row $x$, what remains of the record is nearly harmonic on $n-1$ points. Lemma 1 then turns equations between states into estimates on records.

Write $\psi=\psi^0+\psi^1$, where row $x$ is empty in $\psi^0$ and filled in $\psi^1$. Row sums vanish, so $\mathsf{K}\psi=\mathsf{K}\psi^0+\psi^1$, in which row $x$ is always filled. Also $V\mathsf{K}\psi=V\psi$.

Records that contain $xy$ are records on $n-1$ points, with the same map $V$. Let $\Pi$ project, for each $y$, onto the vectors that are harmonic there. It fixes $\psi^1$, and commutes with $O$ and with $[xy\in D]$. By Lemma 1, $\lVert V\theta\rVert\ge\lVert\theta\rVert$ for $\theta$ in its image. The part of $\mathsf{K}\psi$ that it removes is $\gamma=(1-\Pi)\mathsf{K}\psi^0$, and we claim that

```math
\lVert\gamma\rVert+\lVert V\gamma\rVert\le\delta\lVert\psi\rVert.
```

First let $\psi$ have a single size $j$. At the value $y$, the vector $\mathsf{K}\psi^0$ is $\psi/\sqrt{n-j}$, restricted to the records that avoid row $x$ and column $y$. On ordered records $\Pi=\Pi_r\otimes\Pi_c$, where the factors project onto the functions that are null in the rows and null in the columns. So $1-\Pi\preceq(1-\Pi_r)+(1-\Pi_c)$. Apply Lemma 2 to both terms and sum over $y$. A record misses $n-j$ columns and holds $j$, which gives

```math
(n-2j+1)\lVert\gamma\rVert^2\le\lVert\psi^1\rVert^2+\frac{j}{n-j}\lVert\psi^0\rVert^2.
```

Next, Lemma 1 on $n$ points and on $n-1$ points gives

```math
\lVert V\psi^0\rVert^2=\lVert V\psi-V\psi^1\rVert^2=\langle\psi^0|G\psi^0\rangle-\langle\psi^1|G\psi^1\rangle+\lVert V\psi^1\rVert^2\le\lVert\psi^0\rVert^2+\varepsilon\lVert\psi\rVert^2.
```

The vector $V\psi^0$ is the orthogonal sum of $V\gamma$ and $V\Pi\mathsf{K}\psi^0$, and the latter has squared norm at least $\lVert\psi^0\rVert^2-\lVert\gamma\rVert^2$. So $\lVert V\gamma\rVert^2\le\varepsilon\lVert\psi\rVert^2+\lVert\gamma\rVert^2$.

Finally, $V\gamma=V\psi-V\psi^1-V\Pi\mathsf{K}\psi^0$ lies in the span of the $V|D\rangle$ for which $D$ has size $j$ and uses row $x$, and it is orthogonal to those for smaller such $D$. So different sizes add in squares, and the claim follows.

Now put $\theta=\Pi\mathsf{K}\psi=\mathsf{K}\psi-\gamma$, and define $\theta'$ and $\gamma'$ from $\psi'$ in the same way.

For (a), $V(\theta'-O\theta)=OV\gamma-V\gamma'$, so $\lVert\theta'-O\theta\rVert\le\lVert V\gamma\rVert+\lVert V\gamma'\rVert$. By the claim, $\lVert\mathsf{K}\psi'-O\mathsf{K}\psi\rVert\le\delta(\lVert\psi\rVert+\lVert\psi'\rVert)\le 2\delta\lVert V\psi\rVert$.

For (b), $\lVert[xy\notin D]\theta\rVert\le\lVert V\gamma\rVert$, so $\lVert[xy\notin D]\mathsf{K}\psi\rVert\le\delta\lVert\psi\rVert$. Undoing $\mathsf{K}$ moves the value $y$ by at most $\sqrt{2/(n-t)}$. ∎

We can now describe a whole run. The vector $OV|D\rangle$ is either $\pm V|D\rangle$ or a signed sum of the $V|D+xy\rangle$, so a query adds at most one pair. By Lemma 1, the state of the run is therefore $V\psi$ with $\lVert\psi\rVert\le 1$. On each basis state of the attacker's registers, $\psi$ is harmonic, has size at most the number of queries made, and is zero if the state of the run is zero there.

Lemma 3 allows two approximations. Part (a) lets us run $O'$ in place of $O$, at a cost of $2\delta$ per query. Part (b) lets us assume that the record contains a list $\Lambda$ of up to $t$ true pairs, if the registers hold that list. We call the two costs the *recording errors*. Together they are at most

```math
2\delta t+\sqrt{t}\left(\delta+\sqrt{2/(n-t)}\right)\le 0.8\nu.
```

These errors grow as $t^{1.5}$. [Kim](https://eprint.iacr.org/2026/2135) (Theorem 1) compares the final states of a whole run at a distance that is only linear in $t$. [Carolan and Majenz](https://arxiv.org/abs/2609.28469) bound the error of each query by $O(2^{-b/2})$ (Theorem 4.2), and their bound on collisions has a term linear in $t$ (Theorem 5.5). This suggests that the exponent 1.5 can be avoided throughout.

**Conjecture.** Theorem M holds with a term of order $`t\,2^{-b/2}`$ in place of $\nu$.

## 3. What one query can change

A query touches one cell. If only a few of the cell's values would have some effect, then the query has that effect only with a small amplitude. Say that a set $S$ of values has *density* $\varrho'$ if it has at most $\varrho'n$ members, and write $S$ also for its projector.

**Lemma 4 (one cell).** Let $S$ be a set of values, of density $\varrho'$, in a cell whose rest is small enough that $O'=\mathsf{K}O\mathsf{K}$.

(i) $\lVert S(O'-O)\rVert^2\le 3.003\varrho'$. Since $O$ is diagonal, this bounds $\lVert SO'(1-S)\rVert^2$, and more generally the part of $O'$ between any set of values in $S$ and the rest of the cell.

(ii) The operator $SO'S$, with its diagonal removed, has norm at most $2.001\varrho'$.

So entering or leaving $S$ has an amplitude of order $\sqrt{\varrho'}$. Moving from one value of $S$ to another has an amplitude of order $\varrho'$, as though it took two moves.

*Proof.* Let $\zeta=|\bot\rangle-|{+}\rangle$, so that $\mathsf{K}=1-\zeta\zeta^{\ast}$. Let $\vartheta=\langle{+}|O|{+}\rangle$ be the mean sign of the values. The signs sum to zero over all $n$ strings, so $|\vartheta|\le t/(n-t)$. Put $o=\mathsf{K}O|{+}\rangle=O|{+}\rangle+\vartheta\zeta$, so that $\lVert\zeta\pm o\rVert^2=3\pm 2\vartheta$.

Let $\mu=S|{+}\rangle$, which has $\lVert\mu\rVert^2\le\varrho'n/(n-t)$, and split it as $`\mu_{+}+\mu_{-}`$ by the sign of $O$. Multiplying out,

```math
S(O'-O)=\mu_{+}(\zeta-o)^{\ast}-\mu_{-}(\zeta+o)^{\ast}.
```

The vectors $`\mu_{+}`$ and $`\mu_{-}`$ are orthogonal, and $\langle\zeta-o|\zeta+o\rangle=1$. So the squared norm is at most $(3+2|\vartheta|)\lVert\mu\rVert^2$, which gives (i). Restricted to $S$, the same operator is

```math
\vartheta\mu\mu^{\ast}-2\mu_{+}\mu_{+}^{\ast}+2\mu_{-}\mu_{-}^{\ast}.
```

An operator $\mu\mu^{\ast}$ with its diagonal removed has norm at most $\lVert\mu\rVert^2$, which gives (ii). ∎

Next we count the values that matter to a sponge. Think of each pair $xy$ of a record as an *edge* from $\mathrm{in}(x)$ to $\mathrm{in}(y)$. A *path* is a list of between 1 and $\ell$ edges $x_iy_i$ of the record with $`\mathrm{in}(x_i)=\mathrm{in}(y_{i-1})`$, where $y_0=v_0$. It is a computation of the sponge that the record contains in full. It *spells* the blocks $`x_i\oplus y_{i-1}`$, and *ends* in its last $y_i$. The empty path ends in $v_0$.

A record is *Bad* if it holds a collision of either of two kinds:

- two paths whose ends have the same truncation; or
- two paths of fewer than $\ell$ edges, one of them perhaps empty, whose ends have the same inner part.

In the collapsing game we keep an untouched copy of the $k$ digests, and three more definitions refer to it. The *type* of a record is the set of its paths that end in one of the digests, after truncation. A record is in $I$ if it has exactly one such path for each distinct digest. It is in *Two* if some digest has two or more. These names also stand for the projectors.

**Lemma 5 (few values matter).** Take a cell whose rest has size $`|C|<j`$.

(a) If $C$ is Bad, so is every record of the cell. Otherwise the set $S$ of values that make the record Bad has density $(j-1)p+jp_c$.

(b) Outside a set $S$ of values, of density $kp+jp_c$, the record has the type of $C$. The values in $S$ give strictly larger types, all different from each other.

For an inverse query, neither density has a term in $p$. For $\ell=1$, the term $jp_c$ becomes 0 for a forward query and $p_c$ for an inverse one.

*Proof.* Adding an edge $xy$ keeps every path of $C$. A new path, before its first use of the new edge, is a path of $C$ whose end has the inner part $\mathrm{in}(x)$. There are at most $j$ such inner parts, counting that of the empty path. An inverse query chooses $x$, so this settles its densities. For a forward query, which chooses $y$, we take the two parts in turn.

(a) Let $\mathcal{A}$ hold the inner parts at which paths of $C$ with fewer than $\ell$ edges end, and those at which edges of $C$ start. It begins with $\mathrm{in}(v_0)$. An edge that ends a path adds only its end, since its start is counted already, and any other edge adds only its start. So $|\mathcal{A}|\le j$.

Suppose that $\mathrm{in}(y)\notin\mathcal{A}$, and that no edge of $C$ ends with the truncation $\mathrm{cut}(y)$. As $C$ is not Bad, at most one path leads to the new edge, and no edge follows it. So at most one path is new, and its end collides with no other.

(b) After its last use of the new edge, a new path to a digest either stops or goes on in $C$. If it stops, $\mathrm{cut}(y)$ is one of the $k$ digests. If it goes on, $\mathrm{in}(y)$ starts an edge of $C$. Every new path contains the edge $xy$, so different values give different types.

For $\ell=1$, nothing precedes the new edge on a path, and nothing follows it. ∎

Query number $j$ meets only rests with $`|C|<j`$. By Lemmas 4 and 5(a), it moves an amplitude of at most $\sqrt{3.003j(p+p_c)}$ into Bad.

For types there are two kinds of cell. If the rest is already in $I$, then the records of the cell that are in $I$ are exactly those outside $S$, and they all have one type. If the rest is not in $I$, then the records in $I$ lie inside $S$, and their types all differ. Let $O_0$ be the part of $IO'I$ that keeps the type unchanged, and put

```math
r_j^2=3.003(kp+jp_c).
```

In both kinds of cell, Lemma 4 gives for query $j$

```math
\lVert(1-I)O'I\rVert\le r_j,\qquad\lVert IO'I-O_0\rVert\le\tfrac{2}{3}r_j^2.\qquad(1)
```

Leaving $I$ costs one small factor. Changing type while staying in $I$ costs two.

## 4. Proof of Theorem M

### Collisions

*Proof of (a).* Let the run end by hashing both of the finder's inputs, and writing the two chains of pairs into a list $\Lambda$. Under $O'$, the amplitude on Bad records is then at most

```math
\sum_{j\le t}\sqrt{3.003j(p+p_c)}<a/1.0002.
```

Consider the part of $\psi$ on which the registers show a collision. Distinct inputs are spelled by distinct paths, so on this part every record that contains $\Lambda$ is Bad. With the recording errors, its norm is at most $a/1.0002+0.8\nu$. It is harmonic, so by Lemma 1 its probability is at most $1+\varepsilon$ times its squared norm. ∎

### The gap

*Proof of (b).* Let stage 1 end by computing the chains of all $k$ inputs into $\Lambda$, and let stage 2 begin by erasing them. Both steps commute with measuring the inputs, so the gap is unchanged. We may assume that the bound to be proved is less than 1.

*After stage 1.* Split the part of $\psi$ whose records contain $\Lambda$ as

```math
[D\supseteq\Lambda]\psi=g+\chi,
```

with $g$ in $I$ and $\chi$ outside it. Every digest has a path in $\Lambda$, so on $\chi$ some digest has two, and the record is Bad. Hence $\lVert\chi\rVert\le a_1$, up to the recording errors. On $g$, the type spells the inputs.

*Measuring as a random sign.* To measure the inputs is to apply an operator $Z$ that gives each tuple of inputs a random sign, and to average over $Z$. Not to measure is to take $Z=1$. So it is enough to show that the probability of output 1 hardly depends on $Z$.

*Stage 2.* Let $W$ be stage 2 run with $O'$, let $W_0$ be the same with $O_0$, and let $Q$ project onto output 1. The final harmonic vector is $\psi_Z=W_0Zg+e_Z$, where, up to the recording errors,

```math
e_Z=(W-W_0)Zg+WZ\chi.
```

The operator $W_0$ keeps types, and $Q$ does not touch the record. So the parts of $g$ for different inputs stay orthogonal to the end, and $\lVert QW_0Zg\rVert^2$ does not depend on $Z$ at all. Since $W_0Zg$ lies in $I$,

```math
\lVert Q\psi_Z\rVert^2=\lVert QW_0Zg\rVert^2+2\,\mathrm{Re}\langle W_0Zg|QIe_Z\rangle+\lVert Qe_Z\rVert^2.
```

By Lemma 1, this is within $\varepsilon$ below the true probability. The gap is therefore at most

```math
4\max_Z\lVert Ie_Z\rVert+\max_Z\lVert e_Z\rVert^2+\varepsilon.
```

This is the step that avoids the square root. The whole error $e_Z$ enters only squared. What enters linearly is its part in $I$, and getting there takes two moves.

*Adding up the moves.* Let $R=\sum_j r_j$ over the queries of stage 2, so that $u\ge R+\max_j r_j$. Replace $O'$ by $O_0$ one query at a time, and use (1):

```math
\lVert IW(1-I)\rVert\le R,\qquad\lVert(W-W_0)I\rVert\le R+\tfrac{2}{3}\sum_j r_j^2\le u,
```

```math
\lVert I(W-W_0)I\rVert\le\sum_{i>j}r_ir_j+\tfrac{2}{3}\sum_j r_j^2\le u^2/2.
```

In the last line, the first sum is for leaving $I$ at query $j$ and returning at query $i$. Thus $\lVert Ie_Z\rVert\le u^2/2+ua_1$ and $\lVert e_Z\rVert\le u+a_1$, which give $a_1^2+6a_1u+3u^2$. The recording errors and $\varepsilon$ add at most $6\nu+\nu^2+\varepsilon\le 7\nu$.

*The second bound.* Both $a_1$ and $u$ were used as bounds on sums of terms $\sqrt{3.003(\cdots)}$, with $j\le t+1$ over the two stages. Split each square root into one for $p$ and one for $p_c$. Those for $p_c$ sum to a number $c_0$ with $c_0^2\le 1.34(t+2)^3p_c$. So the quadratic form is at most $Y+6\sqrt{Y}c_0+3c_0^2\le 2Y+12c_0^2$. ∎

*Proof of (c).* By the last clause of Lemma 5, a forward query has no term in $p_c$ when $\ell=1$. An inverse query has only the term $p_c$, which is at most $p$. ∎

### Parallel queries

Adding up amplitudes query by query would charge a layer of width $w$ a factor $w$, and we want $\sqrt{w}$. The saving is possible because a collision is made of two paths. However wide the layer, only a few of its queries can lie on them, so the contributions of different queries are nearly orthogonal.

*Proof of (d).* Queries at the same address merge into one, by adding their $\eta$. So a layer acts as a product $`O'=O'_w\cdots O'_1`$ of queries at fixed, distinct *lines*, where a line is a row or a column. Each edge lies on two lines. While we treat layer $i$, we write $w$ for its width $w_i$, and $`O'_{>j}`$ for the queries after the $j$-th.

*Entering Bad or Two.* Let $B$ be either of these. One query moves an amplitude of at most $r$ into $B$, where $r^2=3.003t(p+p_c)$ for Bad and $r^2=3.003\varrho$ for Two. The conditions on $w$ give $`wr<0.007`$.

For a set $A$ of lines, let $B_A$ say that $B$ holds after the edges on those lines are deleted. It too obeys Lemma 5. Let $f$ be the largest value of $\lVert B_AO'(1-B_A)\rVert$, over all $A$ and all layers of at most $w$ lines. We bound $f$ in terms of itself.

Start from a unit vector outside $B_A$. The part that ends in $B_A$ is $`\sum_jB_AO'_{>j}\xi_j`$, where $\xi_j$ is the part that first enters $B_A$ at query $j$. Line $j$ is then essential: $\xi_j$ lies in $`P_j=B_A-B_{A+j}`$, where $A+j$ is $A$ with line $j$ added. The parts that later queries move on into $`B_{A+j}`$ have norms that sum to at most $wrf$. It remains to bound $`\sum_jP_jO'_{>j}\xi_j`$.

Let $N_j$ say that line $j$ is a column, or that it is a row whose value has an inner part at which an edge, or a row of the layer, starts. When $N_j$ fails, no edge can follow that of line $j$. By Lemmas 4 and 5,

```math
\lVert N_j\xi_j\rVert^2\le 3.003\tau p_c,\qquad\lVert(1-N_j)\xi_j\rVert^2\le 3.003\varrho',
```

where $\varrho'=t(p+p_c)$ for Bad. For Two we have $\varrho'=kp$, because no edge follows. Another query of the layer changes $N_j$ only on a set of density $p_c$, or on a single value if it fills, moves or empties row $j$. These changes contribute at most $wr\cdot w\sqrt{3.003p_c}$ in all.

Now take a record in $B_A$, and fix two paths that put it there. Every essential line lies on them, and it holds the last edge of one of them unless $N_j$ holds. So

```math
\sum_jP_j\preceq 4\ell,\qquad\sum_jP_j(1-N_j)\preceq 2.
```

The Cauchy–Schwarz inequality on each record then gives

```math
\Big\lVert\sum_jP_jO'_{>j}\xi_j\Big\rVert\le F_{+}=\sqrt{3.003w}\left(\sqrt{2\varrho'}+2.007\sqrt{\ell\tau p_c}\right).
```

Thus $`(1-wr)f\le F_{+}`$. Summing over the layers, with $B$ equal to Bad, gives $a$.

*Leaving a type.* Let $O_0$ now be the product of the type-keeping parts of the layer's queries, and take $r$, $f$ and $`F_{+}`$ as for Two. On a unit vector in $I$, the difference $O'-O_0$ gives

```math
\sum_jO'_{>j}(\xi_j+\xi'_j+\omega_j),
```

where the three vectors are the ways in which query $j$ can be the first to change the type. With $S$ as in Lemma 5(b), the vector $\xi_j$ moves into $S$, in a cell whose rest is in $I$. In the other cells, $`\xi'_j`$ moves out of $S$, and $\omega_j$ moves within it. The first two land outside $I$, with $`\lVert\xi_j+\xi'_j\rVert\le r`$, and the third has $\lVert\omega_j\rVert\le\frac{2}{3}r^2$.

The vector $\xi_j$ has gained a path, and lies in the $P_j$ of Two. So the terms $\xi_j$ contribute at most $`F_{+}`$ inside Two, and at most $\sqrt{2}wrf$ by leaving $P_j$. Here we use that the adjoint of a layer is the same layer in reverse order.

The vector $`\xi'_j`$ has lost a path. So it starts with line $j$ on a path of the type, which $O_0$ has kept. At most $k$ such lines are rows that occur only as last edges, and their values have density $p$, because one digest is missing from the rest. At most $2k\ell$ other lines lie on the paths, and their values have density $tp_c$. Hence

```math
\sum_j\lVert\xi'_j\rVert\le F_{-}=\sqrt{3.003wk}\left(\sqrt{p}+\sqrt{2\ell tp_c}\right).
```

These terms stay outside Two, up to $`wrF_{-}`$, so they are nearly orthogonal to the gains.

In all, $`1.02\sqrt{F_{+}^2+F_{-}^2}`$ bounds both $\lVert(O'-O_0)I\rVert$ and $`\lVert IO'_{>j}(1-I)\rVert`$. By Minkowski's inequality, for layer $i$ it is less than $f_i=u\sqrt{w_i}/(\sigma_2+w)$. It follows that

```math
\lVert I(O'-O_0)I\rVert\le\tfrac{2}{3}w_ir^2+w_irf_i.
```

These bounds take the place of (1) in the proof of (b), and the sums over the layers are again at most $u$ and $u^2/2$.

*One block.* For $\ell=1$, Lemma 5 gives a row the density $tp$ for Bad and $kp$ for Two, and a column the density $p_c$. So we may take $r^2=3.003(tp+p_c)$ for Bad and $r^2=3.003(kp+p_c)$ for Two. Let the layer have $w_r$ rows and $w_c$ columns. At most two rows and two columns are essential, so we apply the Cauchy–Schwarz inequality to each kind apart. For Bad this gives $`F_{+}=\sqrt{6.006}\,(\sqrt{w_rtp}+\sqrt{w_cp_c})\le\sqrt{6.006w(tp+p_c)}`$, and for Two the same with $kp$ in place of $tp$. At most $k$ rows and $k$ columns lie on the paths of a type, so $`F_{-}\le\sqrt{3.003wk(p+p_c)}`$ in the same way, and $`F_{+}^2+F_{-}^2\le 9.01wk(p+p_c)`$.

*Splitting wide layers.* A layer of width $w'\le w/4$ adds $\sqrt{w'}$ to $\sigma$. A wider one, split into pieces, adds at most $w'/\sqrt{w}+\sqrt{w}/4$, which is the tangent to the square root at $w/4$. This cost is concave in $w'$, so Jensen's inequality gives the claim. ∎

## 5. Related work, numbers and checks

### Related work

The record comes from [Carolan's compressed permutation oracle](https://eprint.iacr.org/2025/1734), which builds on [an approach of Unruh](https://eprint.iacr.org/2023/770). Our $O'$ is Carolan's query without the branch in which the cell is empty after the first $\mathsf{K}$. [Kim's](https://eprint.iacr.org/2026/2135) Theorem 1 is a summed and sharper form of our Lemma 3(a), and both the harmonic vectors and the step to $n-1$ points appear there. The states $V|D\rangle$, and the spaces that they span for each size of record, come from [Rosmanis](https://arxiv.org/abs/2103.08975) (Section 3.1). [Carolan and Majenz](https://arxiv.org/abs/2609.28469) (Section 2) also use the vanishing row and column sums, and a bound on the Gram operator like that of Lemma 1.

For the sponge that outputs one whole block of $r$ bits, Kim also bounds collisions by $O((q+L)^3/2^{\min(r,c)})$, for $q$ queries and messages of $L$ blocks in all (Theorem 4). Carolan and Majenz (Theorem 5.5) bound collisions on $s\le b-c$ bits with explicit constants. For $T=q+2L$, their amplitude is about $1.9\,T^{1.5}\sqrt{p}+4\,T^{1.5}\sqrt{p_c}$, plus at most $88\,T\,2^{-b/2}$. Theorem M(a) has the smaller main term $1.16\,(t+1)^{1.5}\sqrt{p+p_c}$, and its last term $\nu$ grows faster.

Our Theorem M(a) and Lemma 5(a) use the method of Kim's Corollary 1 and Carolan's Section 7. Our proof of Theorem M(b) follows the plan of Lemma Y, the same bound for a random function, in Section S3 of [the supplement to the quantum reductions](quantum-ledger-reductions-segments.md). For collisions in a random function, the form $t^2d$ of Theorem M(d) is Theorem 5.29 of [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305).

[Czajkowski et al.](https://eprint.iacr.org/2017/771) prove that a sponge is collapsing when it is built on a random function, or on a random permutation that the attacker can query only forward. With an invertible permutation, [Carolan and Poremba](https://eprint.iacr.org/2024/414) prove the single-round sponge one-way, [Majenz, Malavolta and Walter](https://eprint.iacr.org/2024/1140) prove it preimage resistant, and [Cojocaru et al.](https://eprint.iacr.org/2025/738) treat sponges with a constant number of rounds by lifting classical bounds. [Alagic, Carolan, Majenz and Tokat](https://eprint.iacr.org/2025/731) prove the sponge indifferentiable in this setting, and [Czajkowski, Majenz, Schaffner and Zur](https://eprint.iacr.org/2019/428) show that collapsing transfers through indifferentiability. Corollary 24 of [our page on indifferentiability](sponge-quantum-indifferentiability.md) takes that route. The figures at the top of this page compare its capacity term with the first bound of Theorem M(b) at $p=0$.

### What a sponge costs in the ledger's bounds

The flat design is a shielded ledger without recursion, in which validators derive every challenge from digests on chain. [Our quantum reductions](quantum-ledger-reductions.md) treat two variants of it, and bound the probability that an attacker creates value, spends twice or alters an approved payment, with $q$ queries to each of the ledger's two random oracles. The bound contains collapsing gaps and collision probabilities of a third hash, which in [the flat design](../systems/flat-ledger-theorems.md) is TurboSHAKE256, a sponge of capacity 512.

Circuits compute that hash, so it cannot be an oracle. Still, as a heuristic, we can put in the values for an ideal one, and ask how much worse an ideal sponge is than a random function.

Take the variant with a *searched key*, in which the prover encrypts part of its witness under a 256-bit key of its own, and the reduction finds the key by exhaustive quantum search. Use the basic reduction, in Section 4 of [the quantum reductions](quantum-ledger-reductions.md), and the *middle* parameters, whose proofs have an error of about $2^{-130}$ per round. The sponge then costs almost nothing.

| The ledger's bound | Random function (Lemma Y) | Sponge with $c=512$ (Theorem M) |
| --- | --- | --- |
| Reaches $1/2$ at | $q=2^{62.9}$ | $q=2^{62.9}$ |
| Reaches $2^{-10}$ at | $q=2^{58.2}$ | $q=2^{58.1}$ |
| For small $q$, levels off at | $2^{-17.6}$ | $2^{-17.6}$ |

The honest parties' work, which the reductions rerun, is at the allowances of Section S3 of [the supplement](quantum-ledger-reductions-segments.md), for a chain of $2^{38}$ transactions. It leaves out wallets' scanning and mining, which can lower these values of $q$ or make the bound vacuous. A step of the ledger is one evaluation of $\pi$, as is one guess at the searched key. Each step counts 8 toward $t$, which leaves room for uncomputing. Counting 16 would make the sponge's column $2^{62.8}$, $2^{57.9}$ and $2^{-14.6}$. The cap $\ell$ changes no figure in the table.

### How much capacity the reductions need

The capacity has to pay for the running time of *Fill*, the part of a reduction that rewinds the prover to collect its openings. Its term in the ledger's bound is a weight times the gap of a collapsing game with stages of $t_1$ and $t_2$ queries. The next table gives the capacity at which this term falls to $2^{-8}$, by the first bound of Theorem M(b) at $p=0$. It takes the fixed choices of Section S3, which are for the other variant, with binding commitments called *pins* in place of the key.

The table covers two refinements of the basic reduction. The *clock*, in Section S1 of the supplement, rewinds one segment of the run at a time. The *flat energy*, in Section S4 of [the options](quantum-ledger-reductions-options.md), saves time by merging two nested steps of the rewinding into one. The *base* parameters are the flat design's own, with an error of about $2^{-114}$ per round.

| Parameters and reduction | Attacker's $q$ | $\log_2t_1$, $\log_2t_2$ | Weight | Capacity |
| --- | --- | --- | --- | --- |
| Base, clock | $2^{54}$ | 137.1, 132.6 | $2^{12.0}$ | 433 |
| Middle, clock | $2^{62}$ | 141.8, 137.2 | $2^{12.0}$ | 447 |
| Base, flat energy | $2^{54}$ | 146.4, 143.4 | $2^{13.6}$ | 463 |
| Middle, flat energy | $2^{62}$ | 155.1, 152.0 | $2^{13.7}$ | 489 |

All four fit in 512 bits. The digest has to pay for the same time: if it is as long as the capacity, each capacity in the table rises by one bit. The supplement also has *strict* parameters, for $q=2^{128}$. There our reduction runs for about $2^{238}$ queries, and paying for that running time would take a capacity of about 734, or 735 bits for both capacity and digest. With 64 bytes of output the strict bound is vacuous at any capacity.

[One script](../../code/quantum-proofs/sponge-collapsing-bound/readings/sponge_readings.py) computes both tables, the figures at the top of this page and those for parallel attackers. It also extends the first table to pins and to the two refinements.

### Lean and small cases

[The Lean development](../../lean/quantum-proofs/sponge-collapsing-bound/) proves parts (a), (b) and (c) of Theorem M, with their constants (`sponge_collision`, `sponge_gap`, `sponge_gap_two`). Its attackers are unitary and start in a pure state on finite registers. In its game the challenger first measures any test of the registers and the digests, and the attacker loses if the test fails. The challenger then measures either the inputs' digests or the inputs. This covers Unruh's game (`mode_unruh`), a stage 1 that gives up, and the form in which the challenger does the hashing and keeps the digests. The sponge of FIPS 202 with its padding is an instance when digests are no longer than the rate and inputs pad to at most $\ell$ blocks (`mode_fips`). It is defined as in [note 000014](../../../000014-standards/). At Keccak's width, $c=512$ and $t_1,t_2\le 2^{150}$, the gap is at most $2^{-56}$ for digests of 512 to 1,088 bits, and $2^{-57}$ from 1,024 bits (`keccak_gap`). Without an injective padding, or with no inner bits, one block and $`s<b`$, an attacker reaches gap $1/2$ (`padding_needed`, `capacity_needed`). Part (d) and the appendix are argued on paper.

We also [test steps of the proofs numerically](../../code/quantum-proofs/sponge-collapsing-bound/), on cases too small for the theorems' own bounds to say anything, and in a simplified model of a very wide permutation.

## Appendix. Keys as prefixes

The simplest way to key a sponge is to put the key in front of the message. With $U$ keys, a hybrid argument bounds the attacker's advantage by $U$ times that for one key. But a guess at a key is a query on a whole first block, which holds the key and then the start of the message. The guess can test only the keys that were used with that same start. If at most $\mu$ keys share one, the loss should be $\mu$ and not $U$. Theorem K shows that it is, for an attacker who reaches an ideal permutation only through queries, in two settings. In one, the attacker turns quantum after its last use of the keys. In the other, it is quantum throughout, its uses of the keys stay classical, and the starts that each key may take are fixed in advance.

Let $r=b-c$ be the rate. From the main text we keep only the symbols $\pi,n,b,c,p_c,x,v,D,C,\mathsf{K},\zeta,O'$ and $\nu$, the last at the $t$ defined below.

Our main tool is Lemma P1 of [the quantum reductions for privacy](quantum-ledger-privacy.md). Suppose that two oracles agree outside a random set, which contains each address with probability at most $\delta$, given one of the oracles and the attacker's input. Then $Q$ queries in $d$ layers distinguish the oracles with advantage at most $4dQ\delta$.

### The game and the theorem

A challenger holds $U$ independent uniform keys of $\kappa\le r$ bits. The attacker makes classical *requests*, each naming a key $k_i$ and a message. The first block is $k_i\Vert\rho$. The attacker chooses $\rho$ and the later blocks from what it has seen. If there is more than one block, the last must be nonzero.

The requests trace out trees of sponge states. A *node* is a pair $(i,\rho)$ with the blocks absorbed so far, where squeezing counts as absorbing a zero block. Because last blocks are nonzero, distinct blocks of output belong to distinct nodes. In the game *Real*, the attacker gets the outer parts of the last state and of the squeezed ones. In the game *Ideal*, it gets one uniform string for each of those nodes. The challenger refuses to go past $\sigma$ nodes.

The attacker also makes $Q$ quantum queries to $\pi^{\pm 1}$, in $d$ layers of fixed widths, so that hashing $\ell'$ blocks takes it $\ell'$ layers.

**Theorem K (many keys as prefixes).**

(a) Let the attacker be classical until its last request, making $T$ queries to $\pi^{\pm 1}$ in that time, and quantum afterward. Let $\mu$ be the expectation, when the answers are uniform, of the largest number of keys that it requests with one $\rho$. Its advantage in telling Real from Ideal is at most

```math
(4dQ+T+\sigma/2)\,(\mu 2^{-\kappa}+2\sigma p_c).
```

For the other two parts, let the attacker be quantum throughout, with $Q$ and $d$ counting every query outside the challenger. Let the allowed pairs $(i,\rho)$ be fixed in advance, independently of $\pi$ and the keys, and let requests for other pairs be refused. Suppose that each $\rho$ is allowed with at most $\mu$ keys, whether or not they are requested.

(b) If inputs have one block, outputs have at most $e$ blocks, and $eU2^{-\kappa}\le\frac{1}{4}$, the advantage is at most

```math
4dQ\left(\mu 2^{-\kappa}+6(r+2)p_c\right)+U^22^{-\kappa-1}+3\sigma p_c.
```

(c) For inputs and outputs of any length, if $t=Q+\sigma\le n/2^{12}$, the advantage is at most

```math
\left(2\sqrt{dQ\mu 2^{-\kappa}}+\sqrt{2\lambda}\right)^2+U^22^{-\kappa-1}+5\nu,
```

where

```math
\lambda=10.1\,Q\sqrt{(\sigma+1)p_c}+7.7\,\sigma\sqrt{(t+1)p_c}+2\nu.
```

The square in (c) is at most $8dQ\mu 2^{-\kappa}+4\lambda$. So the term for guessing a key has no square root in any of the three parts. But $\lambda$ does have square roots, on the capacity and on the width, and it gains nothing from a bound on depth. At $c=2\kappa$, the term $2\lambda$ exceeds $4dQ\mu 2^{-\kappa}$ whenever $`d\mu<5\sqrt{\sigma}`$. It is still small: $`\lambda<2^{-87}`$ at $t=2^{110}$, $c=512$ and $r\ge 2$. Whether its square roots are needed is open.

### Proofs of (a) and (b)

Both proofs build the real permutation from an independent one, by *patching* in the challenger's pairs. Let $\hat{\pi}$ be a permutation, and $P$ a set of its pairs. Take new pairs $x_wv_w$, one for each node $w$, whose rows and columns are distinct and avoid those of $P$. For each in turn, swap two values of $\hat{\pi}$ so that $x_w\mapsto v_w$.

If $\hat{\pi}$ is uniform among the permutations that contain $P$, the result is uniform among those that contain $P$ and the new pairs. It keeps every pair $zy$ of $\hat{\pi}$ in which $z$ is no $x_w$ and $y$ is no $v_w$. So Lemma P1 applies to the two-way oracle $(\pi,\pi^{-1})$. Its $\delta$ is the probability that a given string is one of the new rows, plus the probability that a given string is one of the new columns.

*Proof of (a).* Define a game H between Real and Ideal. Each new node gets a uniform value $v_w$. Its row $x_w$ is $v_0\oplus(k_i\Vert\rho)$ for a first block, and otherwise its parent's value plus the block. Classical queries are answered by $\hat{\pi}$, and their pairs form $P$. Call a run *Bad* if a row or a column repeats among the nodes and $P$. The quantum stage gets the patched permutation, or $\hat{\pi}$ itself if the run is Bad.

A transcript consists of the attacker's randomness, the keys, $P$, and the whole values of the nodes, say $j$ of them. One that is not Bad is at least as likely in Real as in H, because $`(n-|P|-j)!\ge(n-|P|)!\,n^{-j}`$. Given the transcript, the quantum stage's oracle has the same distribution in both games. So Real is within $\Pr[\mathrm{Bad}]$ of H.

In H, fix $\hat{\pi}$, the attacker's randomness and all the outer parts. This fixes the classical run, and leaves the keys and the inner parts uniform. So $\delta=\mu 2^{-\kappa}+2\sigma p_c$, with the $\mu$ of that run. Bad has probability at most $T\delta+\sigma\delta/2$. Lemma P1 removes the patch at a cost of $4dQ\delta$, and what remains is Ideal. Both costs are linear in $\mu$, so we may average. ∎

*Proof of (b).* Assume that the keys are distinct, at a cost of $U^22^{-\kappa-1}$. Stop a chain of squeezed states if it reaches a $v$ with $\mathrm{in}(v)=\mathrm{in}(v_0)$, and let that node and the later ones answer $\bot$. For each bit $\beta$, we bound the probability that the attacker outputs $\beta$ or sees $\bot$.

Walk through all the allowed nodes, whether requested or not. There are $M\le 2^{r-2}$ of them. Rows never repeat, so their values are drawn without replacement, in any order that we like, and independently of the keys. Thus $\pi$ is the patch of an independent $\hat{\pi}$. Apply Lemma P1, with the table of all answers as the attacker's input.

A given string is the row of a first block with probability at most $\mu 2^{-\kappa}$. It is a value with probability at most $m/(2^c-1)$, where $m$ is the largest number of nodes with one outer part. If its inner part is $\mathrm{in}(v_0)$, that probability is instead $2^{-r}$ times the number of stopped chains, and this product has mean below $p_c$. The rows of later nodes are themselves values. Now $\Pr[m\ge j]\le 2^{r-j}$, so $\mathbb{E}m\le r+2$, and we may average because Lemma P1 is linear in $\delta$.

With $\hat{\pi}$ in place of $\pi$, reading $\sigma$ entries of the table differs from Ideal by at most $2\sigma p_c+\sigma M/n$. ∎

### Proof of (c)

With longer inputs there are too many possible nodes to patch them all in advance. So we run both games on records, match the real records with ideal ones, and follow the overlap of the two states from step to step.

*Proof.* Again assume that the keys are distinct. We run both games on records, with $O'$ for the attacker's queries. Let $\varphi_j$ and $\psi_j$ be the real and ideal states before step $j$, and $\psi$ the final ideal state. As in the proof of Lemma P1, put $\Xi=2[\text{output }1]-1$, and read the probability of output 1 as $(1+\langle\Xi\rangle)/2$. Hats mark the objects of the ideal game.

*The two challengers.* The run has fixed *slots* at which the challenger may make a node. It logs each request and its slot. It makes each node $w$ only once, parents first, and adds its value $v_w$ to a register that belongs to $w$ and starts at 0. The log tells which of these registers are still *blank*.

In Real, it applies $\mathsf{K}$ to row $x_w$ and then copies, which sends $\bot$ to 0. In Ideal there is a record $\hat{D}$ for the permutation, and a separate cell $H_w$ for each node, which ranges over all $n$ values and starts as $\bot$. The challenger applies $\mathsf{K}$ to $H_w$ exactly when no child of $w$ is filled, and then copies. On $\psi_j$ this simulation is exact.

*The recording errors.* The real challenger's step is $O\mathsf{K}$ at each Fourier value $\eta$ of the blank register. Take a harmonic vector. Its cells have no component along $|{+}\rangle$, so $\mathsf{K}O\mathsf{K}$ fixes it at $\eta=0$ and agrees with $O'$ there too. The omitted second $\mathsf{K}$ acts on a value that has just been copied, and moves it by at most $\sqrt{2/(n-t)}$. With Lemma 3(a), each run on records therefore stays within $t(2\delta+\sqrt{2/(n-t)})\le 0.7\nu$ of the harmonic vector of the true run, where $\delta$ is that of Lemma 3. Reading a probability from the harmonic vector costs at most the $\varepsilon\le\nu/400$ of Lemma 1. So the two runs cost less than $5\nu$ in all, and $1-\lVert\psi_j\rVert^2\le 2\nu$.

*Matching the records.* Call an edge *rooted* if its row is a *first row*, $v_0\oplus(k_i\Vert\rho)$ for an allowed pair, or if it starts at the inner part where a rooted edge ends. Suppose that the rooted edges of $D$ end in distinct inner parts, none of them $\mathrm{in}(v_0)$. Then each belongs to exactly one node, and the map $\iota$ moves it from $D$ to that node's cell. On all other records, $\iota$ is 0.

*The test vectors.* Let $\chi_j$ be either a later ideal state $`\psi_{j'}`$, or $\Xi\psi$, run backward to step $j$ by the adjoints of the ideal steps. It has three properties.

1. It does not depend on the keys.
2. It fills at most $\sigma$ cells, which agree with the copies made before step $j$. Later nodes may remain filled, without their copies, and by the condition on children their parents remain too.
3. It is invariant under shifting the inner part of any cell together with its copy, where $\bot$ and blank registers stay fixed. So, given everything else, these inner parts are uniform.

We follow $\langle\chi_j|\iota\varphi_j\rangle$, averaged over the keys. A query changes it by

```math
\langle(O'\iota^{\ast}-\iota^{\ast}\hat{O}')\chi_{j+1}|\varphi_j\rangle.
```

For a node, replace $O'$ by uncopying followed by $\mathsf{K}$. Only cells with $`|C|<t`$ meet $\varphi_j$.

*Comparing one cell.* Take the cell of a query, or of a node with no filled child. Deleting its edge changes the status of no other edge. So if the rest of the ideal cell, $H$ included, lies outside the image of $\iota$, so does the whole cell, and it contributes nothing. Otherwise let $J$ be $\iota^{\ast}$ on the cell. We will see that $J$ matches the ideal cell with a real one on $\bot$ and on all but a fraction $\varrho'$ of the values, where

```math
\varrho'=1.001(\sigma+1)p_c\ \text{ at a query},\qquad\varrho'=2.01(t+1)p_c\ \text{ at a node}.
```

Then $\lVert\zeta-J\hat{\zeta}\rVert$ and $\lVert J^{\ast}\zeta-\hat{\zeta}\rVert$ are at most $\sqrt{2\varrho'}$. So

```math
\lVert\mathsf{K}J-J\hat{\mathsf{K}}\rVert\le 4\sqrt{\varrho'},\qquad(2)
```

and the bound for $O'$ is twice as large. Distinct rests go to distinct cells.

*A layer of $q_j$ queries.* Let $X$ say that the layer queries a first row, which can be read from the addresses and the keys. On that part the overlap changes by at most $`2\lVert X\chi\rVert\,\lVert X\varphi\rVert`$. In mean square over the keys, $\lVert X\chi\rVert\le\upsilon_j=\sqrt{q_j\mu 2^{-\kappa}}$.

On the remaining part, take the queries one by one. A query to a row that starts at an inner part in $H$, or to a column in $H$, has weight at most $\sigma p_c$ on $\chi$, by property 3. For all other queries (2) applies. The unmatched values are the values in $H$, the first rows, and the rows that start at an inner part in $H$.

*A node.* The copies determine $x_w$. If the node has no filled child, (2) applies. The unmatched values are those already used, and those whose inner part is $\mathrm{in}(v_0)$, occurs in $H$, or starts an edge of $\hat{D}$. If it has a filled child, the ideal step does not apply $\mathsf{K}$. But then the value's inner part starts an edge of the real rest. Such values are a fraction at most $\varrho'$, and on them $\lVert\mathsf{K}-1\rVert\le\sqrt{2\varrho'}$.

*Paying for nodes rather than slots.* There are more slots than nodes. Let $P_j^m$ say that slot $j$ makes the $m$-th node. It reads only the log, so later steps preserve it, and for a fixed $m$ these projectors are orthogonal. Hence

```math
\sum_j\lVert P_j^m\chi_{j+1}\rVert\,\lVert P_j^m\varphi_j\rVert\le 1,
```

where for $\varphi$ we telescope the weight that has not yet made the $m$-th node. Likewise the recording errors for one $m$ are orthogonal, and the records then have at most $Q+m$ pairs. So each of the $\sigma$ nodes is paid for once. All the changes other than those on $X$, together with the loss of norm $1-\lVert\psi_j\rVert^2$, sum to at most $\lambda$.

*Closing the induction.* Averaging over the keys, let

```math
e_j^2=2-2\,\mathrm{Re}\langle\psi_j|\iota\varphi_j\rangle\ge\lVert\varphi_j-\iota^{\ast}\psi_j\rVert^2.
```

Then $\lVert X\varphi_j\rVert\le\upsilon_j+e_j$ in mean square. With $\chi$ taken from $`\psi_{j'}`$, induction gives

```math
e_{j'}^2\le 2\lambda+\sum_{j<j'}4\upsilon_j(\upsilon_j+e_j)\le\Big(\sqrt{2\lambda}+2\sum_{j<j'}\upsilon_j\Big)^2.
```

Extend $\iota$ to an isometry by placing its kernel beside the ideal space. As in Lemma P1, the advantage is the sum of a term that is linear in the difference of the final states and a term that is quadratic in it. Each is at most half of the last square, the linear one by taking $\chi$ from $\Xi\psi$. Finally, $\sum_j\upsilon_j\le\sqrt{dQ\mu 2^{-\kappa}}$. ∎

### What this suggests for the ledger's privacy

[The quantum privacy reductions](quantum-ledger-privacy.md) for the flat design assume that its keyed hash is pseudorandom, through the terms $\mathsf{prf}^{\ast}$ and $\mathsf{prf}$. [The design](../systems/flat-ledger-theorems.md) formats keyed inputs as our game asks: the key comes first, there is one $v_0$, and the last block is nonzero. But its circuits compute the hash, so they use more of the permutation than queries can give. Theorem K therefore does not prove the assumption. As in Section 5, we can use it as a heuristic for the size of one term.

Part (a) has the shape of Theorem B1 of [the privacy reductions](quantum-ledger-privacy.md), in which an attacker records the chain now and becomes quantum later, for time $`T_{\mathsf{q}}`$. The bound of B1 has six $\mathsf{prf}^{\ast}$ terms, one for each game that replaces the keyed hash by a random function.

As in Section 4 of that page, we count only queries. We take $\kappa=256$, $c=512$ and $`d=Q=T_{\mathsf{q}}`$, with $`T,\sigma\le T_{\mathsf{q}}^2/4`$, and let the ledger's two random oracles be independent of $\pi$. The number $C_k$ bounds each of three counts: the addresses; the planned inputs, the planned outputs and the posted outputs, dummies included, added together; and the releases and the hirings of a prover, failed or not. A small $C_k$ is itself an assumption. Proposition P5 of that page leaves under $2^{16.1}C_k$ keys in the six games. It pays once more the bound $\Delta+\varepsilon$ of the classical privacy theorem, and that page's Section 4 discusses the size of $\varepsilon$.

The table leaves out that cost and all other terms. It gives the $`\log_2T_{\mathsf{q}}`$ at which the six $\mathsf{prf}^{\ast}$ terms together reach $1/2$, as [the script](../../code/quantum-proofs/sponge-collapsing-bound/readings/sponge_readings.py) computes it.

| Keys that share a $\rho$ | $C_k=2^{20}$ | $C_k=2^{35}$ | $C_k=2^{40}$ |
| --- | --- | --- | --- |
| All of them, $2^{16.1}C_k$ over the six games | 108 | 100 | 98 |
| $C_k$ in each game | 115 | 107 | 105 |

The first row is what the hybrid argument gives for a random function. The second gains seven bits, and reaches $2^{-20}$ at 105, 98 and 95. It needs $\mu\le C_k$ in each of the games, which belong to the hops in Section 5 of [the flat design's theorems](../systems/flat-ledger-theorems.md). In the four games of hop (4), a call is one block that ends in its tag, so only keys of one kind share a $\rho$, and there are at most $C_k$ of each kind. The other two games have many more keys, but random values in $\rho$ keep them apart. If any two of $U$ keys share a $\rho$ with probability at most $\varpi$, then $\mu\le 1+U^2\varpi/2$.

*Plants.* Hop (5) replaces uniform values by *plants*, which are hashes $h^{\mathsf{pl}}(s^{\ast})$ of fresh secrets. They occur only in the proof, so their form is ours to choose. Let $s^{\ast}$ fill a whole word of 64 bytes. Its first half is the key, and the reduction draws the second half, so the hop is still one game of pseudorandomness. The later steps use a plant only as a call under a tag that no relation uses, and redraw only its key. Here $\varpi=2^{-256}$.

*Salts.* Hop (3) treats the salts of a proof's Merkle leaves as keys, and $\rho$ is the start of a committed column. Let that start hold the values of $f_M$ and of the seven polynomials that mask $g$ in Section 6 there, as it does in [our prover for the base set](../../code/systems/flat-ledger-theorems/payment-proof/commit.h). The prover draws these eight polynomials uniformly and afresh for each proof, so their values at any two columns are independent and uniform in a field of 16 bits. Here $\varpi=2^{-128}$, and $U\le 2^{16}C_k$ because the columns are points of that field. This gives $\mu\le 2$ for $C_k\le 2^{48}$.

We get no such gain for Theorem B2 of [the privacy reductions](quantum-ledger-privacy.md), whose attacker is quantum throughout. Parts (b) and (c) allow such an attacker, but their $\mu$ would count all the keys that serve one purpose.

### Related work on keyed sponges

[Hosoyamada](https://eprint.iacr.org/2025/1059) proves quantum security for keyed sponges with one key. Theorem 7 there, for a prefix key with $\kappa>r$, has terms of the same shape as $\lambda$. [Daemen et al.](https://eprint.iacr.org/2024/1618) give the classical terms for many keys, both without an index (Corollary 1) and with one (Corollary 2). [Daemen, Mennink and Van Assche](https://eprint.iacr.org/2017/498) give a classical bound for the full-state keyed duplex that is largely independent of the number of instances. The patch is the reprogramming step that [Alagic, Bai, Katz and Majenz](https://eprint.iacr.org/2021/1601) (Lemmas 3 and 6) and [Alagic et al.](https://eprint.iacr.org/2022/1097) (Lemmas 4 and 6) use for the Even–Mansour cipher and its tweakable form, where it comes with a square root.
