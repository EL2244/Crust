# Opening a committed line with hash chains

Two proofs made at different times may have to show that they speak of the same secret $a$. A wallet might prove most of a payment in advance, and leave a signing device to prove later that it holds the key to the account being spent. A line can link the two. The early proof commits to $\Delta\mapsto u+\Delta a$ over a large field, with a secret random intercept $u$, and the later proof fixes a line of its own. Different lines meet at most once, so agreement at a random $\Delta$ is strong evidence that the slopes are equal. And one point of the line says nothing about its slope.

But $\Delta$ is known only after the early proof is finished. The line has to be opened outside the circuit, and the opening costs bytes. How short can it be with hashes alone?

A hash-based polynomial commitment normally needs a test that the committed data has low degree. In this setting the early proof can itself vouch for low degree, and only the spot checks are left to do. We arrange them along hash chains, in which a single node opens an entire run of symbols. On that layout, [an opening](../../code/short-proofs/deferred-line-opening) over a 128-bit field is 1,148 bytes long using 16-byte nodes, or 1,837 using 32-byte nodes. By comparison, VOLE in the head (the proof system underlying FAEST) opens a line of this kind by revealing 16-byte seeds from trees. Those seeds by themselves amount to 2,048 bytes, or 1,632 if the trees are tuned, so only our 16-byte set is shorter than both. The price is paid in the early proof, which computes about 1,530 hashes, one for each step of the chains.

We prove the commitment binding, and hiding for a single opening, against classical adversaries when the hashes are modeled as random oracles. When the early proof evaluates those hashes inside a circuit, hiding is only heuristic, and binding is proved with a weaker bound, which grows with the number of secrets that share a commitment's label. In a variant of the same size, only the secrets that share the whole commitment count, and for randomly chosen hashes they are few, over all slopes at once. Beyond that count, with 32-byte nodes the bound asks of the chains only collision resistance of their hashes truncated to node length. With 16-byte nodes, we must instead assume that finding a collision with the holder's chains is no easier for the fixed hash than for an oracle.

## 1. The scheme

### The idea

Write the large field as $K=F[X]/f$, for a small field $F$ such as the bytes. The line's holder hides its slope and intercept in two long random polynomials, $P\equiv a$ and $M\equiv u$ modulo $f$. The line's value at $\Delta$ is then the residue of $Q=M+\Delta P$. To lie about the value is to put forward a different polynomial $Q'$, and the verifier catches that by comparing $Q'$ with committed pieces of $P$ and $M$.

The pieces are Taylor coefficients, as in a multiplicity code. Each hash chain belongs to a point of $F$, and its steps, from the bottom up, carry the successive Taylor coefficients of $P$ and $M$ at that point. Take two chains, at 0 and 1. Opening two steps of the first and one of the second shows $P(0)$, the derivative of $P$ at 0, and $P(1)$. That is exactly $P$ modulo $X^2(X-1)$. As in a Winternitz signature, each chain costs one node whatever the height to which it is opened, because the verifier hashes down from that node.

We open almost as many steps as $Q$ has coefficients, so $Q$ need not be sent. The verifier rebuilds it from the opened steps, the claimed value and a few top coefficients. Any claimed value gives some polynomial. What binds the holder is that *the heights must be the hash of the rebuilt polynomial*. In our smaller parameter set the chains have 1,530 steps, and the hash picks 748 of them. A false $Q'$ can agree with $Q$, counting up from the bottoms of the chains, on at most 778 steps. Those are fixed before the hash picks, and the pick must fall entirely among them.

One more saving comes from $P$ and $M$ being random. On about half of the chains, which we call *pure*, the hash itself generates the coefficients, and the verifier gets them for free on the way down. Only the other, *explicit* chains have coefficients that must be sent.

### The construction

Let $\vert F\vert=q$, let $f\in F[X]$ be monic and irreducible of degree $g\ge 2$, and put $K=F[X]/f$ and $\sigma=2g-1$. Elements of $K$ are written as polynomials of degree below $g$.

There are $v_1$ pure chains of length $w_1$ and $v_2$ explicit chains of length $w_2$. Put $n=v_1w_1$. Chain $c$ belongs to a point $e_c\in F$, and the points are distinct. Its nodes are $`z_{c,i}`$, with $`z_{c,0}`$ at the bottom, and step $(c,i)$ leads from $`z_{c,i}`$ down to $`z_{c,i-1}`$. A polynomial's *symbol* at that step is its coefficient of $(X-e_c)^{i-1}$.

An opening shows $n$ steps, of which a fixed number $E\le\min(n,v_2w_2)$ are explicit. So let $\Omega$ be the set of vectors of heights $J=(j_c)$, each between 0 and its chain's length, that sum to $n-E$ on the pure chains and to $E$ on the explicit ones. A polynomial's symbols up to $J$ are equivalent to its residue modulo

```math
\Pi_J=\prod_c(X-e_c)^{j_c},
```

which has degree $n$. Every hash call below also reads its role and all parameters, including those of the protocol that uses the scheme.

**Gen**$`(a;\rho)`$ commits to the slope $a\in K$, using a 256-bit secret $\rho$.

1. Compute a 256-bit label $\kappa=H_0(\rho,a)$. From $H_1(\rho,a)$ take the top node of every chain and the top $\sigma$ coefficients of $M$.
2. Walk down the pure chains. At each step, $`H(\kappa,c,i,z_{c,i})`$ gives the next node $`z_{c,i-1}`$ and the symbols of $P$ and $M$.
3. Let $P$ be the polynomial of degree below $n+g$ that has those symbols and satisfies $P\equiv a \pmod f$. Let $M$ be the polynomial of degree below $n+\sigma$ that has its symbols and top coefficients. The intercept is $u=M\bmod f$.
4. Walk down the explicit chains. Here $H$ also reads the step's symbols of $P$ and $M$, and gives only the next node.
5. Compute the root $`\theta=H_2(\kappa,(z_{c,0})_c)`$. The commitment is $(\kappa,\theta)$.

The early proof shows that the holder ran all of Gen.

**Open**$`(\Delta,m)`$ opens the line at $\Delta\in K$, and binds a message $m$ as it does so. Compute $Q=M+\Delta P$, which has degree below $n+\sigma$, and the value $y=Q\bmod f=u+\Delta a$. Let $J$ be $H'(\kappa,\Delta,m,Q)$ reduced to $\Omega$, in such a way that each element has probability at most $\pi$. The opening is a canonical encoding of $J$, the nodes $`z_{c,j_c}`$, the explicit symbols up to $J$, and the top $\sigma-g$ coefficients of $Q$.

**Ver** walks down every chain from the given node and checks the root $\theta$. The symbols that it passes give it $M+\Delta P$ modulo $\Pi_J$. It rebuilds the unique $Q'$ of degree below $n+\sigma$ that has this residue modulo $\Pi_J$, the residue $y$ modulo $f$, and the given top coefficients. It then checks that $H'(\kappa,\Delta,m,Q')$ reduces to $J$.

## 2. Binding and hiding

Throughout, $t$ counts all oracle queries, including those of honest parties.

### Binding

The binding game takes the early proof at its word: the adversary must name the $a$ and $\rho$ behind its commitment. It also outputs a tuple of $\Delta$, $m$, $y$ and an opening. It wins if Ver accepts the tuple at the commitment that Gen$`(a;\rho)`$ produces, although $y\ne u+\Delta a$.

**Theorem 1 (binding).** Let

```math
\varepsilon=\pi\max_{x+x'=\sigma-1}\binom{x+v_1-1}{x}\binom{x'+v_2-1}{x'}.
```

(i) If all hashes are random oracles, the adversary wins with probability at most $t\max(\varepsilon,2^{-\nu})+t^2/2^{255}$, where $\nu$ is the least length in bits of a node or of $\theta$.

(ii) Suppose that only $H'$ is a random oracle, that $a$ must lie in a set fixed before $H'$ is drawn, and that at most $\ell$ pairs $(\rho,a)$ with $a$ in that set give any one $\kappa$. Then the adversary wins with probability at most $G+\ell t\varepsilon$, where $G$ is the probability that Ver's walk differs from Gen's and still reaches $\theta$.

*Proof.* (i) The last term covers two events: that two pairs $(\rho,a)$ give one $\kappa$, and that a $\kappa$ is hashed before $H_0$ outputs it. Outside them, we may sample the whole of Gen at the moment when $H_0$ outputs $\kappa$. Any input to $H$ under $(\kappa,c,i)$ other than Gen's then has a fresh answer and a single target, Gen's node $`z_{c,i-1}`$, which it hits with probability at most $2^{-\nu}$. The same goes for $H_2$ under $\kappa$, with target $\theta$. If there is no such hit, then climbing up from $\theta$ shows that Ver's walk is Gen's, so the opened symbols are the true ones.

It follows that $\Pi_J$ divides $W=Q'-Q$. This polynomial has degree below $n+\sigma$, it is nonzero because $y$ is wrong, and it is fixed by the input to $H'$. We count the $J$ that suit it. Each $j_c$ is at most the order to which $W$ vanishes at $e_c$. Say that these orders sum to $n-E+x$ on the pure chains and to $E+x'$ on the explicit ones. The degree of $W$ forces $`x+x'<\sigma`$. To choose $J$ is to spread a shortfall of $x$ over $v_1$ chains and one of $x'$ over $v_2$ chains, and the number of ways is at most the product of the two binomials. That product does not decrease with $x'$, so we may take $x+x'=\sigma-1$. Each query to $H'$ therefore succeeds with probability at most $\varepsilon$.

(ii) Outside the event that $G$ counts, the opened symbols are again Gen's. An input to $H'$ now leaves up to $\ell$ candidates for $Q$, and we apply the same count to each. ∎

### Hiding

**Theorem 2 (hiding and unforgeability).** Let all hashes be random oracles, and take $N$ commitments, each with a fresh secret $\rho$. For each, the adversary names $a$, sees $(\kappa,\theta)$, names one pair $(\Delta,m)$, and gets $y$ and the opening. A simulator that is not given the slopes can produce this view to within statistical distance

```math
\delta=t/2^{\nu}+2Nt/2^{256}+t/q^{\sigma}.
```

The adversary gets any other tuple accepted at one of these commitments with probability at most $\delta+t/2^{\nu}+t\pi$. So an opening is also a strongly unforgeable one-time signature.

*Proof.* The simulator chooses the heights first. It draws $\kappa$, the future answer of $H'$ and hence $J$, the nodes at $J$ and the explicit symbols up to $J$, and walks down to $\theta$. Given $(\Delta,m)$, it draws $y$ and the top coefficients, rebuilds $Q$ and programs $H'$.

The three terms of $\delta$ cover the queries that could tell the difference. The first is for a query on a node above $J$, where each query again has one target. The second is for a query on a secret $\rho$, or on a $\kappa$ before Gen has produced it. The third is for an early query on the programmed input.

Without such queries, the real nodes at $J$ are uniform, and so are $M$ and the $r$ in $P=a+fr$. Since $f$ has no root in $F$, it is prime to $\Pi_J$. Hence $P$ and $M$ are uniform modulo $\Pi_J$, whatever $a$ is. The quotient of $M$ by $\Pi_J$ is still uniform given those residues. For any $\Delta$, its $\sigma$ coefficients map bijectively to $y$ and the top coefficients of $Q$, because $f\Pi_J$ has degree $n+g$. So the real view is distributed as the simulated one.

Now take a forgery with heights $J'$. If $J'\ne J$, then $J'$ is higher on some chain, since the sums are equal. Ver must then query a hidden node or a second preimage. If $J'=J$, the forgery needs either a second preimage or a new input to $H'$ that lands on $J$. ∎

A commitment can be opened only once. Values at two points reveal $a$, and any second opening loses the signature bound. So $\rho$ is either used once, or derived from a secret together with everything that fixes the parameters, $a$, $\Delta$ and $m$. The second way adds to $\delta$ the chance of guessing that secret, and needs $\Delta$ and $m$ before Gen runs. Where $\Delta$ is drawn after the early proof, each opening needs a fresh $\rho$ and an early proof of its own.

### When a circuit computes Gen

The verifier of a zero-knowledge proof never queries $H_0(\rho,a)$, so it could not tell if the prover had invented the oracle's answer. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) prove a related impossibility for succinct arguments. In use, then, Gen's hashes are fixed functions that the circuit computes, and the early proof must be extractable and simulatable. Theorem 2 then rests on the random-oracle heuristic. Binding comes from Theorem 1(ii), since $H'$ stays outside the circuit, and it depends on $G$ and $\ell$.

Two different walks that both reach $\theta$ must merge somewhere. So $G$ is at most the probability of finding a collision in $H_2$, or two inputs on which $H$ gives the same node. At a pure step the two inputs may give different symbols, so it is $H$ truncated to its node that must resist collisions. That is enough for 32-byte nodes, but says little for 16-byte ones. There we have to assume that colliding with Gen's own walk is as hard for the fixed hash as part (i) shows it to be for an oracle.

For a single slope $a$, a randomly chosen $H_0$ sends some $\ell+1$ of the $2^{256}$ values of $\rho$ to one $\kappa$ with probability at most $\binom{2^{256}}{\ell+1}2^{-256\ell}\le 2^{256}/(\ell+1)!$. So $\ell\le 78$ except with probability $2^{-128}$, which costs about six bits. But $\ell$ grows with the number of slopes allowed, and if $a$ is free to range over all of $K$, part (ii) is vacuous at the parameters of Section 3.

Letting $H'$ also read $\theta$ restores it, at no cost in bytes. The proofs of Theorems 1 and 2 go through, and $\ell$ then counts only the pairs that give one $(\kappa,\theta)$. Choose Gen's hashes at random, and take $\ell+1$ of the $2^{384}$ pairs in turn. Each later pair gives the first one's $\kappa$ with probability $2^{-256}$. Its bottom nodes repeat those of an earlier pair only if each of its pure chains merges with an earlier one, which has probability below $2^{-2000}$ at these parameters. Otherwise its input to $H_2$ is new, and gives the first pair's $\theta$ with probability at most $2^{-\nu}$. So some $\ell+1$ pairs share a commitment with probability at most about $2^{384+(128-\nu)\ell}/(\ell+1)!$. Except with probability $2^{-128}$, this gives $\ell\le 98$ for 16-byte nodes and $\ell\le 4$ for 32-byte ones, over all slopes at once.

## 3. Sizes, related work and open questions

### Sizes

The parameters are $q=256$ and $g=16$. A symbol is then a byte, and $K$ has $2^{128}$ elements. $H'$ outputs 256 bits, long enough for $\pi$ to be essentially $1/\vert\Omega\vert$. The root and a node have the same length, and both sets below have $\varepsilon\le 2^{-128}$. The sizes do not include $\kappa$, $\theta$ or $y$, nor the later proof, which is sent as well. [A script](../../code/short-proofs/deferred-line-opening/sizes.py) calculates them with the bounds, and [an implementation](../../code/short-proofs/deferred-line-opening/line.py) of the scheme builds openings of these lengths. For a toy set, a lie attains the count of Theorem 1 exactly.

| Node | $(v_1,w_1,v_2,w_2,E)$ | Opening | Hiding distance $\delta$ for one commitment |
|-|-|-|-|
| 16 bytes | $(22,34,23,34,194)$ | 1,148 bytes | about $t/2^{128}$ |
| 32 bytes | $(20,39,21,36,243)$ | 1,837 bytes | about $t/2^{248}$ |

To compare, the seed trees of VOLE in the head, introduced by [Baum et al.](https://eprint.iacr.org/2023/996), spend one 16-byte seed on each bit of $\Delta$, without grinding or other optimizations. For a 128-bit $\Delta$ that is 128 seeds, or 2,048 bytes, before their commitments and corrections. With grinding and one shared tree, a later paper by [Baum et al.](https://eprint.iacr.org/2024/490) brings it down to 102 seeds, or 1,632 bytes, in FAESTER-128s.

With all hashes random, Theorem 1(i) gives each set 126.3 bits of binding, meaning that the bound reaches 1/2 at $2^{126.3}$ queries. With Gen's hashes fixed, a single slope and $\ell\le 78$, part (ii) gives about $G+t/2^{121.7}$. When $H'$ also reads $\theta$ and the slope is free, $\ell\le 98$ gives about $G+t/2^{121.4}$ with 16-byte nodes, and $\ell\le 4$ gives $G+t/2^{126.0}$ with 32-byte ones. Only with 32-byte nodes can collision resistance alone hold $G$ to a similar level.

The sets have 1,530 and 1,536 steps, and a step is one hash that the early proof must compute. With 32-byte nodes its input exceeds 64 bytes, so it is one BLAKE3 call only in a [keyed mode](../../conventions.md#hashes). The early proof also computes $H_0$, then $H_1$ and $H_2$, which give and read about 750 bytes each (1,340 with 32-byte nodes), and the explicit symbols. As matrices, the linear maps to those symbols take $v_2w_2(2n+g+\sigma)$ products of a byte by a constant, about 1.2 million.

### Related work

[Frigo and shelat](https://eprint.iacr.org/2024/2010) link two proofs by a one-time MAC on their shared witness, which is also the value of a line; both of their circuits compute it. [One of our signing designs](../signing/hidden-key-authorization.md) links a stateless device's proof to a payment's in the same spirit, but there the payment's proof is finished after the device has signed. [Baum and Zok](https://eprint.iacr.org/2026/337) draw one-time linearly homomorphic commitments out of VOLE in the head. [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889) study how best to encode a message as heights on hash chains. [Tiwari and Feickert](https://eprint.iacr.org/2026/1568) and [Sergeevitch et al.](https://eprint.iacr.org/2026/1684) make a Winternitz opening reveal the labels of a garbled circuit.

### Open questions

The main one is how to link the line to a stateless signer, with a proof that holds when a circuit computes Gen. VOLE in the head suits the signer, because it commits to each bit of a witness as the slope of a line, and its last challenge opens all those lines at one point. The signer would shift its line for $a$ onto the committed one before that challenge. Even so, the opening would add to a payment's on-chain bytes. For the commitment itself, we would like bounds against quantum attackers and a lower bound on the size of an opening.
