# Lower bounds for stateless random-oracle signatures under ordinary unforgeability

A signer that keeps only a seed is safe to clone or to restore from a backup, which makes stateless hash-based signatures attractive for a [signing device](../../04-signing.md). They are also large, because designs such as SLH-DSA stack many one-time signatures in a tree. How much better could a cleverer design do?

We prove asymptotic lower bounds for stateless schemes whose only source of hardness is a random oracle, using classical forgers with unlimited computation. Suppose that a scheme makes polynomially many oracle queries, that its signatures verify at least half the time, and that it has $\lambda$ bits of security for $2^{\Omega(\lambda)}$ signatures on $\lambda$-bit messages. Then its verifier must make $\Omega(\lambda^2/\log^2\lambda)$ queries, which trees match. If the verifier's queries are fixed by its input, its signatures must also have $\Omega(\lambda^3/\log^2\lambda)$ bits, which trees match to within a logarithm.

[Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) derive this length from a conjecture, in a game where the forger may resample oracle answers. We prove their conjecture up to a constant in the exponent, and obtain the length in the ordinary unforgeability game.

## 1. The idea and the main theorem

### Counting in a tree

Start with a tree in which each node holds a one-time key for each of its children. The signer follows a random path from the root, rebuilding the nodes on it from a seed. At each level, a one-time key signs the keys of the node below by opening $k$ of its secrets, and the verifier hashes them.

Suppose that signing takes at most $q$ queries. A one-time key then has at most $q$ secrets, so at most $q^k$ possible signatures, and a forger who tries about $q^k$ nodes of its own is likely to find one that an existing signature fits. So $k$ must be at least about $\lambda/\log q$. A node also has at most $q$ children, so giving $Q$ signatures separate leaves takes $\log Q/\log q$ levels. In all, the verifier hashes at least about $\lambda\log Q/\log^2q$ secrets.

### Counting without a tree

An arbitrary scheme has no levels, so we need another way to find the one-time signature inside it. Look at the tree after $t$ signatures. Near the root every key has been used, and the next signature only repeats what is public. Near the leaves, its path runs through keys that the signer has never computed. Only in a narrow band between the two does it open secrets that the signer has hashed before but has never shown. We call such oracle inputs *old*.

That notion makes sense in any scheme, and every stateless scheme turns out to have a narrow band. If key generation is cheap and the verifier makes $v$ queries, then at a suitably random time $t\le Q$, a signature shows on average at most about $k=v\log q/\log Q$ old inputs.

Our forger asks for $t$ signatures, and then for a smaller batch. It keeps the batch's old inputs and forgets the rest of the batch. Next it invents a secret key, and a past for the signer, that fit all that it remembers. It signs a new message with that key, using the real oracle wherever the invented past is silent, and hopes that the verifier reads no invented value.

In the tree, this works when the new path meets a one-time key that the batch opened, and the forger's own node below it happens to need the same secrets. In general it works with probability $q^{-O(k)}$, provided that what was kept from the batch can be described in $O(k\log q)$ bits per signature. So $k\log q$ must be of order $\lambda$ at least, and we recover the count that we made for the tree.

The difficulty is that a forger cannot always tell which inputs are old. When it can, the proof is short (Proposition 9), and guessing them costs little if $q\ge v^{\sqrt{v}}$. Most of this page deals with the schemes of polynomial cost where it cannot tell.

### The main theorem

Key generation makes at most $q_G$ oracle queries, verification at most $v$, and signing and verification together at most $q$. *Completeness* is the probability that an honest signature on a uniform message verifies. A scheme has *level $\lambda$ for $Q$ signatures* if every forger that makes $T\ge 1$ queries to the oracle and the signer together, at most $Q$ of them to the signer, wins with probability at most $T2^{-\lambda}$.

**Main theorem.** There are absolute constants $c,c'>0$ such that the following hold for every stateless scheme with a deterministic verifier.

- **(a)** Work in the model of Chayet et al., where $q$ bounds the queries of all three algorithms together at every message length, and the forger chooses that length. Suppose that completeness is perfect and $v\le q/2$, and put $\phi(v)=\min(v,\lceil c\sqrt{v}\rceil)$. For all $\delta,\mu\in(0,1]$, some forger with $cq^2\binom{q}{\phi(v)}/(\mu\delta^2)$ signatures and queries wins with probability above $1-\delta-\mu$.
- **(b)** Suppose that the scheme has level $\lambda$ for $Q\ge 1$ signatures, completeness at least $1/2$ and messages of $\lambda$ bits or more, where $q\ge 2$ and $c\log q\le\lambda\le q$. Put $Q'=\min(Q,2^{\lambda/8})/((1+q_G)q^c)$. Then $v\ge c'\lambda\log Q'/\log^2q$.
- **(c)** Suppose in (b) that the verifier's queries are fixed by its input. Then the longest honest signature has $\ell\ge c'\lambda^2\log Q'/\log^2q-c$ bits.

Parts (b) and (c) also hold for a randomized verifier, in (c) if its queries are fixed by its input and its randomness together (Section 9).

Part (a) builds on the forger of [Barak and Mahmoody](https://eprint.iacr.org/2008/033), which uses one signature and about $\binom{q}{v}$ queries. Conjecture 5.9 of Chayet et al. says that, with many signatures, a smaller function of $v$ can take its place. They use it with $\lfloor\sqrt{v}\rfloor$, and (a) proves it with $\phi(v)$. The square root comes from a balance. More signatures leave fewer old inputs, and the two costs $Q$ and $q^k$ meet at $Q=q^{\sqrt{v}}$.

For example, fix $v=10^4$, perfect completeness and a constant probability of failure, and let $q\ge q_G$ grow. Barak and Mahmoody's forger makes on the order of $q^{10002}$ queries. The forger of Proposition 9, which guesses the old inputs, makes $q^{103+o(1)}$, given $q^{101+o(1)}$ signatures and a space of $q^{203+o(1)}$ messages. In the other direction, there is a tree that withstands $q^{49-o(1)}$ signatures and queries. Guessing gives the exponent $O(\sqrt{v})$ only while $\sqrt{v}\log v=O(\log q)$, and $O(v^{2/3})$ in general. The forger behind (a) has no such limit, but its constants are larger: in this example it makes $q^{1166+o(1)}$ queries. [A script](../../code/signing/plain-signature-floors/guessing.py) computes these exponents. The limits are approached slowly: at $q=10^{100}$ the two forgers make about $q^{168}$ and $q^{1912}$ queries (Section 7 computes the second).

So the constants differ, but the orders are right. For $6\le v\le q^{1-\Omega(1)}$, the trees of Section 9 match the exponent of (a) up to a constant, and likewise match (b) when $Q'=2^{\Omega(\lambda)}$. At $Q=2^{\lambda}$ and $q_G\le q=\lambda^4$, part (c) is one logarithm below the trees with fixed queries. [A supplement](plain-signature-floors-adaptive.md) extends the length $\Omega(\lambda^3/\log^2\lambda)$ to deterministic verifiers that query adaptively, if they make $o(\lambda^3/\log^3\lambda)$ queries and the answers are polynomially long.

### What the bounds cover

The bounds describe how costs must grow, and say nothing at practical sizes. With the constants of the proof on this page, we compute that (b) is vacuous for $`Q<2^{212}`$ or $`\lambda<58000`$, and (c) for $`Q<2^{191}`$ or $`\lambda<12000`$. Part (a) improves on Barak and Mahmoody only for $v>c^2$, and (b), at $q=\lambda^4$, only at far larger sizes than these. Section 11 gives the constants and the forms of these results proved in Lean, which start at much larger sizes.

The counts $q$ and $\ell$ are totals over a signing device and the host computer that drives it, so the lower bounds say nothing about the device's own work or the length of what it sends. A cache that is rebuilt from the seed alone is part of key generation, so it only takes about $\log q_G$ from $\log Q'$. A proof system that runs the verifier query by query pays for each query in constraints.

There are real ways out. The signer can keep state, such as a counter that must never repeat, together with a cache that grows with use. Section 9 sketches a stateful scheme that beats (b) and (c) at $Q=2^{\lambda}$, and shows that a counter alone does not change their orders. A scheme can rest on a hard problem outside the oracle, as lattice signatures do, or put a proof about the hash function in place of the verifier. The bounds also leave room for short messages, and for key generation that makes nearly $\min(Q,2^{\lambda/8})$ queries. Rerandomizable and threshold signatures need another model, which is in [the page on unlinkable signing rates](../keys/unlinkable-signing-rates.md).

## 2. Model and results

**The oracle.** We call the oracle's inputs *cells*. They form a countable set, and the values $f(x)$ are independent, each on a finite set. Only queries are counted: time is free, and so are the lengths of keys, cells and values. All algorithms are classical. Since our forgers are classical too, the bounds also apply to schemes that must resist quantum forgers. The security of the trees in Section 9 is for classical forgers only, so the bounds are not shown to be tight for such schemes.

**The scheme.** A scheme is $(\mathsf{Gen},\mathsf{Sign},\mathsf{Ver})$. All randomness is drawn from countable sets. The signer $\mathsf{Sign}(sk,m)$ may be randomized and keeps no state. Messages lie in a finite set $\mathcal{M}$, and "$`\lambda`$ bits or more" means $|\mathcal{M}|\ge 2^{\lambda}$.

The verifier $\mathsf{Ver}(pk,m,\sigma)$ is deterministic and may be adaptive. It has *fixed queries* if, for every string $\sigma$, the list of cells that it reads is determined by $(pk,m,\sigma)$. Chayet et al. call this "deterministic query" (their Definition 3.9). We pad the verifier so that $v\ge 2$. This is harmless in (b), where $v=0$ contradicts the level and $v=1$ halves $c'$.

**Runs.** A *run* $\rho$ is a uniform message together with signing randomness. It executes $\mathsf{Sign}$ and then $\mathsf{Ver}$, and reads at most $q\ge v$ cells. The list of cells that $\mathsf{Ver}$ reads is $V(\rho)$, and we say that the run *shows* them. The *record* $\mathsf{rec}(\rho)$ is what a forger sees of the run: $(m,\sigma)$, with $V(\rho)$ and its values. The *trace* is the whole of it: $\rho$, with every cell read and its value.

A *world* $\omega$ is the oracle $f$ together with the randomness of $\mathsf{Gen}$. Given the world, runs are independent and identically distributed, and this is the only use that we make of statelessness. Let $`\alpha_{\omega}`$ be the probability that a run accepts in $\omega$. Completeness $\alpha$ gives $`\Pr[\alpha_{\omega}\ge\eta]\ge\alpha-\eta`$.

**The game.** The *plain* game is ordinary unforgeability (EUF-CMA) with a fixed oracle, as in Definition 3.16 of Chayet et al. [A companion page](signature-redraw-floors.md) gets sharper bounds by letting the forger redraw and restore oracle answers after its last signature. No forger here does, and those of Theorems 1 and 2 and of Proposition 9 use less than the plain game allows. They ask only for signatures on uniform messages, and fix how many before they see any answer. So these results, and (b) and (c), hold for schemes that need only resist random-message attacks. The forger of part (ii) of each theorem also forges on a uniform message, which the challenger could choose.

**Notation.** We write $\log$ for $\log_2$. The absolute constants $c,c'$ are new in each statement. An expectation conditioned on a null event is 0, and "with odds $z$" means with probability $z/(1+z)$.

### Two forgers

The main theorem follows from two general ones. In the first, the forger draws its time $t$ from a range that spans a factor $e^{\Lambda}$, and $k$ is the resulting bound on old cells. Part (i) keeps trying until it has very likely won, in the worlds where honest signatures often verify. Part (ii) tries once, and needs far fewer signatures.

**Theorem 1 (verifier queries).** Let $\eta\in(0,1]$, $\delta\in(0,\frac{1}{2}]$ and $\Lambda\ge 1$, and put

```math
k=\Big\lceil\frac{4}{\eta}\Big(\frac{v\ln(1+q/v)}{\Lambda}+1\Big)\Big\rceil,\qquad P=\frac{qk}{\eta}\Big(\Lambda+\ln\frac{1+q_G}{\delta}\Big).
```

- **(i)** Put $N=(1+q_G)e^{\Lambda}P^{ck}$. If $|\mathcal{M}|\ge N/\delta$, then some forger with $N$ signatures and $N/\delta^2$ queries wins with probability at least $`\Pr[\alpha_{\omega}\ge\eta]-\delta`$.
- **(ii)** Put $N=(1+q_G)e^{\Lambda}P^c$. If $|\mathcal{M}|\ge NP^{ck}/\delta$ and $`\Pr[\alpha_{\omega}\ge\eta]\ge\delta`$, then some forger with $N$ signatures and $NP^{ck}/\delta^2$ queries wins with probability at least $\delta P^{-ck}$.

A short signature can make the verifier read many old cells, so the bound on length counts only those that are hard to predict. Roughly, $k$ such cells take $k\gamma$ bits to specify, and a signature of fewer than $Jk\gamma$ bits cannot hold $k$ of them for each of $J$ well-separated times.

**Theorem 2 (length).** Let $\mathsf{Ver}$ have fixed queries, and let honest signatures have at most $\ell$ bits. Let $\eta,\delta$ be as above, and let integers $k\ge 2$, $J\ge 1$ and a real $\gamma\ge 1$ satisfy

```math
Jk\gamma\ge\ell+1+\log\frac{256}{\eta\delta}.
```

Put

```math
\Delta=1+\Big\lceil\frac{64qJ}{\eta}\Big\rceil,\qquad P=\frac{qkJ}{\eta}\Big(\gamma+\ln\frac{1+q_G}{\delta}\Big).
```

Then (i) and (ii) of Theorem 1 hold with $\Delta^J$ in place of $e^{\Lambda}$, and with the number of oracle queries multiplied by $N2^{\gamma}$.

### Deriving the main theorem

Each part of the main theorem is now a choice of parameters.

**Corollary 3.** Part (a) holds. Further, let completeness be perfect, $q_G\le q$ and $\delta\in(0,\frac{1}{2}]$. There is a $T$ with

```math
\ln T=O\Big(\sqrt{v\ln(1+q/v)\ln q}+\ln q\Big)+3\ln(1/\delta)
```

such that, if $|\mathcal{M}|\ge T$, some forger with $T$ signatures and queries wins with probability at least $1-\delta$.

*Proof.* In Theorem 1(i) take $\eta=1$ and $\Lambda=1+\sqrt{v\ln(1+q/v)\ln q}$. Then $k\ln q=O(\Lambda+\ln q)$ and $P\le q^{O(1)}(1+\ln\frac{1}{\delta})$. Since $(1+\ln\frac{1}{\delta})^{ck}\le(ck)^{ck}e/\delta$, the second claim follows. In particular, $T\le q^{c_1\sqrt{v}}\delta^{-3}$ for an absolute constant $c_1$.

For (a), let $c$ exceed both $(4c_1+1)^2$ and the constant in Theorem 3.21 of Chayet et al., which is their form of Barak and Mahmoody's theorem. If $\phi(v)=v$, as it is for $v\le c^2$, then (a) is that theorem, and one signature suffices. Only this case needs the rest of their model, such as uniform oracle answers and a deterministic signer.

Otherwise $j=\lceil 4c_1\sqrt{v}\rceil$ satisfies $j\le v^{3/4}$ and $j\le\phi(v)\le q/2$, so $\binom{q}{\phi(v)}\ge(q/j)^j\ge q^{c_1\sqrt{v}}$. Now apply the second claim with $\frac{1}{2}\min(1,\delta+\mu)$ in place of $\delta$, and use $\min(1,\delta+\mu)^3\ge\mu\delta^2$. ∎

**Corollary 4.** Part (b) holds. Further, let a scheme have level $\lambda$ for $Q$ signatures, where $\lambda^c\le Q\le 2^{\lambda}$, with $q_G\le q$, completeness at least $\frac{1}{2}$ and $|\mathcal{M}|\ge 2^{\lambda}$. Then $q=\Omega(\lambda\log Q/\log\lambda)$ as $\lambda\to\infty$.

*Proof.* Take $\eta=\delta=\frac{1}{4}$ in Theorem 1(ii). We may assume $Q'>1$, so that $\ln(1+q_G)\le\lambda\le q$, and $P\le q^{O(1)}$ whenever $\Lambda\le\lambda$. Choose $\Lambda=1+\ln Q'$. Then $N\le\min(Q,2^{\lambda/8})$, if the $c$ of (b) is large enough.

The forger's queries, divided by its probability of winning, come to at most $128NP^{2ck}$. If this were below $2^{\lambda}$, there would be enough messages and the forger would contradict the level. So $k=\Omega(\lambda/\log q)$. As $\lambda\ge c\log q$, this is more than twice the constant term in the definition of $k$, and hence $v\ln(1+q/v)=\Omega(\Lambda\lambda/\log q)$. That gives (b).

For the second claim we may assume $q\le\lambda^2$. Then $P\le\lambda^{O(1)}$, we can take $\Lambda=\Omega(\log Q)$, and $v\ln(1+q/v)\le q$. ∎

**Corollary 5.** Part (c) holds. Further, let the verifier have fixed queries, and allow it randomness in its decision only. Let completeness be at least $\frac{1}{2}$, let $q,q_G\le\lambda^{O(1)}$ and $\ell=o(\lambda^3/\log^2\lambda)$, and let messages have $\lambda$ bits. Then for large $\lambda$, some forger with $2^{o(\lambda)}$ signatures and queries wins with probability at least $1/64$, however long the public key is.

The second claim is Theorem 1.2 of Chayet et al., in the plain game and without the conjecture.

*Proof.* For (c), assume $Q'>1$. In Theorem 2(ii) take $\eta=\delta=\frac{1}{4}$, $\gamma=\lambda/8$, $J=\lceil\log Q'/\log(300q^2)\rceil\ge 1$, and $k=\Theta(\lambda/\log q)$ such that $P^{2ck}\le 2^{\lambda/2}$. From $\lambda\ge c\log q$ we get $k\ge 2$ and $\lambda>56$. As $\Delta\le 300q^2$, we again have $N\le\min(Q,2^{\lambda/8})$. The forger's queries, divided by its probability of winning, would be at most $`128\cdot 2^{\lambda/4+\lambda/8+\lambda/2}<2^{\lambda}`$. So the theorem's condition on $Jk\gamma$ must fail, which is (c).

For the second claim, make the verifier deterministic by accepting whenever it would accept with probability at least $\frac{1}{4}$. Completeness stays at least $\frac{1}{4}$. In Theorem 2(i) take $\eta=\frac{1}{8}$, $\delta=\frac{1}{16}$, $\gamma=((\ell+16)\log^2\lambda)^{1/3}$ and $k=J=\lceil\gamma/\log\lambda\rceil+1$. The forger convinces the new verifier with probability at least $\frac{1}{16}$, and so the original with probability at least $\frac{1}{64}$. ∎

**Constant success.** Both (b) and (c) come from a forger that wins with very small probability, so they use the level's bound $T2^{-\lambda}$ where it is far below 1. Suppose we ask only that forgers with at most $Q$ signatures and $2^{\lambda}$ queries in all win with probability below $\frac{1}{4}$, and keep the other hypotheses, with a deterministic verifier. Then we use part (i) of each theorem with $\eta=\delta=\frac{1}{8}$, and $P^{ck}$ counts against the signatures. Splitting $\log Q'$ evenly between $P^{ck}$ and the range of times gives $v\ge c'\log^2Q'/\log^2q$ and, with fixed queries, $\ell\ge c'\lambda\log^2Q'/\log^2q-c$, for $Q'\ge q^c$. These are the same orders at $Q'=2^{\Omega(\lambda)}$, and weaker for fewer signatures.

## 3. Tools and a warm-up

### Few cells are old

Fix an integer $t\ge\max(1,q_G)$. The *base* $H^{\circ}$ is the trace of $\mathsf{Gen}$ and of $t$ runs. Its public part $\mathsf{Pub}^{\circ}$ is $pk$ with the records of those runs. A cell is *old* if it is in $H^{\circ}$ but in none of these records, so there are at most $d=q_G+qt\le 2qt$ old cells. For a later run $\rho$, let $W(\rho)$ be the list of old cells in $V(\rho)$.

Take a cell that one run in ten reads and one run in a thousand shows. It is likely to be old from about $t=10$ to about $t=1000$. On a logarithmic scale of time, the width of this window depends only on the ratio of the two rates. A run reads at most $q$ cells, so on average the $v$ cells that it shows have narrow windows, and a time drawn from a wide logarithmic range misses most of them.

**Lemma 6 (scale).** Let $\Lambda\ge 1$, and let $t_0\ge\max(1,q_G)$ be an integer. Draw an integer $t\in[t_0,\lceil t_0e^{\Lambda}\rceil]$ with probability proportional to $1/t$. Then in every world, $\mathbb{E}|W|\le v\ln(1+q/v)/\Lambda+1$.

*Proof.* Let a run show $x$ with probability $p_x$, and read it without showing it with probability $`p'_x`$. If $\mathsf{Gen}$ does not read $x$, then $x$ is old with probability $`(1-p_x)^t-(1-p_x-p'_x)^t`$. Multiplied by $1/t$ and summed over all $t\ge 1$, this gives $`\ln(1+p'_x/p_x)`$. The weights $1/t$ in our range sum to at least $\Lambda$, so $x$ contributes at most $`p_x\ln(1+p'_x/p_x)/\Lambda`$ to $\mathbb{E}|W|$.

The map $(p,p')\mapsto p\ln(1+p'/p)$ is concave, homogeneous and increasing. Since $\sum p_x\le v$ and $`\sum p'_x\le q`$, these contributions sum to at most $v\ln(1+q/v)/\Lambda$. Each of the at most $t$ cells of $\mathsf{Gen}$ contributes $p_x(1-p_x)^t\le 1/(t+1)$. ∎

### Inventing a past

When the forger signs with an invented key, it treats the real oracle as new randomness. That fails at cells that the real signer has read, since public data may depend on them. Barak and Mahmoody's remedy is to read, in advance, every cell that the signer is likely to have read (see the proof of their Claim 4.5). We write $`\mathrm{dom}\,Z`$ for the set of cells in $Z$.

**Fact 7 (fresh cells and closure).**

- **(i)** Let a decision tree read cells and randomness. Given the leaf that it reaches, the unread cells keep their product distribution. We call them *fresh*.
- **(ii)** Let $Z$ be a collection of traces, and $\mathcal{I}$ some public information. While some unread cell lies in $`\mathrm{dom}\,Z`$ with probability at least $\varepsilon_1$, given $\mathcal{I}$ and the values read so far, read it. This *closure* takes at most $`\mathbb{E}|\mathrm{dom}\,Z|/\varepsilon_1`$ steps on average, since each step finds a new cell of $`\mathrm{dom}\,Z`$ with probability at least $\varepsilon_1$. Other cells may be read in between, if each is chosen from $\mathcal{I}$, the values read so far and private randomness. Given all of these, $Z$ is distributed as if we had conditioned only on $\mathcal{I}$ and the values read.

A *history* $H$ is a trace of $\mathsf{Gen}$ with finitely many more cells and values, of positive probability. Think of it as an invented past. Let $U$ be a set of cells with values that agree with $H$, which will be the real values that the forger keeps. Let $Y$ be a further set of cells to be avoided. We put

```math
\beta(H,U,Y)=\Pr[\text{the run accepts and }V\cap(\mathrm{dom}\,H\cup Y)\subseteq U],
```

for a run that uses the key of $H$, takes its answers from $H$ and $U$ where it can, and finds all other cells fresh. On this event the verifier reads only kept cells and fresh ones. The forger can give real values to both kinds, so its goal is a history with large $\beta$.

Suppose that we watch some honest runs, and choose $U$ afterwards so that this event holds for many of them. That is hindsight, and need not mean that the event was likely. The next lemma says that hindsight is worth no more than the length of a description of $U$. If the description is short, then very probably one of those runs had a large $\beta$.

We describe $U$ by guessing it. Let $H^0$ be a leaf of a decision tree, holding a history and a number $n_T$. Let $`\rho_1,\ldots,\rho_{n_T}`$ be further runs, the *tests*, and let $H^i$ be $H^0$ with the traces of the first $i$ tests. A *decoder* knows $H^0$ but not the tests. It draws a random *word* step by step, reading $f$ as it goes. It then either stops, or outputs a set $Y$ and the set $U$ of cells that it read, whether or not they are in $H^0$.

A *true word* is a function of $H^{n_T}$ and $f$ on which the decoder does not stop. We write $\mathsf{code}$ for the probability, given $(H^0,f)$, that the decoder draws it. So $\ln(1/\mathsf{code})$ is the length of the description.

**Lemma 8 (chain rule).** Fix a decoder and a true word with $\mathsf{code}>0$, and let $U,Y$ be the output on that word. Let $E_i$ be the event that test $i$ accepts and $`V(\rho_i)\cap(\mathrm{dom}\,H^{i-1}\cup Y)\subseteq U`$, and put $\beta_i=\beta(H^{i-1},U,Y)$. Let $g\in(0,\frac{1}{2}]$ and $\xi>0$. Then, except with probability $\xi$,

```math
\sum_{i:E_i}\ln\frac{g}{\beta_i}\le gn_T\ln 4+\ln\frac{1}{\mathsf{code}}+\ln\frac{1}{\xi}.
```

*Proof.* Let the decoder draw its word first, and run the tests afterwards. For the drawn $U,Y$ put $`\Phi_i=g\,1[E_i]/\beta_i+1-g`$. (The first term is 0 if $\beta_i=0$, where $E_i$ is null, and $\Phi_i=1$ if the decoder stops.) By Fact 7(i), $`\Pr[E_i\mid H^{i-1},\text{word},f|_U]=\beta_i`$, so $\mathbb{E}\prod\Phi_i\le 1$.

Now keep only the part of this expectation in which the drawn word is the true one. It equals $\mathbb{E}[\mathsf{code}\prod\Phi_i]$, with $\Phi_i$ taken at the true output. By Markov's inequality, $\mathsf{code}\prod\Phi_i\le 1/\xi$ except with probability $\xi$. Take logarithms and use $1-g\ge 4^{-g}$. ∎

### When the forger can see or guess which cells are old

These tools already give the forger of Section 1, for schemes in which old cells can be recognized, and a weaker one for all schemes. The letters of this subsection are local to it.

Fix an integer $k$, and call a run *good* if it accepts and $|W|\le k$. Its *target* is $W$ if it is good, and the empty set otherwise. A *guessing rule* of rate $\nu$ makes no queries. For every $t$, it takes $\mathsf{Pub}^{\circ}$ and the record of a later run, and outputs a random subset of $V$ that equals the target with probability at least $\nu$, whatever the base and the run.

- If $W$ is a function of $\mathsf{Pub}^{\circ}$ and $\mathsf{rec}(\rho)$ for every $t$, we say that the scheme has *public membership*. Then there is a rule of rate 1.
- For $k\le v/2$, every scheme has a rule of rate $(k/(ev))^k$: keep each cell of $V$ with probability $p=k/v$, and use $p^k(1-p)^{v-k}\ge(p/e)^k$.

**Proposition 9 (the guessing forger).** Let $\eta,\delta\in(0,1]$ and $\Lambda\ge 1$. Let $k\ge(v\ln(1+q/v)/\Lambda+1)/\eta$ be an integer, and suppose that there is a guessing rule of rate $\nu$. Put

```math
R=\Big\lceil\frac{4(k+1)}{\eta}\ln\frac{2}{\delta}\Big\rceil,\qquad\xi=\frac{\delta}{12R},\qquad A=\frac{10^4(k+1)^3qv}{\eta^3\nu},\qquad\varepsilon'=\frac{\eta^3A^{-(k+1)}}{5000(k+1)^3},
```

```math
t_0=\Big\lceil\max\Big(q_G,\,\frac{5000(k+1)^4v}{\eta^3\nu}\ln\frac{1}{\xi}\Big)\Big\rceil,\qquad t_1=\lceil t_0e^{\Lambda}\rceil,\qquad K=\Big\lceil\frac{4}{\varepsilon'}\ln\frac{1}{\xi}\Big\rceil,\qquad N=2Rt_1.
```

If $|\mathcal{M}|\ge 2N/\varepsilon'$, then some forger with $N$ signatures and $Nv+36N(k+1)^2q^2/(\eta\xi^2)+RKq$ queries wins with probability at least $`\Pr[\alpha_{\omega}\ge\eta]-\delta`$.

Up to small factors, the forger needs $\max(q_G,1/\nu)e^{\Lambda}$ signatures and $A^{k+1}$ tries. The point of using a batch is that it makes the description short. Picking out one old cell among $d\approx qt$ costs $\log(qt)$ bits, which is far too much. Picking out an unordered set of about $k\nu t/v$ of them costs only about $\log A$ bits each, whatever $t$ is.

*Proof.* The forger makes $R$ executions of the following kind, each with new runs and new randomness, so that they are independent given the world. An execution uses nothing from the others, and we analyze it on its own. The others enter only through their messages, which are uniform and independent of all that it does. Note that $k\ge 2$, and put $a=\eta/(2k+2)$.

*What the forger keeps.* It draws $t$ as in Lemma 6, and asks for the signatures of the base and of a batch of $n=\lfloor a^2t/(36(k+1)v)\rfloor$ more runs. It applies the rule to each run of the batch, and forgets the batch except for the union $\Sigma$ of the outputs. We may think of each output as drawn in two steps. First the run is *marked* with probability exactly $\nu$, independently of everything else. A marked run outputs its target, and an unmarked run draws from what remains of the rule's distribution, which depends only on $H^{\circ}$ and the run's trace. The forger never sees the marks. Let $Z$ hold $H^{\circ}$, the traces of the batch, the marks and the outputs, so that $`|\mathrm{dom}\,Z|\le 3qt`$, and let $\mathcal{I}=(t,\mathsf{Pub}^{\circ},\Sigma)$.

The marked runs are the tests of Lemma 8, and $H^0$ is $Z$ without their traces and outputs. Let $s$ of the $n_T$ tests be good. Put $s_0=a\nu n/2$ and $m_0=s_0/(3k+3)$, and note that $s_0\ge 4\ln(1/\xi)$ by the choice of $t_0$. Call a test *isolated* if it shows no cell outside $H^{\circ}$ that another run of the batch reads. The forger bets on the event $\mathsf{Typ}$, determined by $Z$, that $s\ge s_0$, that $n_T\le 2\nu n$, and that at most $m_0$ tests are not isolated.

*The bet is fair.* Fix a world with $`\alpha_{\omega}\ge\eta`$. By Lemma 6, $\Pr[|W|>k]\le\eta k/(k+1)$, so a run is good with probability at least $2a$. Hence with probability at least $a$, the base has $\Pr[\text{good}\mid\omega,H^{\circ}]\ge a$. On such a base, $`s<s_0`$ has probability at most $e^{-s_0/4}\le\xi$, and $n_T>2\nu n$ has no more than that. A cell that runs read with probability $p$ is missed by the base and read by another run of the batch with probability at most $np(1-p)^t\le n/t$. So on average at most $\nu n\cdot vn/t\le am_0/6$ tests are not isolated. As $\xi\le a/6$, the event $\mathsf{Typ}$ has probability at least $a/2$ in this world, and it fails in all $R$ executions with probability at most $\delta/2$.

*The tries.* Let $U$ be the set of cells whose real values the forger uses, at first those of $\mathsf{Pub}^{\circ}$ and $\Sigma$. It makes $K$ tries. In each, it first adds to $U$ the closure for $Z$ and $\mathcal{I}$ at $\varepsilon_1=\xi a/(12(k+1)q)$, and gives up if the closures together reach $3qt/(\varepsilon_1\xi)$ steps. The forger does not know the real past, but a sample is as good. It draws $Z'$ from the distribution of $Z$ given $\mathcal{I}$, $`f|_U`$ and $\mathsf{Typ}$, and picks a uniform test $i$ of $Z'$. It executes a run on $`H^{\prime\,i-1}`$, querying the oracle at all other cells. The try *succeeds* if the run accepts and $`V\cap\mathrm{dom}\,H^{\prime\,i-1}\subseteq U`$. Then every cell of $V$ holds its real value, and the real verifier accepts. The cells queried join $U$ for the next try. At the end, the forger outputs a success whose message has not been signed.

The real oracle is fresh outside $`\mathrm{dom}\,Z\cup U`$, so we ask the run to avoid $Z$ altogether. Let $\beta'(H,U,Y)$ be the probability that the run in the definition of $\beta$ accepts, has $`V\cap\mathrm{dom}\,H\subseteq U`$, and *reads* no cell of $`Y\setminus\mathrm{dom}\,H`$. Lemma 8 holds for $\beta'$ and the matching events $E_i'$, by the same proof. Put $\varepsilon=a\eta A^{-(k+1)}/84$, and call a try *promising* if $`\beta'(H^{\prime\,i-1},U,\mathrm{dom}\,Z\setminus U)\ge\varepsilon`$ for at least $m_0$ values of $i$. Given $Z$, $Z'$, the signed messages and all that came before in the execution, a promising try succeeds on a new message with probability at least $\varepsilon m_0/(2\nu n)-N/|\mathcal{M}|\ge\varepsilon'/2$.

*Most tries are promising.* We show that, for each try, the probability that $\mathsf{Typ}$ holds and the try is reached but not promising is at most $2\xi$. Given $\mathsf{Typ}$ and the forger's state before the draw, $Z$ and $Z'$ are independent and identically distributed, by Fact 7(ii). So we may exchange them, and consider $\beta_i'=\beta'(H^{i-1},U,Y)$ for the real tests, with $`Y=\mathrm{dom}\,Z'\setminus U`$.

Let $`\varpi=\Pr[\mathsf{Typ}\mid\mathcal{I},f|_U]`$. By the closure, any one cell lies in $Y$ with probability at most $\varepsilon_1/\varpi$, given $Z$ and the state. Since $`\mathbb{E}[1_{\mathsf{Typ}}/\varpi]\le 1`$, the number of tests that read a cell of $Y$, counted only on $\mathsf{Typ}$, has mean at most $2\nu nq\varepsilon_1=\xi m_0$. Except with probability $\xi$ it is at most $m_0$. A good test that is isolated and avoids $Y$ satisfies $E_i'$, since its old cells are in $\Sigma$. So $E_i'$ holds for at least $s-2m_0$ tests.

In Lemma 8, put the forger's randomness in $H^0$ and take $g=a/4$. The word puts each old cell in a set independently, with odds $z=ks_0/(2qt)$, and the true word is the union of the tests' targets. The decoder adds the outputs of the unmarked runs to get $\Sigma$, runs the forger through its draw of $Z'$ in this try, and outputs $U$ and $Y$ (or empty sets, if the forger gives up). Since $e(1+1/z)\le A$,

```math
\ln(1/\mathsf{code})\le ks_0+ks\ln(1+1/z)\le ks\ln A.
```

If fewer than $m_0$ tests have $\beta_i'\ge\varepsilon$, then more than $s-3m_0\ge ks/(k+1)$ terms of the sum in Lemma 8 exceed $\ln(g/\varepsilon)$, and the others add up to at least $-m_0\ln(1/g)$. Except with probability $\xi$, this gives

```math
\frac{ks}{k+1}\ln\frac{g}{\varepsilon}<s_0\ln 4+ks\ln A+\frac{s_0}{4}+m_0\ln\frac{1}{g},
```

so that $`\ln(g/\varepsilon)<(k+1)\ln A+3+\ln(1/\eta)`$. That contradicts the choice of $\varepsilon$.

*Adding up.* In one execution, the closures reach their cap with probability at most $\xi$. By Markov's inequality, $\mathsf{Typ}$ holds and $K/2$ of the tries reached are not promising with probability at most $4\xi$. And $K/2$ promising tries all fail with probability at most $e^{-\varepsilon'K/4}\le\xi$. Over the $R$ executions these errors add up to $6R\xi=\delta/2$. ∎

The closure's threshold $\varepsilon_1$ can be far larger than $\varepsilon$ here. We never subtract the probability of meeting the real past from the probability of success, because avoiding it is part of the event that $\beta'$ measures.

**Corollary 9′.** Let completeness be perfect.

- **(i)** Let $q_G\le q$, fix $\delta>0$, and let $T$ bound the signatures and queries of a forger that wins with probability at least $1-\delta$, where $|\mathcal{M}|\ge T^2$. If $v\ge 8$ is fixed and $q$ grows, we can take $T=q^{\lceil\sqrt{v}\rceil+3+o(1)}$. If $v$ grows and $\sqrt{v}\log v=o(\log q)$, we can take $T=q^{(1+o(1))\sqrt{v}}$. For all large $v$ and all $q\ge v$, we can take $T=q^{0.47v^{2/3}}$, and under public membership $T=q^{O(\sqrt{v})}$.
- **(ii)** Let a scheme with public membership have level $\lambda$ for $Q$ signatures, with $|\mathcal{M}|\ge 2^{2\lambda}$ and $\log q=o(\lambda)$. Put $`Q^{*}=\min(Q,2^{\lambda})/((1+q_G)(q\lambda)^c)`$. Then $`v\log(1+q/v)\log(qv\lambda^3)\ge(1-o(1))\lambda\log Q^{*}`$ as $\lambda\to\infty$.

*Proof.* Take $\eta=1$ and $L=\ln(1+q/v)$. For (i), take $\Lambda=vL/(k-1)$, and $k=\lceil\sqrt{v}\rceil+1$ in every claim but the third. For fixed $v$, the signatures, the closures and the tries cost $q^{1+v/(k-1)+o(1)}$, $q^{3+v/(k-1)+o(1)}$ and $q^{k+2+o(1)}$. In the second claim we still have $A=q^{1+o(1)}$, and in the fourth $A=q^{O(1)}$.

For the third, take $k=\lceil\min(\sqrt{v},(3vL/(2\ln v))^{1/3})\rceil+1$. As $L\ge\ln 2$, we have $\ln(ev/k)\le(\frac{2}{3}+o(1))\ln v$. So $\Lambda$ and $k\ln(1/\nu)$ are both at most $(1+o(1))v^{2/3}(\frac{2}{3}L^2\ln v)^{1/3}+\sqrt{v}L$, and all other terms of $\ln T$ are $o(v^{2/3}\ln q)$. Since $L+\ln v\le\ln 2q$, we have $L^2\ln v\le\frac{4}{27}\ln^32q$, and $`(8/81)^{1/3}<0.47`$.

For (ii), assume $`Q^{*}>1`$, and take $\delta=\frac{1}{2}$, $`\Lambda=1+\ln Q^{*}`$ and the largest $k$ with $RKq\le 2^{\lambda}/8$. Then $k\ge(1-o(1))\lambda/\log(qv\lambda^3)$. If the condition on $k$ held, the forger would have at most $Q$ signatures and fewer than $2^{\lambda}/2$ queries in all, which contradicts the level. So $vL>(k-1)\Lambda$. ∎

Public membership holds for trees whose signatures carry their indices. More generally, say that a scheme has *tagged cells* if every cell carries a tag, honest parties read one cell per tag in each world, and the tags that $\mathsf{Gen}$ and a run read are functions of $pk$ and of $pk$ with the record. A cell of $V$ is then in $H^{\circ}$ exactly when its tag has been read before, so the tags tell the forger which cells are old.

If $\log(v\lambda)=o(\log q)$, part (ii) reads $`v\log^2q\ge(1-o(1))\lambda\log Q^{*}`$. The subset tree of Section 9 achieves the constant 4 in place of 1, and Theorem 13 of [the page on redraws](signature-redraw-floors.md) proves 2 against a stronger forger. At polynomial cost, that bound is part (a) of the main theorem there.

**Conjecture.** For schemes with tagged cells, part (a) of that theorem, which gives $v\log^2(q/v)\ge(2-o(1))\lambda\log Q$ when $q/v\to\infty$, holds in the plain game with the same constant.

Theorem 14 of [the page on unlinkable signing rates](../keys/unlinkable-signing-rates.md) comes close, and applies because tags show which run first read a cell. For one signer, in its main range of parameters, it reaches this constant with $\log^2q$ in place of $\log^2(q/v)$.

### Where the difficulty lies

All of the gap between $v^{2/3}$ and $\sqrt{v}$ comes from guessing. The runs whose guesses are right form a batch that is thinner by the factor $\nu\approx(k/v)^k$. Each kept cell then takes about $k\log v$ more bits to describe, so the number of tries grows from $q^{O(k)}$ to $q^{O(k)}v^{O(k^2)}$. That is harmless while $\sqrt{v}\log v=O(\log q)$. At polynomial cost, where $\log v$ and $\log q$ have the same order, $v/k$ must balance $k^2$ rather than $k$. To reach $\sqrt{v}$ there, we must bring $k^2$ back down to $k$.

## 4. The experiment

### Why the forger needs clusters and decoys

Rather than guess which cells are old, our forger samples the answer along with its invented past. The sample need not be right, since it has the same joint distribution with the public data as the truth does. We can therefore analyze an imaginary experiment in which honest runs *leak* their old cells, as *advice*.

There is a price. The sample depends on the whole batch, so the forger can no longer treat the batch's cells as fresh. Those that it does not keep in $U$ go in the set $Y$, which the forgery must avoid. There are only $O(qt)$ such cells, so that is easy if each is unlikely to be shown. But a cell that the kept values give away will turn up in a forgery that reuses them. Such a cell must be in $U$ even if it is not old.

Finding these cells takes care. The advice may spell out a secret key, and the real oracle will not agree with an invented past at the cells to which an invented key leads. So the forger cannot take a closure given the advice, as it did given $\Sigma$. It must read its set $U$ of real values first, guided by public data alone.

What it can afford is to go through every small set $C$ of cells in each record, and read the cells that tend to be shown together with $C$. We say that $C$ *names* them. If runs leak their old cells in small sets, or *clusters*, then the forger has already read what each cluster names, whichever clusters it later samples. Large clusters name more. But single cells are cheaper to describe, since saying which two cells of a large batch belong together can cost about $\log t$ bits.

A small case shows how to have both. Suppose that each run shows two old cells $x_1,x_2$, and then the cell $y=x_1\oplus x_2$. Pool the old cells of a large batch. If nobody can tell which pairs belong together, then $y$ is one of very many unlikely candidates, and a forgery will rarely meet it. If a common prefix gives the pairs away, then a forgery that reuses $x_1$ will also show $x_2$ and $y$, so the forger needs $y$ in $U$. But in that case merging $x_1$ and $x_2$ into one cluster adds almost nothing to the description, and the merged cluster names $y$.

So we merge clusters only where earlier batches show that the merge is predictable. To keep groupings from being worked out by elimination from the pool as a whole, we mix in *decoys*, which leak random clusters. Whatever one run leaks might then have come from several decoys.

The pooled clusters, with the values that they name, make up a *view* of the batch, which plays the part of $\Sigma$. We need three things of it:

1. Its set $U$ can be read before any advice is drawn (F1 below).
2. Few runs show a cell that is likely, given the view, and lies outside $U$ (Lemma 16).
3. It has a short description (Section 6).

Naming and merging change the view, and so change what is likely. We therefore proceed in stages. Where the second requirement fails for a run, the next stage will usually put another of its cells in $U$ or merge two of its clusters. A run has only so many cells and clusters, so this is rare at a stage drawn at random from many.

### Setting

One experiment serves both theorems. It has a cap $\kappa$ on the number of cells that a run leaks, a number $\kappa_0$ of *token* stages, and a notion of a *good* run. Being good is a function of $H^{\circ}$ and the run's trace, and implies that the run accepts.

- *Case 1*, for Theorem 1, has $\kappa=k$ and $\kappa_0=0$. A run is good if it accepts and $|W|\le k$, so it can leak all of $W$ from the start.
- *Case 2*, for Theorem 2, has $\kappa=\kappa_0=2k$, and Section 8 defines good runs. Here $W$ may be too long to leak. So a run starts by leaking nothing, and each token stage adds one of its old cells that is not yet public or named, if there is one.

In both cases, the old cells that a run comes to leak in this way are its *tokens*. A reader who wants only Theorem 1 can skip the token stages.

Fix $t$ and a set $\mathcal{W}$ of worlds of positive measure. (Section 7 varies $\mathcal{W}$ to aim the forger at worlds where it has not yet won.) We write $`\Pr^{*}`$ and $`\mathbb{E}^{*}`$ for probability and expectation given $\omega\in\mathcal{W}$. Probabilities and expectations stated in words are conditioned in this way within Lemmas 11 to 20. Those in Section 7 are not, and neither is $\Pr$. Conditioned steps use only the independence of runs given $\omega$, and the rules below, with (F1), (F2), (2) and (3), hold in every world.

The numerical parameters, such as $n,n',S_1,D$ and $\varepsilon_4$, are fixed in Sections 5 to 7, where $\zeta$ is the unit of error and $g,z,\xi,\varepsilon,\varepsilon_1$ get new values. We put $S=(\kappa_0+1)S_1$.

### Clusters and batches

A *cluster* is a nonempty set of at most $\kappa$ cells, and we fix an order on clusters. A *family* $\tau$ is a set of disjoint clusters of total size at most $\kappa$, with union $\bigcup\tau$. A list of at most $v$ cells holds at most $G=(v\kappa+1)^{\kappa}$ families.

Runs after the base leak families inside their lists $W$, and a run that is not good leaks nothing. There are two *types* of run. A *full* run leaks its *state*, a family that we define below. A *decoy* labels each cell of $W$ independently with probability $1/v$, using a uniform label in $[\kappa]$. It leaks its *scatter*: the nonempty classes of equally labeled cells if at most $\kappa$ cells are labeled, and otherwise nothing. Every family is a possible outcome: for every good run and every family $\tau$ inside its $W$, empty or not,

```math
\Pr[\text{scatter}=\tau]\ge\frac{1}{4}(v\kappa)^{-|\bigcup\tau|}.\qquad(1)
```

A *batch* has $\mathrm{Poisson}(n)$ full runs and $\mathrm{Poisson}(n)$ decoys. With Poisson counts, a batch seen from one of its runs looks like a whole batch plus a new run. This is the Mecke formula for Poisson processes.

**Fact 10 (Mecke).** Condition on $\omega$ and the past. Let $X$ be a batch and $\Psi\ge 0$. Summing over ordered tuples of distinct runs of one type,

```math
\mathbb{E}\sum\Psi(X\setminus\{\rho^1,\ldots,\rho^j\},\rho^1,\ldots,\rho^j)=n^j\,\mathbb{E}\,\Psi(X,\ j\text{ new runs}).
```

For runs of either type, the factor is $(2n)^j$.

### Stages and naming

Three things grow from stage to stage. The public data $`\mathsf{Pub}_s`$ is what the forger sees, and the advice $`\mathsf{Adv}_s`$ is what it must sample. Together they are the *context* $`\mathsf{Ctx}_s=(\mathsf{Pub}_s,\mathsf{Adv}_s)`$. The third is the set $L_s(C)$ of cells that $C$ has named so far, for each cluster $C$ and for $C=\emptyset$. We start from $`\mathsf{Pub}_0=\mathsf{Pub}^{\circ}`$, $`\mathsf{Adv}_0=\emptyset`$ and $L_0(C)=C$. For $s\ge 0$, *stage* $s+1$ has four steps.

1. Draw a batch $`X_{s+1}`$. Then draw a *tail* of runs that leak nothing, whose number is uniform in $`\{0,\ldots,n'-1\}`$.
2. Form $`\mathsf{Pub}_{s+1}`$ by adding the counts and types, and the *extended record* $`\mathsf{ext}_s(\rho)`$ of each run of the batch and the tail. This is its record, together with $f$ on $L_s(C)$ for every $C\subseteq V(\rho)$ with $|C|\le\kappa$.
3. Form $`\mathsf{Adv}_{s+1}`$ by adding an entry for each run of $`X_{s+1}`$. The entry is "not good", or else $W$ for a full run and the scatter for a decoy. Given the record it takes at most $e^h$ values, where $h=v+\kappa\ln(v\kappa+1)+1$.
4. Form $`L_{s+1}(C)`$ by adding to $L_s(C)$ every cell that a subset of $C$ names at stage $s+1$.

Here $y$ is *named by* $C$ at stage $s+1$ if, for a new run $\rho$,

```math
\Pr^{*}[y\in V(\rho)\mid C\subseteq V(\rho),\ \mathsf{Pub}_{s+1},\ f|_{L_s(C)}]\ge\varepsilon_4,
```

with the lower threshold $\varepsilon_4/n$ if $C=\emptyset$. Naming ignores the advice, and the tail is what lets it do so. The advice has limited entropy, so after a long public tail of random length it says almost nothing more about the next extended record (Lemma 14).

For a collection $\tau$ of clusters, let $U_s(\tau)$ be the union of the cells of $`\mathsf{Pub}_s`$, the set $L_s(\emptyset)$, and the sets $L_s(C)$ for $C\in\tau$. The first requirement now holds by construction.

**(F1)** The set $L_s(C)$ grows with $s$ and with $C$. It is determined by $`\mathsf{Pub}_s`$ and by $f$ on $`L_{s-1}(C)`$, so a decision tree reads it *without advice*. Since a run shows at most $v$ cells, $|L_s(\emptyset)|\le svn/\varepsilon_4$ and $|L_s(C)\setminus L_s(\emptyset)|\le\kappa+s2^{\kappa}v/\varepsilon_4$.

### The schedule

The token stages and the last stage come at random times. The stages are divided into *epochs* $j=1,\ldots,\kappa_0+1$, whose lengths are independent and uniform in $[S_1]$. Let $s_j+1$ be the sum of the first $j$ lengths. The stages $s_j+1$ with $j\le\kappa_0$ are the token stages, and all others are *link* stages. The last stage is $`s^{*}=s_{\kappa_0+1}<S`$. In case 1 there is a single epoch, so the schedule is just a random time to stop.

The schedule is a public parameter, independent of everything else, and the objects of stage $s$ depend only on those $s_j$ that are less than $s$. It is held fixed in the weights below and in Lemmas 12 to 14, 17 and 19. The other lemmas average over it.

### Views and states

It remains to say what a full run leaks. We define its state $\tau_s$ and the view together, by induction on $s$. For a good full run, $\tau_0$ consists of the singletons of $W$ in case 1, and is empty in case 2.

The experiment $`\mathsf{Exp}_s`$ consists of stages $1,\ldots,s$ and then one more batch $X$, whose full runs leak $\tau_s$. Its *view* $\mathcal{V}$ consists of $`\mathsf{Ctx}_s`$, the list of all clusters leaked by $X$ in uniform order, and $f$ on $U=U_s(\text{list})$. The view omits the types, and does not say which clusters share a run.

Three *weights* measure what the view predicts. Call a good run of $X$, of either type, a *printer of* $y$ if it shows $y$. For a cell $y$ and two *places* (positions) $a\ne a'$ in the list, put

```math
w_y=\mathbb{E}^{*}[\text{number of printers of }y\mid\mathcal{V}],\qquad\mathrm{lk}(a,a')=\Pr^{*}[\text{one run leaks both}\mid\mathcal{V}].
```

So $w_y$ says how likely a cell is, and $\mathrm{lk}$ how plainly two clusters belong together. The third weight, $\mathrm{lk}(a,a'|y)$, is the expected number of printers of $y$ that leak both, given $\mathcal{V}$, divided by $w_y$ (it is 0 if $w_y=0$). The weights depend on the list only as a multiset. A run leaks at most $\kappa$ clusters and each place comes from one run, so

```math
\sum_{a'}\mathrm{lk}(a,a')<\kappa,\qquad\sum_{\{a,a'\}}\mathrm{lk}(a,a'|y)<\kappa^2/2,\qquad w_y\,\mathrm{lk}(a,a'|y)\le\mathrm{lk}(a,a').\qquad(2)
```

To update a state, we ask how its clusters would look among those of an earlier batch. For a family $\tau$, let $`\mathcal{V}_s(\tau)`$ be the view formed from $`X_{s+1}`$, leaking as at stage $s$, with the clusters of $\tau$ added. A run with list $W$ and state $\tau=\tau_s$ moves to $`\tau_{s+1}`$ by the rule for stage $s+1$, with all weights taken in $`\mathcal{V}_s(\tau)`$.

- *Link stage.* If some pair of clusters in $\tau$ has $\mathrm{lk}\ge 1/D$, merge the first such pair. This is a *link*.
- *Token stage.* If $`W\nsubseteq U_{s+1}(\tau)`$, let $y$ be the first cell of $W$ outside that set. If some pair $C,C'$ in $\tau$ has $\mathrm{lk}(C,C'|y)\ge 1/(2\kappa^2)$, replace the first such pair by $`C\cup C'\cup\{y\}`$, which is a *triple*. Otherwise add the cluster $`\{y\}`$, which is a *single*.

Finally, the forger needs to know that forming the view has left the rest of the oracle fresh. Let $Z$ hold $H^{\circ}$ and the traces, types and scatter randomness of all later runs, up to and including the batch $X$ of $`\mathsf{Exp}_s`$.

**(F2)** Every cluster of $\tau_s$ lies in a cluster of $`\tau_{s+1}`$, so $U_s(\tau_s)$ grows with $s$. Within an epoch, a state undergoes fewer than $\kappa$ links. The step from $\tau_s$ uses only $W$, the values of $f$ on $U_s(\tau_s)$, and $`\mathsf{Ctx}_{s+1}`$, which determines the leaks of $`X_{s+1}`$ and the values that they need.

So consider the decision tree that reads $Z$, the cells of $`\mathsf{Pub}_s`$ and $L_s(\emptyset)$, and then, for each run of $X$, what its steps use and the sets $L_s$ of its clusters. It reads $`\mathrm{dom}\,Z\cup U`$, and together with the order of the list it determines $\mathcal{V}$. Under the unconditioned distribution $\Pr$, all other cells are therefore fresh.

This is why a decoy leaks a scatter rather than part of its state. Drawing a scatter reads nothing, whereas part of a state would depend on cells outside $U$.

## 5. Likely cells are named or link two clusters

This section proves the second requirement, that few runs show a cell that the view makes likely and that lies outside $U$. If the view makes a cell $y$ likely, then some set of its clusters, perhaps the empty one, looks like the leak of a printer of $y$. Take a full run that shows $y$. If the set includes two of this run's own clusters, then the view has given away that they belong together, which calls for a link. Otherwise it includes at most one. We will see that $y$ is then usually on a short list of candidates, and that the next stage usually names it.

Each lemma below keeps the hypotheses of those before it. The thresholds $\varepsilon_2$ and $\varepsilon_3$ are set in Lemma 15, and $b$ in Lemma 11.

### Two explanations of a family

We compare two ways for a family $\tau$ to get into the view: one printer of $y$ leaks it, or decoys leak it between them. We weigh them at *times* $s$ and $s+$, just before and just after seeing the leaks of the batch $`X_{s+1}`$.

Let $`\mathcal{F}_s(\tau)`$ be $`\mathsf{Ctx}_s`$ together with $f$ on $U_s(\tau)$. Let $`\mathcal{F}_{s+}(\tau)`$ add the clusters that $`X_{s+1}`$ leaks as at stage $s$, and $f$ on their sets $L_s$. These clusters are given as a multiset of *groups*, one for each run that leaks anything, labeled with the run's type. Then $`\mathcal{F}_s\subseteq\mathcal{F}_{s+}\subseteq\mathcal{F}_{s+1}`$.

Let $\mathcal{A}(\tau,y)$ be the event that a new run is good, has $\bigcup\tau\subseteq W$ and shows $y$. A run satisfies at most $vG$ of these events. At each time $u$, put

```math
\mathsf{One}_u=n\Pr^{*}[\mathcal{A}(\tau,y)\mid\mathcal{F}_u(\tau)],\qquad\mathsf{Apart}_u=\sum_{\Pi}n^{|\Pi|}\Pr^{*}[\text{new decoy }i\text{ leaks }\Pi_i\text{ for each }i\mid\mathcal{F}_u(\tau)].
```

Here $\Pi$ ranges over the partitions of $\tau$ into parts $\Pi_i$, the decoys share the world and the base, and $`\mathsf{Apart}_u=1`$ if $\tau=\emptyset$. Both quantities are martingales in $u$. Let $`r_u(\tau,y)=\mathsf{One}_u/\mathsf{Apart}_u`$, or 0 if $`\mathsf{One}_u=0`$. A single decoy can leak all of $\tau$, so (1) gives $r_u\le\bar{r}=\max(4(v\kappa)^{\kappa},n)$.

We will bound the weights $w_y$ through $`r_{s+}`$ (Lemma 12), but we can bound the number of candidates $y$ only through $r_s$, which has not seen the batch (Lemma 13). So we need to compare the two. Call $s$ a *jump* of $(\tau,y)$ if $`r_{s+}\ge\varepsilon_3`$ and $`r_{s+}>e^{2b}r_s`$. When $\mathcal{A}$ is true, the evidence rarely turns sharply against it. So the ratio rarely falls far, and being bounded, it cannot jump often.

**Lemma 11 (few jumps).** Let $e^b=32S_1^2v^2G/\zeta$ and $S_1\ge 8\kappa v(2+\ln(\bar{r}/\varepsilon_3))/\zeta$. Fix an epoch $j$. Let $\rho$ be a new run, and let $\tau$ be its state $`\tau_{s_j}`$ or its scatter. Then the expected number of $y\in V(\rho)$ such that $\rho$ is good and $s_j$ is a jump of $(\tau,y)$ is at most $\zeta/4$.

*Proof.* Fix the earlier epochs, and imagine that epoch $j$ continues for $S_1$ link stages. Then $s_j$ is a uniform point on this path. For times $`u<u'`$, the martingale property gives

```math
\Pr^{*}[\mathcal{A},\ r_{u'}<e^{-b}r_u\mid\mathcal{F}_u]=\frac{1}{n}\mathbb{E}^{*}[\mathsf{One}_{u'};\ \mathsf{One}_{u'}<e^{-b}r_u\mathsf{Apart}_{u'}\mid\mathcal{F}_u]\le e^{-b}\Pr^{*}[\mathcal{A}\mid\mathcal{F}_u],
```

where a semicolon restricts an expectation to an event. Sum over the fewer than $4S_1^2$ pairs of times, and over $(\tau,y)$. Except with probability $\zeta/(8v)$, a good run has no such fall for any family in $W$ and any $y\in V$. The exception contributes at most $\zeta/8$.

Without a fall, consecutive jumps $`s<s'`$ of one pair $(\tau,y)$ have $`r_{s'+}>e^{2b}r_{s'}\ge e^br_{s+}`$. The values after jumps lie in $[\varepsilon_3,\bar{r}]$, and $b\ge 1$, so there are at most $1+\ln(\bar{r}/\varepsilon_3)$ jumps. Along the path $\tau$ takes at most $\kappa$ values, and there are at most $v$ cells $y$. By the choice of $S_1$, these jumps contribute at most $\zeta/8$ more. ∎

The next lemma is Bayes' rule. Decoys always offer a rival explanation, so the view can credit a set of places to a printer only as far as the ratio allows.

**Lemma 12 (the ratio bounds the posterior).** In $`\mathsf{Exp}_s`$, fix a view $\mathcal{V}$, a set of places that carries a family $\tau$, a cell $y$, a type, and a division $\mathcal{G}$ of the other places into typed groups. Consider the event that the view is $\mathcal{V}$ and the other places are grouped as $\mathcal{G}$. Let $I_1$ be the expected number, on this event, of printers of $y$ of the given type that leak exactly the chosen places. Let $I_2$ be the probability that the event occurs and the chosen places are leaked by decoys that leak nothing else. Then

```math
I_1\le r_{s+}(\tau,y)\,I_2\qquad\text{and}\qquad\sum_{\mathcal{G}}I_2\le\Pr^{*}[\mathcal{V}],
```

where the ratio is taken at the value of $`\mathcal{F}_{s+}(\tau)`$ that $(\mathcal{V},\mathcal{G})$ gives.

*Proof.* Let $p$ be the probability of that value, whose cells are those of $U$, times the probability that a uniform order puts given groups at their places. The clusters of one run are distinct, so the number of such orders is the product of the factorials of the multiplicities of equal typed groups in $\mathcal{G}$. Thus $p$ is the same whichever added runs carry $\tau$.

Fact 10 with one added run, which must satisfy $\mathcal{A}(\tau,y)$, gives $`I_1\le p\,\mathsf{One}_{s+}`$. For each $\Pi$, at most one ordered tuple of decoys has its run $i$ at the places of $\Pi_i$ for every $i$, so Fact 10 also gives $`I_2=p\,\mathsf{Apart}_{s+}`$. Finally, different pairs $(\Pi,\mathcal{G})$ are disjoint ways for the view to be $\mathcal{V}$. ∎

### Short lists get named

We now collect the cells to which a cluster points, with help from the batch. Fix a stage $s$, and let $C$ be a cluster or the empty set. Let $\mathrm{wt}(C,y)$ be the sum of $r_s(\tau,y)$ over the families $\tau$ made of $C$, if it is nonempty, and of clusters that $`X_{s+1}`$ leaks, counted with multiplicity. Put $`\mathsf{List}(C)=\{y:\mathrm{wt}(C,y)\ge\varepsilon_2\}`$. This list is determined by $`\mathsf{Ctx}_{s+1}`$, $C$ and $f$ on $L_s(C)$. It is *short* if it has at most $\bar{L}=2(8v\kappa)^{\kappa}\kappa vG/(\zeta\varepsilon_2)$ cells, or at most $n\bar{L}$ when $C=\emptyset$.

There are very many families in this sum. But the more often the batch supplies a family, the more often decoys could, and the smaller its ratio is. The two effects cancel.

**Lemma 13 (lists are short).** Except with probability $\zeta$, if a new run $\rho$ is good, then $\mathsf{List}(C)$ is short for $C=\emptyset$ and for all clusters $C\subseteq W(\rho)$.

*Proof.* Fix $\tau\ni C$ and a partition $\Pi'$ of $`\tau\setminus\{C\}`$. On the event that $\rho$ is good and $C\subseteq W(\rho)$, count the ways to find the parts of $\Pi'$ in the leaks of distinct runs of $`X_{s+1}`$. A run that leaks a part is good and holds it in its $W$. So by Fact 10, given $`\mathcal{F}_s(\tau)`$, the expected count is at most $(2n)^{|\Pi'|}$ times the probability that $|\Pi'|+1$ new runs are good and hold the parts and $C$. By (1), this is at most $(8v\kappa)^{\kappa}/n$ times the term of $`\mathsf{Apart}_s`$ for the partition $`\Pi'\cup\{\{C\}\}`$.

Summing over $\Pi'$ cancels the denominator of $r_s$. So, with $C$ ranging on the left over the clusters in $W(\rho)$,

```math
\mathbb{E}^{*}\Big[\sum_{C,y}\mathrm{wt}(C,y);\ \rho\text{ good}\Big]\le\frac{(8v\kappa)^{\kappa}}{n}\sum_{\tau,\,C\in\tau,\,y}\mathbb{E}^{*}\mathsf{One}_s\le(8v\kappa)^{\kappa}\kappa vG.
```

For $C=\emptyset$ the factors $1/n$ and $\kappa$ drop out. Apply Markov's inequality to each of the two sums. ∎

Lists depend on the advice, whereas naming does not. The tail closes this gap.

**Lemma 14 (advice names nothing new).** Let $\varepsilon_4=\zeta/(\bar{L}(v+1)^{\kappa})$ and $n'\ge nSh/\zeta^2$. Let $`s<S`$, and let $\rho$ be a new run. Except with probability $2\zeta$, every $C\subseteq V(\rho)$ with $|C|\le\kappa$ and a short list has $`V(\rho)\cap\mathsf{List}(C)\subseteq L_{s+1}(C)`$.

*Proof.* The bad event is determined by $`\mathsf{Ctx}_{s+1}`$ and $`\mathsf{ext}_s(\rho)`$. Regard $\rho$ as the next run of the tail. Given the public data before the tail, $`\mathsf{Adv}_{s+1}`$ has at most $2nSh$ nats of entropy. By the chain rule, this bounds the sum of what successive runs of the tail reveal about it. As the tail's length is uniform, the mutual information of $`\mathsf{Adv}_{s+1}`$ and $`\mathsf{ext}_s(\rho)`$, given $`\mathsf{Pub}_{s+1}`$, is at most $2nSh/n'\le 2\zeta^2$.

By Pinsker's inequality we may therefore, at a cost of $\zeta$, redraw the advice given $`\mathsf{Pub}_{s+1}`$, independently of $(\omega,\rho)$. (A ratio whose condition is now null is 0.) Fix $C$, and condition on the context, on $C\subseteq V$ and on $`f|_{L_s(C)}`$. Then the list is fixed, and a cell that $C$ does not name lies in $V$ with probability below the threshold for naming. So a short list holds such a cell of $V$ with probability at most $\bar{L}\varepsilon_4$. Since $`\sum_C\Pr^{*}[C\subseteq V]\le(v+1)^{\kappa}`$, this costs another $\zeta$. ∎

### Putting it together

A cell counts as likely if its weight is at least $\theta$.

**Lemma 15 (named or linked).** Let $e^{-n/2}\le\zeta$, and put

```math
\bar{n}=\kappa(4n+1),\qquad\varepsilon_3=\frac{\theta}{8(\bar{n}+1)^{\kappa}},\qquad\varepsilon_2=\frac{e^{-2b}\theta}{8\kappa+8}.
```

For each epoch $j$, the following holds at $s=s_j$ except with probability $6\zeta$. If a new full run $\rho$ is good, then every $y\in V(\rho)$ with $w_y\ge\theta$ in $`\mathcal{V}_s(\tau_s)`$ either lies in $`U_{s+1}(\tau_s)`$, or has $\mathrm{lk}(C,C'|y)\ge 1/(2\kappa^2)$ for some pair $C,C'$ in $\tau_s$.

*Proof.* By Fact 10, $`\mathcal{V}=\mathcal{V}_s(\tau_s)`$ is the view of $`\mathsf{Exp}_s`$ as seen from a full run. Except with probability $\zeta$, it has at most $\bar{n}$ places. Write $`w_y=\sum I_1/\Pr^{*}[\mathcal{V}]`$, summing over the types, sets of places and groupings of Lemma 12. We discard three kinds of term, allowing $w_y/4$ for each.

- *Terms with $`r_{s+}<\varepsilon_3`$.* By Lemma 12, these sum to at most $2\varepsilon_3(\bar{n}+1)^{\kappa}=\theta/4$.
- *Terms with a jump.* Their sum is a function of $\mathcal{V}$. By Fact 10 and Lemma 11, its total over all $y$ has mean at most $2n\cdot\zeta/4$. So the cells for which it reaches $w_y/4$ have at most $2n\zeta$ printers in all, on average, and $\rho$ is one of these with probability at most $2\zeta$.
- *Terms with two or more places of $\rho$.* If no pair in $\tau_s$ reaches $1/(2\kappa^2)$, these sum to less than $w_y/4$.

The remaining terms sum to at least $\theta/4$, and by Lemma 12 each set of places contributes at most $2e^{2b}r_s(\tau,y)$ to them. Each set has at most one place of $\rho$, which leaves at most $\kappa+1$ cases. Hence $y\in\mathsf{List}(C)$ for $C=\emptyset$ or for some $C\in\tau_s$. Lemmas 13 and 14 then put $y$ in $`L_{s+1}(C)`$, except with probability $3\zeta$. ∎

Either outcome is progress for the run, and a run can make only so much progress. So at a random last stage, few runs have a likely cell outside $U$.

**Lemma 16 (the last batch).** Let $\theta\le\theta_0$ and $D=2\kappa^2/\theta_0$. In the batch $X$ of $`\mathsf{Exp}_{s^{*}}`$, the expected number of good full runs that show a cell $y\notin U$ with $w_y\ge\theta_0$ is at most $7\zeta n$.

*Proof.* See the batch from such a run, and imagine completing stage $`s^{*}+1`$ as a link stage. Unless Lemma 15 fails, there are two possibilities. If $`y\in U_{s^{*}+1}(\tau_{s^{*}+1})`$, then $V\cap U_s(\tau_s)$ grows at $`s=s^{*}`$. Otherwise some pair has $\mathrm{lk}\ge 1/D$ by (2), so there is a link. Along the last epoch, continued for $S_1$ stages, these things happen at most $v+\kappa\le\zeta S_1$ times. ∎

## 6. A short code and a useful view

We turn to the third requirement, a short description of the view. The cells of its clusters are cheap to describe, as in Proposition 9. The danger lies in the merges, since pointing to an arbitrary partner costs about $\log t$ bits. But a link needs a weight of at least $1/D$, and by (2) a cluster has fewer than $\kappa D$ such partners in any one view.

The decoder cannot form the view in which a run's merge was decided, because it does not know which clusters belong to that run. So we let the tests be only a fraction $1/M$ of the batch. The decoder takes the earlier batch, removes one of $M$ parts, and puts all the tests' clusters in its place. By symmetry, a merge that a test really makes will rarely be missing from all $M$ of these hybrids.

### The decoder

In $`\mathsf{Exp}_{s^{*}}`$, mark each full run of the last batch $X$ as a test with probability $1/M$, and put each full run of each earlier batch in one of $M$ parts, uniformly and independently. Both steps belong to the analysis only. There are $n_T$ tests, in uniform order, of which $n_G$ are good, and $n_T$ has mean $n_0=n/M$. Let $H^0$ hold $Z$ without the tests, the values on the cells of $`\mathsf{Pub}_{s^{*}}`$, the parts and $n_T$. It determines $`\mathsf{Ctx}_{s^{*}}`$.

The decoder first guesses the tests' tokens. A token is born at stage 0 in case 1, and at a token stage in case 2. For each such stage and each old cell, the decoder draws a number of tokens, which is $i$ with probability $z^i/(1+z)^{i+1}$. Let $`n_{\mathrm{tok}}`$ be their total.

It then replays the stages, keeping *blocks* of tokens as its guess at the tests' clusters. In case 1 each token starts as a block, and in case 2 there are no blocks at first. At stage $`s+1\le s^{*}`$ it reads $f$ on $U_s(\text{blocks})$. It forms $M$ *hybrid* views at stage $s$, each from $`X_{s+1}`$ with one part replaced by the blocks.

- *Link stage.* A pair of blocks is *listed* if it has $\mathrm{lk}\ge 1/D$ in some hybrid. The decoder merges each pair independently, with odds $z_1=1/(SM\kappa D)$ if it is listed and $`z_2=1/(S(n_{\mathrm{tok}}+1)^2)`$ if not.
- *Token stage.* A pair of older blocks is listed for a new token $x$ if it has $\mathrm{lk}(\cdot,\cdot|x)\ge 1/(2\kappa^2)$ in some hybrid. Each new token becomes a single, joins a uniform listed pair, or joins a uniform pair, with probability $\frac{1}{3}$ each.

The decoder stops if it uses a block twice in a stage, makes a block that is not a cluster, or has no pair to pick. At the end it adds the leaks of the other runs of $X$, and reads $U$. Since blocks only merge, it has read nothing outside $U$.

The true word follows the good tests, hands out copies of a cell in the order of the tests, and chooses "listed" whenever it can. It yields the multiset of clusters in $\mathcal{V}$, and has $`n_{\mathrm{tok}}\le\kappa n_G`$. If it makes $`n_{\mathrm{un}}`$ unlisted links and triples, then

```math
\ln\frac{1}{\mathsf{code}}\le\kappa zd+n_{\mathrm{tok}}\Xi+1+n_{\mathrm{un}}\ln\Big(1+\frac{1}{z_2}\Big),\qquad(3)
```

where the cost per token is $\Xi=\ln(1+1/z)+\ln(1+1/z_1)+\ln(3M\kappa^4)+1$. Indeed, drawing the tokens costs at most $`\kappa zd+n_{\mathrm{tok}}\ln(1+1/z)`$, and there are at most $`n_{\mathrm{tok}}`$ links. By (2), a token has fewer than $M\kappa^4$ listed pairs, and a block has fewer than $M\kappa D$ listed partners. The pairs left unmerged cost at most the sum of their odds, which is at most $`n_{\mathrm{tok}}+1`$.

Unlisted merges are the expensive ones, and the symmetry of the parts makes them rare.

**Lemma 17 (merges are listed).** $`\mathbb{E}^{*}n_{\mathrm{un}}\le n_0(S\kappa^2+v\kappa^3)/(2M)`$.

*Proof.* See $X$ from a test $\rho$, and let the other tests form a part $X^{(0)}$. Fix $\omega$, everything up to stage $s$, the run $\rho$ and the decoys of $`X_{s+1}`$. Fix also a pair in $\tau_s$ and, at a token stage, a cell $y\in W$. Then $X^{(0)}$ and the parts $X^{(1)},\ldots,X^{(M)}$ of $`X_{s+1}`$ are independent and identically distributed.

For $0\le i\le M$, form a view from $\tau_s$, the decoys and all parts but $X^{(i)}$. For $i=0$ this is $`\mathcal{V}_s(\tau_s)`$, the view that decides the merge, and otherwise it is a hybrid. An unlisted merge means that the pair reaches its threshold for $i=0$ only, which by symmetry has probability at most $1/(M+1)$. Sum over stages, pairs and $y$. ∎

### Useful views

Call a view *useful* if, for every set $Y$ of at most $4qt$ cells, some history $H$ with the real $pk$ has $\beta(H,U,Y)\ge\varepsilon$. This is what the forger needs, and it is determined by $pk$ and $`f|_U`$. We show that the view is usually useful when good runs are common, so let $\mathsf{Rich}$ be the event that $\Pr[\text{a run is good}\mid\omega,H^{\circ}]\ge g$.

A test helps only if all its old cells are kept. Call a good full run *open* if $`W\subseteq U_{s^{*}}(\tau_{s^{*}})`$. In case 1 all of them are, and in case 2 Lemma 20 will give the following.

**(F3)** A new full run is good and not open with $`\Pr^{*}`$ at most $(6\kappa+1)\zeta$.

Finally, put $n_w=(S+1)(2n+n')$, which bounds the expected number of runs after the base.

**Lemma 18 (useful view).** Assume (F3) and the hypotheses of Section 5. Let $g,\pi_0\in(0,\frac{1}{2}]$ and $\xi\le\pi_0\Pr[\mathcal{W}]/20$, and suppose that

```math
\zeta=\frac{\pi_0g}{800\kappa},\qquad\theta_0=\frac{\zeta n}{4qt},\qquad z=\frac{gn_0}{d},\qquad vn_w\le\zeta t,\qquad gn_0\ge 8+8\ln\frac{1}{\xi},
```

```math
M\ge\frac{10(S\kappa+v\kappa^2)\ln(1+S(2\kappa n+1)^2)}{g\pi_0},\qquad\ln\frac{g}{\varepsilon}\ge 2\kappa\Xi+8\kappa+12.
```

Then $`\Pr^{*}[\mathsf{Rich}\text{ holds and }\mathcal{V}\text{ is not useful}]\le\pi_0/4`$.

*Proof.* We apply Lemma 8. If the view is not useful, the decoder outputs a set $Y$ that witnesses this, chosen as a function of $`(pk,f|_U)`$, so that all $`\beta_i<\varepsilon`$. Otherwise it outputs $Y=\emptyset$.

An open test has $`V\cap\mathrm{dom}\,H^{\circ}\subseteq U`$, so a good test can fail $E_i$ in only three ways. It may not be open, which (F3) covers. It may show a cell outside $H^{\circ}$ that another run reads. As in Proposition 9, this has probability at most $vn_w/t\le\zeta$ in every world. Or it may show a cell $y\in Y\setminus U$. Lemma 16 covers the cells with $w_y\ge\theta_0$, and the other cells of $Y$ have at most $4qt\theta_0=\zeta n$ printers in all, on average.

Marking the tests thins these last two counts by $1/M$. So the expected number of failures is at most $(6\kappa+10)\zeta n_0\le\pi_0gn_0/80$, as $\kappa\ge 4$. Each of the following now holds except with probability $\pi_0/20$:

- at most $gn_0/4$ good tests fail;
- $n_G\ge gn_0/2$, if $\mathsf{Rich}$ holds;
- $n_T\le 2n_0$;
- $`n_{\mathrm{un}}\le g\kappa n_0/\ln(1+S(2\kappa n+1)^2)`$, by Lemma 17;
- the bound of Lemma 8, which fails with $\Pr$ at most $\xi$.

Suppose that all five hold, along with $\mathsf{Rich}$, and that the view is not useful. Then at least $n_G/2$ tests satisfy $E_i$, so Lemma 8 and (3) give

```math
\frac{n_G}{2}\ln\frac{g}{\varepsilon}<2gn_0\ln 4+2g\kappa n_0+\kappa n_G\Xi+1+\ln\frac{1}{\xi}.
```

Since $gn_0\le 2n_G$, this contradicts the choice of $\varepsilon$. ∎

## 7. The forger

The forger follows the plan of Proposition 9. It carries out the public side of the experiment, samples the hidden side, and signs with a history that suits the sampled view.

Let $t$ be drawn from a distribution on $[t_0,t_1]$. Let $`\mathcal{W}_0`$ be a set of worlds in each of which $\mathsf{Rich}$ has probability at least $\pi_0$ over $(t,H^{\circ})$. In case 1, take the distribution of Lemma 6 and $`\mathcal{W}_0=\{\alpha_{\omega}\ge\eta\}`$. Then $\Pr[|W|>k]\le\eta/4$ in every world, so by Markov's inequality its value given $(t,H^{\circ})$ exceeds $\eta/2$ with probability at most $\frac{1}{2}$. A run accepts with probability $\alpha_{\omega}$ whatever the base, so $g=\eta/2$ and $\pi_0=\frac{1}{2}$ will do. Section 8 makes these choices for case 2.

Put $\xi=\delta\pi_0/40$. For every $`\mathcal{W}\subseteq\mathcal{W}_0`$ of measure at least $\delta/2$, Lemma 18 gives $`\Pr^{*}[\mathcal{V}\text{ is useful}]\ge 3\pi_0/4`$.

### One execution

An *execution* for $\mathcal{W}$ has four steps.

1. *Sign.* Draw $t$, the schedule and the counts of runs. Abort if more than $t$ runs follow the base, which has probability at most $\zeta$. Otherwise $`|\mathrm{dom}\,Z|\le 3qt`$. Ask for the signatures of all the runs of $`\mathsf{Exp}_{s^{*}}`$, and verify them.
2. *Read.* Read $`L_{s^{*}}(\emptyset)`$ and all extended records, using $`\mathsf{ext}_{s^{*}}`$ for the batch $X$. By (F1) this needs no advice. Let $\mathcal{I}$ be these data, with $\mathsf{Pub}^{\circ}$, $t$, the schedule, the counts and the types. Run the closure of Fact 7 under $\Pr$ at $\varepsilon_1$, and abort if it reaches a *cap* on its steps. Let $\mathsf{Known}$ be all the cells read so far, with their values.
3. *Sample.* Without any query, draw $Z'$ from the distribution of $Z$ under $\Pr$ given $(\mathcal{I},\mathsf{Known})$, including the imagined randomness of the scatters. Draw an order for its clusters, and compute its view $\mathcal{V}'$. Every cluster lies in one record, so $U\subseteq\mathsf{Known}$.
4. *Try* $K\le t$ times. Let $Y$ be $`\mathrm{dom}\,Z'`$ together with the cells queried in earlier tries. Pick $H$ with $\beta(H,U,Y)\ge\varepsilon$, as a function of $(\mathcal{V}',Y)$, or stop if there is none. Execute a run with the key of $H$. Answer $U$ from $f$, $`\mathrm{dom}\,H`$ from $H$, the rest of $Y$ by new private draws, and every other cell by a query.

A try *succeeds* if it accepts and $`V\cap(\mathrm{dom}\,H\cup Y)\subseteq U`$. Then every cell of $V$ holds its real value, so the real verifier accepts too. The forger outputs the result unless its message has been signed.

To analyze the tries, consider an ideal game in which their queries go to $f'$, which is $f$ redrawn on $`\mathrm{dom}\,Z\setminus\mathsf{Known}`$. Outside $\mathsf{Known}$, it is fresh given $(Z,\mathcal{I},\mathsf{Known})$. Let $f''$ be $f'$ overwritten by $Z'$. Then $(Z',f'')$ has the distribution of $(Z,f)$. So by (F2), $f''$ is fresh outside $`\mathrm{dom}\,Z'\cup U`$, given $Z'$ and $`f|_U`$.

The tries use nothing else, and query only new cells of that fresh region, where $f'=f''$. Step 1 ensures that $|Y|\le 4qt$. So in the ideal game without the cap, if $\mathcal{V}'$ is useful, each try succeeds with probability at least $\varepsilon$ given the earlier ones.

The real game differs only if a query *hits* $`\mathrm{dom}\,Z\setminus\mathsf{Known}`$. The ideal tries are independent of $Z$ given $(\mathcal{I},\mathsf{Known})$, however $Z'$ is drawn from these. So by the closure, a hit has probability at most $Kq\varepsilon_1$.

### Proof of Theorem 1

*Part (ii).* Make one execution for $`\mathcal{W}_0`$, which has measure at least $\delta/2$. Take $K=1$, $\varepsilon_1=\xi\varepsilon/q$ and the cap $3qt/(\varepsilon_1\xi\varepsilon)$. The cap and a hit then each have probability at most $\xi\varepsilon$. The abort in step 1 is determined by $Z'$, so we can charge it against the probability of a useful view. The forger wins with probability at least

```math
\varepsilon\Big(\frac{\delta}{2}\Big(\frac{3\pi_0}{4}-\zeta\Big)-2\xi\Big)-\frac{N}{|\mathcal{M}|}.
```

*Part (i).* Take $K=\lceil 2\ln(1/\xi)/\varepsilon\rceil$, $\varepsilon_1=\xi/(Kq)$ and the cap $3qt/(\varepsilon_1\xi)$. Step 3 samples under $\Pr$, so $\mathcal{V}'$ is useful as often as $\mathcal{V}$ only on average over all worlds. We now need success given $\omega\in\mathcal{W}$, so we change that step. Let $\varpi=\Pr[\mathcal{V}\text{ is useful}\mid\mathcal{I},\mathsf{Known}]$. Abort if $`\varpi<\xi`$, and otherwise draw $Z'$ conditioned on $\mathcal{V}'$ being useful.

Under the original draw, the probability of a useful view and $K$ failed ideal tries is at most $e^{-K\varepsilon}\le\xi^2$. So under the new one, the probability of $\varpi\ge\xi$ and $K$ failures is at most $\xi$. Three more events have probability at most $\xi$ each: a useful $\mathcal{V}$ with $`\varpi<\xi`$, the cap, and a hit. So some try succeeds with $`\Pr^{*}`$ at least $\frac{3}{4}\pi_0-\zeta-4\xi/\Pr[\mathcal{W}]\ge\pi_0/2$.

That is an average over $\mathcal{W}$, and mere repetition might keep winning in the same worlds. But it shows that the execution succeeds with probability at least $\pi_0/4$ in at least a fraction $\pi_0/4$ of $\mathcal{W}$. Start from $`\mathcal{W}=\mathcal{W}_0`$, remove those worlds, and repeat until a measure of less than $\delta/2$ is left. This defines at most $R=\lceil(4/\pi_0)\ln(8/\delta)\rceil$ sets, and the forger makes $R$ executions for each.

Given $\omega$ the executions are independent, so in a removed world they all fail with probability at most $\delta/8$. If $c$ is large enough to cover the number of tries times the number of signatures, then a tried message is signed in some execution with probability at most $\delta/8$. In all, the forger wins with probability at least $`\Pr[\mathcal{W}_0]-3\delta/4`$.

*Parameters.* The conditions are circular, since the number of stages depends on $\ln t$, and $t_0$ depends on the number of stages. So we introduce a bound $B$, and assume for now that $q\kappa t_1/\zeta\le e^B$ and $1\le n\le t$. In case 1, put $\theta=\theta_0$ and $B'=0$. In case 2, take $\theta$ from Lemma 20 and put $B'=\gamma+6\kappa B$. Then $\ln(\bar{r}/\varepsilon_3)\le B'+6\kappa B$. Put, in turn,

```math
S_1=\Big\lceil\frac{8\kappa v(2+B'+6\kappa B)}{\zeta}\Big\rceil,\qquad M=\Big\lceil\frac{10(S\kappa+v\kappa^2)(\ln S+3B)}{g\pi_0}\Big\rceil,\qquad\Gamma=\frac{v(S+1)}{\zeta}\Big(3+\frac{Sh}{\zeta^2}\Big),
```

```math
n=\frac{t}{\Gamma},\qquad n'=\Big\lceil\frac{nSh}{\zeta^2}\Big\rceil,\qquad t_0=\Big\lceil\max\Big(q_G,\,K,\,\frac{16\Gamma M}{g}\ln\frac{1}{\zeta\xi}\Big)\Big\rceil.
```

Then $1/\theta_0=4q\Gamma/\zeta$ and $1/z\le 2q\Gamma M/g$. Take the largest $\varepsilon$ that Lemma 18 allows with this bound in place of $1/z$, so that $\varepsilon$, $K$ and $t_0$ do not depend on $t$.

Now $S$, $M$, $\Gamma$, $D$, $1/z$, $1/z_1$ and $R$ are polynomial in $P$ and $B$, while $1/\varepsilon$, $K$ and $\theta/\varepsilon_4$ are such polynomials raised to the power $O(k)$. So our assumption holds with $B=\ln(t_1/t_0)+\ln(1+q_G)+O(k\ln P)\le P^{O(1)}$. An execution asks for at most $2t$ signatures, and its queries number at most

```math
tv+t(v+1)^{\kappa}\Big(v+\kappa+\frac{S2^{\kappa}v}{\varepsilon_4}\Big)+\frac{Svn}{\varepsilon_4}+\text{cap}+Kq.
```

In case 1 we have $t_1=\lceil t_0e^{\Lambda}\rceil$, and Theorem 1 follows. ∎

For fixed $v$, $\eta$ and $\delta$, the exponents are explicit. Let $q\ge q_G$ grow, with $\Lambda\le q^{o(1)}$. Then $1/\varepsilon=q^{(4+o(1))k}$, and the forger of part (i) makes $e^{\Lambda}q^{(8+o(1))k+2}$ queries. The example in Section 1 takes $\eta=1$ and $e^{\Lambda}=q^{564}$, which gives $k=75$ in the limit, with $q^{864+o(1)}$ signatures and a space of $q^{1164+o(1)}$ messages. At $q=10^{100}$ it gives $k=73$, and [a script](../../code/signing/plain-signature-floors/parameters.py) computes the cost there.

## 8. The length of a signature

In case 2 a run may show too many old cells to leak them all. We show that for a good run, $2k$ tokens are usually enough to get the rest named. By Lemma 15, a new token usually either merges two clusters or is a *surprise*, with $`w_y<\theta`$. Merges use up clusters, so a run that takes $2k$ tokens has usually had more than $k$ surprises.

That many surprises almost force $W$ to hold a *light* tuple: $k$ cells that the public data gave almost no reason to expect. Such a tuple costs the signature about $k\gamma$ bits. So if signatures have fewer than $Jk\gamma$ bits, then at one of $J$ well-separated times $t$, the *scales*, many runs have no light tuple. These will be our good runs.

### Light tuples

Let $t'=\Delta t$ and $\varepsilon_5=2^{-\gamma}/v$. Imagine one long sequence of runs, of which the first $t$ are the base, and let $`\mathsf{Shown}_i`$ be the set of cells that runs $1,\ldots,i$ show. A $k$-tuple of distinct cells is *light* if, given $\mathsf{Pub}^{\circ}$, it lies in $`\mathsf{Shown}_{t'}`$ with probability at most $\varepsilon_5^k$. These probabilities sum to at most $(vt')^k$, so at most $(vt'/\varepsilon_5)^k$ tuples are not light.

A run is *good* if it accepts and $W$ holds no light tuple. We measure lightness under the unconditioned $\Pr$, so that being good does not depend on $\mathcal{W}$.

### Surprises are expensive

We will prove (F3) by a union bound over the tuples that are not light, in which each surprise contributes a small factor. To keep track of these factors, define for a set $\tau$ of disjoint clusters

```math
\chi(\tau)=\sum_{\Pi}\prod_i2n\Pr\Big[\text{a run is good and }\bigcup\Pi_i\subseteq W\ \Big|\ \omega,H^{\circ}\Big],\qquad\chi(\emptyset)=1.
```

This bounds the expected number of ways for a batch to supply the clusters of $\tau$. It has two simple properties.

- **(C1)** Merging clusters does not raise $\chi$, since it only removes partitions from the sum.
- **(C2)** If a cell is added to a given cluster of $\tau$, then the sum of $\chi$ over that cell is at most $v\chi(\tau)$, since $|W|\le v$.

Let $`\mathsf{Sur}_s(\tau,y)`$ be the event that $`w_y<\theta`$ in $`\mathcal{V}_s(\tau)`$. It is determined by $`\mathsf{Ctx}_{s+1}`$ and $f$ on $U_s(\tau)$. Put $\psi=8^{\kappa+1}(v\kappa)^{\kappa}$ and $`\mathbb{E}^{\circ}=\mathbb{E}^{*}[\,\cdot\mid\mathsf{Pub}^{\circ}]`$. On average, adding a surprise to a family multiplies $\chi$ by at most $\psi\theta$.

**Lemma 19 (one surprise).** For a family $\tau$, a cell $y\notin\bigcup\tau$, and an event $\mathcal{E}$ determined by $`\mathcal{F}_s(\tau)`$,

```math
\mathbb{E}^{\circ}[\chi(\tau\cup\{\{y\}\});\ \mathsf{Sur}_s(\tau,y),\ \mathcal{E}]\le\psi\theta\,\mathbb{E}^{\circ}[\chi(\tau);\ \mathcal{E}].
```

*Proof.* Take the term of $`\chi(\tau\cup\{\{y\}\})`$ for a partition with $j$ parts. Consider the event that $j$ new decoys leak these parts, with $`\{y\}`$ left out, and that the decoy for the part of $y$ is a printer of $y$. (That decoy may leak nothing.) By (1), the term is at most $\psi n^j$ times the probability of this event. Added to $`X_{s+1}`$, such decoys give the view $`\mathcal{V}_s(\tau)`$. So by Fact 10, the left side is at most $\psi$ times the expected number of such tuples of runs in the batch of $`\mathsf{Exp}_s`$, on the event that $\mathcal{E}$ holds and $`w_y<\theta`$.

Such a tuple is determined by a set of places that carries $\tau$, and a printer of $y$. The view determines the number of these sets, and if there is one, it determines $\mathcal{E}$. Given the view, the expected number of printers is $w_y$, which is below $\theta$. Finally, group the places by run. By Fact 10, the expected number of sets is at most $\chi(\tau)$, given $\omega$, $H^{\circ}$ and the stages up to $s$. ∎

Applying this $k$ times, with a small enough $\theta$, outweighs the number of tuples that are not light.

**Lemma 20 (good runs are open).** In case 2, (F3) holds for $\theta=\min(\theta_0,\theta_1)$, where $\theta_1=\zeta\varepsilon_5/(4v^2t'\psi\kappa^{\kappa})$.

*Proof.* Let $\rho$ be good and not open. Then it gains a token at each of the $2k$ token stages, which all end by $`s^{*}`$. Only a single adds a cluster, while a triple removes one and leaves at least one, so more than $k$ tokens are singles. A single lies outside $`U_{s+1}(\tau_s)`$, and has no pair at the threshold $1/(2\kappa^2)$. So by Lemma 15, all singles are surprises, except with probability $6\kappa\zeta$.

Let $x_1,\ldots,x_k$ be the first $k$ singles, with $x_i$ added at stage $s^i+1$ to the state $\tau^i$. Then $\tau^1=\emptyset$, and fewer than $k$ triples precede $x_k$. This tuple lies in $W$, so it is not light.

Fix $\mathsf{Pub}^{\circ}$, the schedule, the tuple and a *shape*. A shape says which of the tokens up to $x_k$ are singles, in at most $4^k$ ways. It also gives the $\tau^i$ as partitions of the tokens' indices that the rules can produce, in at most $\kappa^{\kappa k}$ ways. For any choice of distinct cells as the tokens, let $`\mathcal{E}_i`$ be the intersection of the events $`\mathsf{Sur}_{s^j}(\tau^j,x_j)`$ for $j\le i$. It does not mention $\rho$. Given $(\omega,H^{\circ})$, the run $\rho$ is independent of the stages, and $2n\ge 1$. So the probability that $\rho$ takes these tokens in this shape, with every $x_i$ a surprise, is at most

```math
\mathbb{E}^{\circ}[\chi(\tau^k\cup\{\{x_k\}\});\ \mathcal{E}_k].
```

We peel off the singles $x_i$, for $i=k,\ldots,1$. By (F1) and $`s^{i-1}<s^i`$, the event $`\mathcal{E}_{i-1}`$ is determined by $`\mathcal{F}_{s^i}(\tau^i)`$, so Lemma 19 leaves $`\psi\theta\,\mathbb{E}^{\circ}[\chi(\tau^i);\mathcal{E}_{i-1}]`$. The tokens that made triples after $`x_{i-1}`$ do not occur in $`\mathcal{E}_{i-1}`$, and each shares a cluster with an older token. So (C2) sums over them, latest first and now allowing the value $x_i$, at a factor $v$ each. Then (C1) leaves $`\chi(\tau^{i-1}\cup\{\{x_{i-1}\}\})`$, and we can continue. Over all tuples and shapes, the total is at most

```math
(vt'/\varepsilon_5)^k\,4^k\kappa^{\kappa k}\,(\psi\theta)^k\,v^k\le\zeta.
```

With the $6\kappa\zeta$ above, this gives (F3). ∎

### Proof of Theorem 2

It remains to show that good runs are common at some scale. Probabilities are now unconditioned. In Section 7 take $g=\eta/(2J)$, $\pi_0=1/(2J)$ and $t_1=t_0\Delta^J$, and draw $t$ uniformly from the scales $t_0\Delta^j$ with $`0\le j<J`$. Take the bases of all scales from one sequence of runs, and let $W^j$ be the list $W$ of one further run at scale $j$. We bound two bad events.

*Some cell of some $W^j$ is not shown by the next scale.* Take an old cell that runs show with probability $p$. It lies in $V$ and is still unshown at the next scale with probability at most $p(1-p)^{(\Delta-1)t}\le 1/((\Delta-1)t)$. Each scale has at most $2qt$ old cells, so in every world this event has probability at most $2qJ/(\Delta-1)\le\eta/32$.

*At every scale, $V$ holds a light tuple that is shown by the next.* Fix $m$, a string $\sigma$, and the positions of $J$ tuples in the list of cells that $\mathsf{Ver}(pk,m,\sigma)$ reads. Given $pk$, these cells are fixed, and this is our only use of fixed queries. Lightness at a scale, and all that we ask at earlier scales, is a function of $pk$ and the records up to it. So, conditioning on one scale after another, the probability that every tuple is light at its scale and shown by the next is at most $\varepsilon_5^{kJ}$. A union bound over $\sigma$ and the positions gives less than $2^{\ell+1}(v\varepsilon_5)^{kJ}\le\eta\delta/256$.

So the second event also has probability at most $\eta/32$ in each world, outside a set of worlds of measure at most $\delta/8$. Remove that set from $`\{\alpha_{\omega}\ge\eta\}`$ to get $`\mathcal{W}_0`$. In a world of $`\mathcal{W}_0`$, with probability at least $\frac{3}{4}$ over the sequence, the two events together have probability at most $\eta/4$ over the run. An accepting run that avoids both is good at some scale. So $\mathsf{Rich}$ then holds at some scale, as Section 7 requires.

Finally, $t'\le t_1$ gives $\ln(1/\theta_1)\le B'$, as the bound on $\ln(\bar{r}/\varepsilon_3)$ in Section 7 needs, and $1/\varepsilon_4\le 2^{\gamma}t_1P^{O(k)}$ gives the factor $N2^{\gamma}$ in the number of queries. ∎

## 9. Tightness, extensions and open problems

### Trees that nearly match

The upper bounds come from Propositions 22 and 23 of [the page on redraws](signature-redraw-floors.md). The first is a tree with $i$ levels and arity $j$, a power of 2, whose one-time keys open one of $j$ secrets in each of $i$ groups. Its verifier has fixed queries, with $v=i(i+1)$ and $q,q_G=O(i^2j^2)$. Let $`1\le i'<i`$ and $Q\le j^{i-i'}$, and let the seed and the oracle values have at least $i\log j$ bits. Then a forger with $Q$ signatures and $T$ queries wins with probability at most

```math
2(T+v)\Big(\frac{\lceil 2i/i'\rceil}{j}\Big)^i+j^{-i-1}.
```

With $i'=i/2$, the tree withstands $q^{\Omega(\sqrt{v})}$ signatures and queries when $6\le v\le q^{1-\Omega(1)}$. This matches (a) and (b) in the sense of Section 1. With $i=99$ and $i'=1$ it has $v\le 10^4$, and gives that section's exponent 49.

The second tree uses hash chains. At polynomial cost and $Q=2^{\lambda}$, it has $\ell=O(\lambda^3/\log^2\lambda)$ with an adaptive verifier, and $\ell=O(\lambda^3/\log\lambda)$ with fixed queries. Against forgers that may redraw and restore answers after their last signature, the latter length is optimal for fixed queries (Section 8 of that page).

As a first step toward their conjecture, Chayet et al. suggest looking for a forger of cost $2^{O(v)}q^{O(1)}$. At constant $\delta$, Corollary 3 gives one for $v\ge c\log^2q$. The first tree, with $i'=1$, shows that there is none for $1\ll v\ll\log^2q$.

### A stateful scheme: a sketch

A signer with a growing state can spread the work of building very large keys over many signatures. Following [Malkin, Micciancio and Miner](https://eprint.iacr.org/2001/034), let period $j$ sign $2^j$ messages from a table of keys built during the period before. A table this large has room for one-time keys that open only $\lceil\lambda/j\rceil$ secrets, one from each group of $2^j$. Let two such keys certify tables $2j$ and $2j+1$. The verifier then follows the chain $j,\lfloor j/2\rfloor,\ldots,1$, which has $O(\log\lambda)$ steps for $Q\le 2^{\lambda}$.

Commit to each table by Merkle roots, and let the signature list every value on the paths, so that the verifier's queries are fixed. Then $O(\lambda\log\lambda)$ queries and oracle values per signature suffice, which is below (b) and (c) at $Q=2^{\lambda}$. The state is a counter and $O(\lambda Q)$ values, and security is lost if the counter repeats. Section 9 of [the page on redraws](signature-redraw-floors.md) sketches the scheme too.

### A counter alone

A counter without a cache does not escape the bounds for many signatures. Let the signer, but not the verifier, be told the number $i\le Q$ of each signing query, with completeness at least $\frac{1}{2}$ at every number and a deterministic verifier. We may lower $Q$ to $2^{\lambda/8}$ if it is larger. Our forgers fix their signing requests before they see any answer. So, as in Section 9 of [the page on redraws](signature-redraw-floors.md), a forger can place its $N$ uniform messages at uniform numbers, repeat one of them at all other numbers, and give up if two numbers collide. That has probability at most $N^2/(2Q)$, and otherwise it faces the stateless scheme whose signer draws $i$ at random. With $N\le\sqrt{Q/8}$ the loss is at most $\frac{1}{16}$. So the forger of part (i) of each theorem, at $\eta=\delta=\frac{1}{8}$ as for constant success in Section 2, still wins with probability at least $\frac{3}{16}$. At polynomial cost and $Q=2^{\Omega(\lambda)}$, the order $\lambda^2/\log^2\lambda$ for $v$ therefore remains, and so does $\lambda^3/\log^2\lambda$ for $\ell$ with fixed queries.

### Randomized verifiers

Part (ii) of each theorem, and hence (b) and (c), also holds when the verifier's own randomness steers its queries. Put that randomness into runs and records. The forger stops its one try after $\mathsf{Sign}$ and outputs the signature. The challenger's verifier then plays the rest of the try, and on success it reads only real values. For Theorem 2 and (c), the cells must be fixed by the input and the randomness together, and the union bound over $\sigma$ holds that randomness fixed.

Part (a) does not carry over. Take a tall tree whose signatures list all the values that its verifier reads, and let the verifier check just one of them, at random, against the oracle. With $\delta=\mu=1/(4q)$, part (a) would give a forger of cost $q^{O(1)}$ that wins with probability above $1-1/(2q)$. But a false value is caught with probability at least $1/q$, so this forger would usually win against the tree itself.

### Open problems

1. Does (a) hold with $\lfloor\sqrt{v}\rfloor$ itself in place of $\phi(v)$, for $v\le q^{1-\Omega(1)}$? Corollary 9′ reaches $(1+o(1))\sqrt{v}$ when $\sqrt{v}\log v=o(\log q)$.
2. With fixed queries, can the logarithm between (c) and the trees be closed in the plain game?
3. Barak and Mahmoody conjecture, in their Section 8, that a stateless scheme needs $\Omega(\lambda\log Q)$ queries in all. Corollary 4 is a factor $\log\lambda$ short.
4. What holds for short messages, or when the honest parties make quantum queries?
5. How long must signatures be when the verifier is adaptive?

On the last question, Chayet et al. observe that a signature can include the answers that steer the verifier. So Theorem 2 bounds $\ell$ plus the length of those answers. To bound $\ell$ alone, [the supplement](plain-signature-floors-adaptive.md) counts surprises in the signer's order, because the verifier's order can count the same bits many times. This loses $O(v\log q)$ bits. At polynomial cost and $2^{\Omega(\lambda)}$ signatures, it gives $\ell=\Omega(\lambda^3/\log^2\lambda)$ for deterministic verifiers with $o(\lambda^3/\log^3\lambda)$ queries and polynomially long answers.

**Conjecture.** For schemes with tagged cells (Section 3), that bound on length holds without the limit $v=o(\lambda^3/\log^3\lambda)$.

Our evidence is Theorem 17 of [the page on unlinkable signing rates](../keys/unlinkable-signing-rates.md). It proves a bound of this kind for its own class of tagged schemes, which puts further conditions on how oracle inputs are formed.

### How much can two pasts disagree?

The real past and an invented one are *twins*: independent draws, given the same information. One might hope for a general principle, that twins who share a short label agree reasonably often about which cells are common and which are rare. Here is an abstract form of it. Its link to signatures is heuristic, and our proofs do not use it. The letters are local.

**Problem (avoidance).** Let $X$ be a set of $2^{\kappa}$ points. For each of $u\le M$ *colors* $i$, a function $c_i$ gives each point a *name*. A random world $A$ has a distribution on $X$ and a set $T_A$ of colors. For $i\in T_A$, the name $c_i(x)$ of a point $x$ from that distribution lies on a list of at most $M$ names. For $i\notin T_A$, each name has probability at most $M^{-C}$, and we call $C$ the *depth*. Draw $A$, then $x$ from $A$, and then a twin $B$ from the distribution of $A$ given $x$. *Avoidance holds* if $|T_A\setminus T_B|=O(\kappa/\log M)$ with probability at least $2^{-O(\kappa)}$. At which depths must it hold?

*It holds at large depth,* if $T_A$ is independent of $x$ and $C$ is an integer with $C(C+1)\log M>2\kappa$. Take distinct colors $i_1,\ldots,i_s$ and possible values $T_1,\ldots,T_s$ of $T_A$, where $T_j$ contains $`i_1,\ldots,i_{j-1}`$ but not $i_j$. Conditioning on $T_A=T_j$ leaves the distribution of $x$ as it is, so the name $`c_{i_j}(x)`$ has at least $(C-j+1)\log M$ bits of entropy given the earlier ones. Summing over $j$ shows that such a staircase has length $s\le 2\kappa/((C+1)\log M)$. A family of sets with no longer staircase has at most $(u+1)^s$ members, by induction on the sets that contain a given color outside their intersection. So $T_A=T_B$ with probability $2^{-O(\kappa/C)}$.

*It fails at small depth (sketch).* Let the colors be the $n$-dimensional subspaces $L$ of $`Y=\mathbb{F}_2^{Cn}`$, and let $\mathbb{F}$ be a large prime field. For each $L$ we want a basis $X_L$ of $Y/L$, and for $\chi\in X_L$ a vector $w(L,\chi)\in\mathbb{F}^u$ that is 1 at $L$ and 0 at every other color that does not contain $\chi$. As in the minrank constructions of [Alon](https://doi.org/10.1007/pl00009824) and of [Lubetzky and Stav](https://arxiv.org/abs/0806.1919), mixing two characteristics lets these vectors lie in a space $Z$ of dimension $2^{-\Omega(n)}u$. Take random injective linear maps $`\iota:\mathbb{F}_2^{n+1}\to Y`$ and sets $S$ of an odd size $r\approx 0.3n$, put $\chi=\iota(1_S)$ and $L=\iota(1_S^{\perp})$, and let the entry at $\iota(1_{S'}^{\perp})$ be the polynomial in $|S\cap S'|$ of degree $(r-1)/2$ that vanishes at the odd numbers below $r$.

A point is $(p_1,\ldots,p_R,\xi)\in Y^R\times Z$, and its name of color $L$ consists of $\xi_L$ and the products $\langle\chi,p_i\rangle$ for $\chi\in L$. A world is a uniform set $T$ and a uniform $\xi_0\in Z$. It draws the $p_i$ uniformly, and adds to $\xi_0$ the vectors $\pm 2^jw(L,\chi)$ for $L\notin T$, $\chi\in X_L$ and $i\le R$, with signs $(-1)^{\langle\chi,p_i\rangle}$ and exponents $j$ that are distinct for each $L$. A name of a color in $T$ then takes $2^{Rn}$ values, any other name determines all the $p_i$, and the point is uniform for every $T$. With $R\approx Cn$ and $M=2^{Rn}$, the twins' sets are independent, and differ in $\Omega(u)$ colors except with probability $e^{-\Omega(u)}$, while $\kappa\le 2^{-\Omega(n)}u$ as long as $C\le\log u/(\log\log u)^3$.

The depths in between are open, and so is depth of order $\sqrt{\kappa/\log M}$ when $T_A$ may depend on $x$.

## 10. Prior work

[Barak and Mahmoody](https://eprint.iacr.org/2008/033) give the forger with one signature and about $\binom{q}{v}$ queries in their Theorem 6.11. Ours is built on their Section 4, from which we take the closure, the sampling of a past from the posterior, and the oracle that mixes invented answers with real ones. They relate their technique to that of [Impagliazzo and Rudich](https://doi.org/10.1145/73007.73012) for key agreement. Our level is the many-signature form of their black-box security $2^{\lambda}$ (their Definition 3.6).

[Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) turn that forger into a lower bound on length. For verifiers with fixed queries they prove $\Omega(\lambda^2/\log\lambda)$ bits (their Theorems 1.1 and 5.7), under *salted soundness*, the game in which the forger may resample answers. Their Conjecture 5.9 is (a) with a free function $\phi$, and at $\phi(v)=\lfloor\sqrt{v}\rfloor$ it gives them $\Omega(\lambda^3/\log^2\lambda)$ bits (their Theorem 1.2). Corollary 5 reaches that length in the plain game. It needs many signatures, so one-time schemes are treated on [the page on openings and one-time signatures](opening-signature-floors.md).

Two of their ideas have counterparts here. With a variant of the hitting lemma of [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178), they show that a key and signature of $\ell$ bits together leave about $\ell/\gamma$ verifier queries that matter, when the other answers may be resampled $2^{\gamma}$ times. Theorem 2 shares such a count among $J$ scales. To remove the key's length from the bound, they add to the public key what the verifier reads on polynomially many random signatures (their Section 2.1.1), much as our $\mathsf{Pub}^{\circ}$ holds the records of the base.

Lemma 8 is in the spirit of [Fredman and Saks](https://doi.org/10.1145/73007.73040)'s chronogram method for data structures, which [Persiano and Yeo](https://eprint.iacr.org/2018/1051) review and apply to private storage.

Among these notes, [the page on redraws](signature-redraw-floors.md) proves sharper bounds with a stronger forger. Our Lemma 8 is a form of its Lemma 3, and our Lemma 6 averages over scales as its Section 5 does.

## 11. The constants and the Lean proofs

[The script](../../code/signing/plain-signature-floors/parameters.py) evaluates the parameters of Section 7 on a grid of settings. On that grid, $c=440$ is enough for Theorem 1 and $c=1500$ for Theorem 2, and the base always has $t_0>2^{169}$ signatures. With these parameters we compute that (b) is vacuous for $`Q<2^{212}`$ or $`\lambda<58000`$, and that (c) is vacuous for $`Q<2^{191}`$ or $`\lambda<12000`$. These are the least values over small settings, down to $q=v=2$ and $q_G=0$. SLH-DSA, by comparison, is designed for $Q=2^{64}$ and $\lambda\le 256$.

Passing the one-signature bound takes far more. Under perfect completeness and for large $\lambda$, Barak and Mahmoody's forger already rules out $v=\lambda/\log q$. At $q=\lambda^4$ and $q_G=0$, we compute that Theorem 1(ii) does so only from about $\lambda=10^5$ and $Q=2^{22000}$ with $\eta=1$ and $\delta=\frac{1}{2}$, and from about $\lambda=5\cdot10^5$ and $Q=2^{100000}$ with the $\eta=\delta=\frac{1}{4}$ of (b). The least $\lambda$ and the least $Q$ are reached at different settings. The constants of Proposition 9 are far smaller, but at $q=2^{16}$ and $\delta=\frac{1}{2}$ its tries alone [cost](../../code/signing/plain-signature-floors/guessing.py) more than $2^{146}$ queries.

Forms of the main results are [proved in Lean](../../lean/signing/plain-signature-floors), by different proofs, for schemes that are decision trees with finitely many cells and random choices. The statements assert only that the constants exist.

- Part (a) is `binomial_floor_joint`, for $v\ge c^2$. Its proof takes $c=16016024$ in $\phi$, so that $c^2\approx 2.6\cdot10^{14}$, and a far larger constant factor in the cost. The second claim of Corollary 3 is `perfectForgerCost`.
- Part (b) is `forger_level_calls`, for every $Q\ge 1$ and with $2^{\lambda/2}$ in place of $2^{\lambda/8}$. The second claim of Corollary 4 is `totalCallFloor`, which assumes $Q\le 2^{\lambda/2}$. Both allow randomized verifiers.
- Part (c) is `honestLengthFloor`, for deterministic verifiers.
- At polynomial cost and $2^{\Omega(\lambda)}$ signatures, (b) and (c) give $v=\Omega(\lambda^2/\log^2\lambda)$ and $\ell=\Omega(\lambda^3/\log^2\lambda)$. These are `polyQueries` and `polyLength`.

The Lean proofs take larger constants, which the script reads from them. The forms of Theorems 1 and 2 take $c$ between $5200$ and $40000$, `perfectForgerCost` takes $c\approx 3\cdot10^9$, (b) takes $c=26499216$ and (c) takes $c=315437056$. With these, (b) is vacuous for $`Q<2^{8\cdot10^8}`$ or $`\lambda<1.6\cdot10^9`$, and (c) for $`Q<2^{1.1\cdot10^{10}}`$ or $`\lambda<9\cdot10^{10}`$. At completeness $\frac{1}{2}$, `totalCallFloor` starts above $\lambda=10^{15}$. At cost $\lambda^4$ and $2^{\lambda}$ signatures, `polyQueries` starts above $\lambda=6\cdot10^{19}$ and `polyLength` above $\lambda=10^{22}$.

The subset tree shows the orders of (a) and (b) to be right. By `lowerSide` and `binomialTight`, (a) fails for any $\phi$ that grows more slowly than $\sqrt{v}$, and at arbitrarily large $\lambda$, `polyTree` reaches level $\lambda$ for $2^{\lambda}$ signatures at cost $\lambda^4$ with $v\le 24\lambda^2/\log^2\lambda$. Whatever the constants are, `instBinomial`, `instLevelCalls` and `instLength` give schemes that meet every hypothesis of (a), (b) and (c), with lower bounds in (b) and (c) as large as one likes.

The folder also has weaker forms of Theorems 1 and 2, which its README states. Proposition 9, Corollary 9′, the second claim of Corollary 5, the case of randomized verifiers in (c), and the remarks on random messages, constant success and a counter alone rest on the arguments given here.
