# Mask, then shift: abort-safe linear PIR

A wallet that does not scan the whole chain has to [look things up on a server](../../09-delivery.md), and private information retrieval (PIR) hides what it looks up. But the server may lie. The natural defense is to check the answer against a hash root of the table, and to abort if the check fails. That opens a new leak: a server that spoils one row, and then sees the client abort, has learned which row the client wanted.

A client can keep a cheap, hash-based check on decrypted values and still abort safely, if it encrypts a random query and turns it into the real one only after the encrypted answer has arrived. Nobody proves anything about ciphertexts, and the client keeps nothing between sessions but the root. The idea comes from [Chung, Kalai, Liu and Raz](https://eprint.iacr.org/2011/273), who used it to delegate computation. We make it a compiler for linear PIR with a concrete bound against classical servers, and build it on Ring-LWE.

Reading one row of a 1 GB table then takes 0.89 MB if the server itself made the root, and 0.61 MB if others vouch for the root, against 0.31 MB for the same scheme with no check. These sizes use packing keys that encrypt functions of their own secret, and plain Ring-LWE adds 0.47 MB to each. The argument for the second read also covers quantum servers. Sending the public random vectors and challenges in full and not as seeds keeps a random oracle out of its check, and adds 6 kB.

The price is four or five round trips in place of one, and a privacy bound that contains the square root of the encryption's distinguishing advantage. For our lattice instance, which we estimate at $2^{113}$ classical operations, and a server that does $2^{64}$ work, the bound lies between $2^{-21}$ and $2^{-8}$ per session, depending mainly on whether that estimate limits the advantage or its square. Where the argument covers quantum servers, it lies between $2^{-17}$ and $2^{-6}$, with one more assumption about the seed of the encryption's public matrix.

## 1. The idea

Let the table be a matrix $M$ over $`\mathbb{F}_p`$. In linear PIR the client encrypts a unit vector $f$, and the server returns an encryption of the selected row $f^{\top}M$, which we write as $\tau f$. Suppose that the server has added 1 to an entry of row 7. The answer is off by $f_7$, so the client aborts exactly when it wanted that row.

Let the client encrypt a uniformly random vector $r$ instead, the *mask*. Once it holds the encryption of $\tau r$, it sends the *shift* $\delta=f-r$ in the clear, receives $\tau\delta$, and adds the two answers. By itself this gains nothing. The server uses its spoiled table both times, and the sum is off by $r_7+\delta_7=f_7$ as before.

So we add one more term. After the encrypted answer has arrived, the client draws a public random vector $r'$ and a secret scalar $\mu$, and sends $r'$ with

```math
\delta=f-r-\mu r'.
```

The two answers now add up to $R=\tau(f-\mu r')$, and the server also supplies $R'=\tau r'$ in the clear. The client checks $R$ and $R'$ against the root separately, and outputs $R+\mu R'$.

The spoiled table now puts $R$ off by $`f_7-\mu r'_7`$. Unless $`r'_7=0`$, that is uniform whichever row the client wants. A cleverer server could arrange an error $z\cdot(f-\mu r')$ for any nonzero vector $z$, but this tests $f$ only if $z$ is orthogonal to $r'$, and the server had to choose $z$ before it saw $r'$. With $J$ vectors $`r'_j`$ in place of one, each with its own secret scalar, it is that lucky with probability $p^{-J}$.

A server need not lie linearly. It can maul a lattice ciphertext so that decryption goes wrong by some complicated function of the key and the mask. The protocol survives this too, because any bounded function that is fixed in advance has nearly the same mean on most cosets of a random subspace.

Three quantities, defined in Section 2, govern the leak. The encryption hides the mask within $\epsilon$. The subspaces have *bias* $\lambda$, which is $p^{-J/2}$ above. And the check is *$`\nu`$-exact*: except with probability $\nu$, its verdict depends on the client's secrets only through whether $R$ is right.

**Theorem 1 (mask, then shift).** Let a root fix a linear map $\tau$ over $`\mathbb{F}_p`$. Suppose that the encryption hides uniform plaintexts within $\epsilon$ against circuits as large as four runs of the whole system, work on the table included, that the check is $\nu$-exact, and that the subspaces have bias at most $\lambda$. Let clients use fresh randomness and take fixed time. Then a client aborts or outputs the value that the root fixes, except with probability $\nu$. The server's view of $n$ interleaved sessions, aborts included, can be simulated from the data under the root and the sizes of the requests alone, within

```math
n\left(2\epsilon+\sqrt{\lambda^2+8\epsilon}+2\nu\right).
```

This holds even if the server is shown the output of each session that passes, provided that the simulator is then shown it too.

The encryption may be packed or malleable. The queries must be dense and have one level: the upload has an entry for every coordinate of $f$, and the server applies one linear map to it. The theorem is about classical servers. Lemma 6 extends it to quantum servers for three of the checks, those of Lemmas 3, 3' and 4, when the root is honest and the client sends its random vector and challenges in full rather than as hashed seeds. The remark after it treats seeds. Section 3 evaluates the bound at the parameters of our prototype.

The theorem ends where the client has its output. A root made by the server binds it to some table, which need not be the true one, and a bad row in that table may still show in what the client does next.

## 2. Definitions

**Tables and needs.** Let $`F=\mathbb{F}_p`$. A *table* is an $F$-linear map $\tau:G\to Y$ in a public format. A *need* is what the client wants to know. It consists of an affine space $f_0+G_0$ of queries, any of which will do, and a function $\mathrm{out}$ such that $\mathrm{out}(\tau f)$ is constant on that space for every table of the format. To read a row, $f_0$ is a unit vector and $G_0=0$. A need's *class*, meaning its sizes, is public.

**The box.** We use the encryption through a small interface, the *box*. The client runs $\mathrm{Gen}$ to get an upload $m$, a secret $s$ and a mask $r\in G$. From $m$ the server computes a ciphertext $y$ and a share $t$. The client decrypts its own share $o=\mathrm{Dec}(s,y)$, which is defined for every string $y$. The box is *correct* if $t+o=\tau r$ except with probability $\epsilon_c$. It *hides within* $\epsilon$, at a stated circuit size, if no such circuit distinguishes $(m,r)$ from $(m,\tilde{r})$ with greater advantage, where $\tilde{r}$ is uniform and independent. Parameters, hash keys and oracles are drawn honestly after the attacker's circuit is fixed, so precomputation on long-lived ones counts toward its size.

Any linearly homomorphic encryption gives a box with $t=0$. With LWE we can save bytes by sending each ciphertext in two halves. Take $q=p\Delta+1$, compute a vector of LWE samples, and split each entry into a low part and a top digit:

```math
As+e=\ell-\Delta r,\qquad 0\le\ell<\Delta.
```

If an entry equals $q-1$, redraw everything. For uniform samples, $\ell$ and $r\bmod p$ would be independent, so $\ell$ is an encryption of a pseudorandom $r$, and one digit shorter than usual. The upload $m$ holds the top bits of $\ell$, along with keys for packing LWE ciphertexts into ring ciphertexts. No row of $A$ is used twice under one secret.

The server packs $(\tau A,\tau\ell)$ into ring ciphertexts, and splits their bodies in the same way, as $\Delta t+\ell'$. It keeps the top digits $t$ as its share. The string $y$ holds two bits of each $\ell'$ and the ciphertexts' other components, for which nobody vouches. Later, $\delta$ and $t+\tau\delta$ travel in place of the missing digits, so the shift adds no bytes in either direction.

**Subspaces.** A family of subspaces consists of a distribution of $r'\in G'$, a second map $\tau'$ on $G'$ that goes with the table, and maps $`L_{\mu}`$ and $`\Lambda_{\mu}`$ that are linear in a vector $\mu$ and satisfy $`\tau L_{\mu}=\Lambda_{\mu}\tau'`$ for every table. Whoever knows $\tau'r'$ can therefore compute $\tau$ on the whole subspace $`S(r')=\{L_{\mu}r'\}`$. The *bias* $\lambda$ is given by

```math
\lambda^2=\max\Pr[z\perp S(r')],
```

where the maximum is over the needs of the class and the nonzero $z\in G_0^{\perp}$.

**The protocol.**

1. The client sends $m$.
2. The server sends $y$.
3. The client draws $r'$, a uniform $f\in f_0+G_0$ and a uniform $\mu$. It sends $r'$ and $`\delta=f-r-L_{\mu}r'`$, and keeps $\mu$ secret.
4. The server sends $\gamma=t+\tau\delta$ and $R'=\tau'r'$. Put $R=\gamma+o$ and $\bar{r}=r+\delta$, so that $R$ should equal $\tau\bar{r}$.
5. The two run a check with uniform public challenges. The client decrypts and tests only after the last byte, and this is its one opportunity to abort.
6. The client outputs $`\mathrm{out}(R+\Lambda_{\mu}R')`$.

Steps 3, 5 and 6 must take fixed time.

**Exact checks.** The root is known before step 1. A *true root* was computed honestly from the real table, while a *server-made root* can be anything. Either kind fixes some *advice* for the analysis: a table $`\tau^{*}`$ of the format, with its second map $`\tau^{*\prime}`$ and side data, or else no table at all. For a true root, $`\tau^{*}=\tau`$. For a server-made root we model the hash as a classical random oracle, and decode the advice from the queries made before the root was announced. That decoding counts as work on the table in Theorem 1.

A check is *$`\nu`$-exact* if, except with probability $\nu$, the client's verdict follows this *rule*: accept if and only if $`R=\tau^{*}\bar{r}`$ and a certain efficient predicate of the transcript and the advice holds. The predicate must imply $`R'=\tau^{*\prime}r'`$, hold for honest servers, and fail when the advice has no table. This asks for more than soundness, since it also says when the client must accept.

**The game.** An attacker serves all sessions, interleaves their messages, and names each need at any time before step 3. It sees every abort or stall, and is given the output of every session that passes. Clients' randomness is fresh, and their memory is never copied.

In the ideal game, clients know only the class and the advice. They send $r'$ with a uniform $\delta$, and accept by the rule (or by the check, if it is exact in this game too). A pass releases $`\mathrm{out}(\tau^{*}f_0)`$. Theorem 1 bounds the attacker's advantage in telling the two games apart. Further reads that an output prompts lie outside the game.

Only the sessions whose needs are to be hidden count toward $n$. The others, those of corrupt clients included, can stay real in both games, because clients share no secret and the proof treats other sessions as part of the attacker. Their work still counts in a run. A retry after an abort is a new session, with a fresh mask, and counts. Sessions may use different roots, each announced before its own step 1, and nothing here makes two clients see the same root.

## 3. The compiler

If the mask were truly uniform, no test chosen in advance could tell a real shift from a random one, for most values of the mask. Write $\mathcal{L}\phi$ for the mean of a function $\phi$ under a distribution $\mathcal{L}$.

**Lemma 1 (masking).** Let $`\mathcal{L}_r`$ be the distribution of $v=(r',\delta)$ given $r$, and let $\mathcal{L}$ be the distribution with uniform $\delta$. For uniform $r$ and every real function $\phi$,

```math
\mathbb{E}(\mathcal{L}_r\phi-\mathcal{L}\phi)^2\le\lambda^2\,\mathcal{L}\phi^2.
```

*Proof.* Expand $\phi(r',\cdot)$ in the characters $z$ of $G$, with coefficients $`\hat{\phi}_{r'}(z)`$. Averaging over $f$ and $\mu$ leaves only the $z$ orthogonal to $G_0+S(r')$, and the term $z=0$ cancels against $\mathcal{L}\phi$. As a function of $r$, what remains has at $-z$ a Fourier coefficient of modulus $`\vert\mathbb{E}_{r'}\hat{\phi}_{r'}(z)\,1[z\perp S(r')]\vert`$. By Cauchy–Schwarz its square is at most $`\lambda^2\,\mathbb{E}\vert\hat{\phi}_{r'}(z)\vert^2`$. Sum over $z$ and apply Parseval's identity. ∎

The real mask is only pseudorandom, and here the usual reduction gets stuck: it cannot tell the server whether the client aborted, since that takes the secret key. But an exact check uses the key for just one comparison. The server in effect guesses a value $g$ that was fixed before $v$ was drawn, and learns whether it was right. It may make its guess late, after seeing $v$.

A reduction does not know $g$, so it treats all candidates at once. It can estimate the sum of their squared advantages without the key, by running the server twice and noticing when the two guesses coincide. This squaring is the source of the square root in Theorem 1.

**Lemma 2 (late guess).** Let a state $\sigma$ be computed from $m$, and let $g$ be any function of $(s,r,\sigma)$. A process receives $(\sigma,v)$, names a guess $\gamma_0$, learns whether $\gamma_0=g$, and outputs a bit. Here $v$ is drawn either from $`\mathcal{L}_r`$ or from its mean $\mathcal{L}$ over uniform $r$. These distributions are efficiently samplable, may depend on $\sigma$, and obey the bound of Lemma 1. If the box hides within $\epsilon$ against four runs of this experiment, then the bit's means in the two cases differ by at most

```math
2\epsilon+\sqrt{\min(1,2\beta)(\lambda^2+8\epsilon)},\qquad\beta=\Pr_{\mathcal{L}}[\gamma_0\ne g].
```

*Proof.* Let $D_0$ and $D_1$ be the outputs when the process is told "equal" and "not equal", so that the bit is $`D_1+1[\gamma_0=g]\,(D_0-D_1)`$. Computing $D_1$ takes no secret. Replacing $r$ by $\tilde{r}$ therefore moves its mean by at most $\epsilon$ in each case, and makes the two cases identical. This accounts for $2\epsilon$.

For the second term, fix $\sigma$ and define, for every possible guess $j$,

```math
\phi_j(v)=\mathbb{E}\,1[\gamma_0=j]\,(D_0-D_1),\qquad Z_j=\mathcal{L}_r\phi_j-\mathcal{L}\phi_j.
```

The rest of the difference is $\mathbb{E}Z_g$, and $Z_g^2\le\sum_jZ_j^2$. Run the process twice from $\sigma$. In run $i$, a fair sign picks $`\mathcal{L}_r`$ (plus) or $\mathcal{L}$ (minus), the guess is $\gamma_i$, and we finish with both verdicts to get $w_i=\pm2(D_0-D_1)$. Then $`\mathbb{E}\,w_i1[\gamma_i=j]=Z_j`$, so

```math
\sum_jZ_j^2=\mathbb{E}\,w_1w_2\,1[\gamma_1=\gamma_2].
```

This statistic lies in $[-4,4]$ and is computed from $(m,r)$ alone, so replacing $r$ by $\tilde{r}$ moves its mean by at most $8\epsilon$. Afterwards Lemma 1 bounds the mean by $`\lambda^2\,\mathbb{E}\sum_j\phi_j^2\le\lambda^2`$. Jensen's inequality gives $\vert\mathbb{E}Z_g\vert\le\sqrt{\lambda^2+8\epsilon}$.

For the bound with $\beta$, let $`\gamma^{*}`$ be the guess in a further run under $\mathcal{L}$. The bit computed with $`\gamma^{*}`$ in place of $g$ takes no secret, and accounts for $2\epsilon$ as $D_1$ did. The rest is $`\mathbb{E}\,1[g\ne\gamma^{*}]\,(Z_g-Z_{\gamma^{*}})`$, which Cauchy–Schwarz bounds by $`(2\beta\,\mathbb{E}\sum_jZ_j^2)^{1/2}`$. ∎

*Proof of Theorem 1.* When the rule accepts, $`R+\Lambda_{\mu}R'=\tau^{*}f`$, so the output is right.

For privacy, make the sessions ideal one at a time, in the order of their first messages, and regard all the others as part of the process. Let $\sigma$ be the state before step 3, and put $`g=\tau^{*}r-o`$ and $`\gamma_0=\gamma-\tau^{*}\delta`$. Then $\gamma_0=g$ exactly when $`R=\tau^{*}\bar{r}`$. At a cost of $\nu$ in each game, the verdict is "equal, and the predicate holds", and the output follows from the need and the advice. Lemmas 1 and 2 now apply. The circuits against which the box must hide include the other clients, the advice, $`\tau^{*}\delta`$, the predicate and $\mathrm{out}$. ∎

An honest server meets an abort with probability at most $\epsilon_c+\nu$. The term $\beta$ improves the bound for a server that seldom causes aborts: the $n$ square roots sum to at most $\sqrt{2n(\bar{\beta}+n\nu)(\lambda^2+8\epsilon)}$, where $\bar{\beta}$ is the sum of the ideal clients' abort probabilities, each in its own hybrid. Several tables read under one secret count as one table, provided that all of $y$ arrives before step 3.

### Three families of subspaces

**(a) Separate queries.** The client has $Q$ queries $f_i$ to a matrix $M$. It draws $J$ uniform vectors $`r'_j`$, shared by all of them, and sends $`\delta_i=f_i-r_i-\sum_j\mu_{ij}r'_j`$. A nonzero component $z_i$ would have to be orthogonal to every $`r'_j`$, so $\lambda^2=p^{-J}$. If each $`r'_j`$ is instead a tensor product of two uniform vectors, $\lambda^2\le(2/p)^J$.

**(b) One upload for $Q$ rows.** Give the rows $M_i$ distinct labels $\alpha_i\in F$, so that there are at most $p$ rows, and let the table return the power sums $`\tau(f)_j=\sum_i\alpha_i^jf_iM_i`$ for $`j<Q`$. If $f$ selects $Q$ rows, the client recovers them by solving a Vandermonde system. Draw $r'$ uniformly with nonzero entries, let $\mu$ be a polynomial of degree below $J$, and put $`L_{\mu}r'=(\mu(\alpha_i)r'_i)_i`$. Then $R'$ consists of $Q+J-1$ power sums.

Here $z\perp S(r')$ says that $`(z_ir'_i)_i`$ lies in a code of distance $J+1$. That is impossible if $z$ has smaller weight. Otherwise, fixing $r'$ outside $J$ places of the support of $z$ leaves at most one solution. So $\lambda^2\le(p-1)^{-J}$.

**(c) Polynomials.** This family will serve for keywords. The table's entries $`P_{b,a}`$ are polynomials over $F$ of degree below $T'$, the query's entries $f_a$ have degree below $T=3Q+4$, and $`\tau(f)_b=\sum_{a\le k}P_{b,a}f_a`$. A need fixes $f$ modulo a product $V$ of at most $Q$ distinct irreducible cubics. Each $`r'_j`$ is a vector of uniform polynomials of degree below 3, and $`L_{\mu}r'=\sum_j\mu_jr'_j`$ with $\deg\mu_j\le T-3$.

Write each $z_a$ as the trace form of some $`\hat{z}_a\in F[X]/V`$. Then $z\perp S(r')$ exactly when $`\sum_a\hat{z}_ar'_{j,a}=0`$ for all $j$. Modulo a cubic at which some $`\hat{z}_a`$ is nonzero, each sum is uniform in a field of $p^3$ elements. So $\lambda^2\le p^{-3J}$.

### Why each detail is there

Each of these changes to our protocol lets a server back in. The attacks in the first item, and the two shifts in the last, are among our [runs of the prototype](../../code/delivery/abort-safe-linear-pir/box/lies.out).

- If $r'$ is known before step 2, the server picks $z$ orthogonal to it. If $\mu$ is revealed, the server cancels the term $`\mu\,z\cdot r'`$ itself. Either way the abort tests $z\cdot f$ again.
- If the client decrypts under $s$ an answer that was sent after $\delta$, the leak also returns. We [show this](../../code/delivery/abort-safe-linear-pir/experiments/malleable_box.out) for an *ideal malleable box*, which hides $r$ perfectly but lets the server make the client decrypt any function of $r$ that it chooses.
- If $R'$ goes untested, outputs can be false. Where rows check themselves (Lemma 4), a server that uses $\tau+\tau_0$ can instead test $\tau_0f$.
- If a session is replayed from a copy of the client's memory, every guarantee goes. Two shifts on one mask expose the queries, and known challenges let false outputs pass.

### What the square root costs

At the parameters of Section 5, $\lambda+2\nu$ is below $2^{-38.5}$ for an ideal hash, leaving aside the hash terms of Section 4 and the $\epsilon$ that Lemma 5 adds to $\nu$. Against a powerful server it is $\sqrt{8\epsilon}$ that matters.

To bound $\epsilon$ for a lattice box, replace everything in $m$ and $r$ that was made under a secret by uniform values, one secret at a time, and then go back with $\tilde{r}$ in place of $r$. That costs two lattice advantages for each secret, and [the prototype's sessions](../../code/delivery/abort-safe-linear-pir/box/bytes.out) have one to eight secrets. Each advantage is taken at four runs of the system, or at two in Lemma 6, where the term is $\sqrt{4\epsilon}$. Redrawing divides $\epsilon$ by the probability that uniform samples avoid $q-1$, since a reduction can answer a bad draw by running $\mathrm{Gen}$ itself. In our sessions a uniform draw is bad with probability [below $2^{-34}$](../../code/delivery/abort-safe-linear-pir/models/side_terms.out).

An estimate of $\kappa$ bits for a lattice instance does not say how the advantage grows with the work $W$. We take two readings: that the advantage is at most $W/2^{\kappa}$, and that its square is. For circular keys this is an assumption about those keys and the samples together. The core-SVP estimate for our instance gives $\kappa=112.7$ classically and $102.3$ quantumly (Section 5). If one run costs $2^{64}$, the bound per session [comes to](../../code/delivery/abort-safe-linear-pir/models/error_terms.out) the following.

| Server | $\kappa$ | Advantage at most $W/2^{\kappa}$ | Its square at most $W/2^{\kappa}$ |
| --- | --- | --- | --- |
| Classical | 112.7 | $2^{-21.4}$ to $2^{-19.9}$ | $2^{-9.7}$ to $2^{-8.2}$ |
| Quantum | 102.3 | $2^{-17.1}$ to $2^{-15.6}$ | $2^{-7.8}$ to $2^{-6.3}$ |
| Classical, for an instance of 128 bits | 128 | $2^{-29.0}$ to $2^{-27.5}$ | $2^{-13.5}$ to $2^{-12.0}$ |

Each bit added to $\kappa$ or removed from the server's work improves the bound by half a bit on the first reading and by a quarter on the second. No such square root arises when a scheme checks ciphertexts before decrypting.

The per-session terms add up. For our instance and a classical server, Theorem 1 therefore becomes vacuous after roughly a million sessions on the first reading, and after several hundred on the second, which is [about 70 to 200 days](../../code/delivery/abort-safe-linear-pir/models/side_terms.out) for a wallet with four sessions a day. For a quantum server the counts are 51,000 to 145,000 and 80 to 230.

The same program computes the cost of a run at which the bound for one session reaches 1/2, with one hash query for each unit of work. Classically it is $2^{101}$ to $2^{104}$ on the first reading and $2^{92}$ to $2^{98}$ on the second, below the $2^{128}$ of [profile P1](../../conventions.md#profiles-p1-and-p2). Quantumly it is $2^{83}$ to $2^{84}$ on either reading, because the collision term of Section 4 takes over there.

### Seeds and samplers

The bound on $\epsilon$ takes $A$ and the public parts of the packing keys to be uniform. The prototype expands them from one 32-byte seed. Either we assume that the box hides with that expansion, or we model it as a random oracle that the reduction programs at the start. That loses no advantage, but the reduction must answer the oracle's other queries. Let $T_H$ be their number. For classical queries the reduction keeps a table, so sizes are best read as time on a machine with random access.

For quantum queries the forward and backward run of Lemma 6 makes up to $2T_H$. [Simulating them perfectly](../quantum-proofs/quantum-oracle-kit.md#k6-reductions) takes $16T_H^2$ field multiplications, which [passes](../../code/delivery/abort-safe-linear-pir/models/side_terms.out) $2^{102.3}$ at about $T_H=2^{49}$. So the quantum row of the table needs one more assumption, and any of three will do. The box may hide with the expansion. A pseudorandom function that resists quantum queries may supply the oracle, and its advantage then adds to each lattice advantage. Or the lattice problem may stay hard for distinguishers with a random oracle of their own, as in [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916).

Two more terms add outside the square root, in each game. A client may derive its secrets, errors, $f$ and $\mu$ from secret 256-bit seeds, through a random oracle. For $n_s$ seeds that costs $T_Hn_s2^{-256}$, or $2T_H\sqrt{n_s}\,2^{-128}$ for quantum queries, apart from seeds that coincide ([K3a](../quantum-proofs/quantum-oracle-kit.md#k3-closed-points)). A sampler's statistical error counts once for each draw. The prototype's sampler of errors cuts off a tail of [mass $2^{-193}$](../../code/delivery/abort-safe-linear-pir/models/side_terms.out) and settles close calls with 224 bits, so we estimate its error at below $2^{-180}$ per draw.

## 4. Checks

Each check below opens parts of a Merkle tree. Its error is stated without the *hash terms*, which must be added: the probability of finding a collision and, for a server-made root, of opening a leaf that was not read off the oracle. They join $\nu$. Take an ideal hash with 256-bit digests, and let a run make $T_H$ queries, counting the clients' and no fewer than it takes to build the tree. For classical queries the terms are at most $T_H^22^{-257}$ and $T_H^22^{-256}$, together [below $2^{-127}$](../../code/delivery/abort-safe-linear-pir/models/side_terms.out) at $T_H=2^{64}$. For quantum queries a collision has probability at most [$\frac{8}{3}T_H^32^{-256}$](../quantum-proofs/quantum-oracle-kit.md#one-query-at-a-time), which is $2^{-62.6}$ there. Neither changes the table of Section 3.

Server-made roots need a *proximity gap*, which says that a random combination of words far from a code is itself far. Take a Reed–Solomon code of length $N$ and distance $d$ over a field $K$, and let $`d'<d/2`$. The code may be *interleaved*, with several codewords side by side and one error counted per position. Call some words *jointly far* if there is no set of $d'$ positions outside which they all agree with codewords.

**Fact (proximity gap).** A uniform $K$-linear combination of jointly far words is far, except with probability $N/\vert K\vert$.

*Proof.* An interleaved code is a Reed–Solomon code over an extension of $K$. By Theorem 4.1 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654), if more than $N$ points of a line lie within a radius below $d/2$ of the code, then the whole line agrees with codewords outside one set of that size. So if the span contains a far word, every line in its direction has at most $N$ close points, which proves the claim. If it contains none and $\vert K\vert>N$, consider the lines through the farthest word of the span. They put every word's errors among that word's own, so the words were not jointly far. ∎

### Opening columns

The simplest check encodes each row of the table. A combination of rows then encodes to the same combination of codewords, which the client can test at a few positions. This is the test for interleaved codes of [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608) (Section 4.1), with the secret $\bar{r}$ tested beside the public $r'$.

**Lemma 3 (coded rows, any root).** Use family (a) with uniform $r'$. Encode each row of $M$ by a Reed–Solomon code of length $N\le p$, distance $d$ and generator matrix $\Gamma$, and let the root be a Merkle root of the columns $`W_{\xi}`$. Open $c$ random columns, and test for all $i$ and $j$ that

```math
(R_i\Gamma)_{\xi}=\bar{r}_i\cdot W_{\xi},\qquad(R'_j\Gamma)_{\xi}=r'_j\cdot W_{\xi}.
```

For any root and any $`d'<d/2`$, this check is exact with $\nu=N/p^J+(1-d'/N)^c+p^{-J}$, and all clients of the root see one table $`M^{*}`$. For a true root, $\nu=(1-d/N)^c$.

*Proof.* Let $W$ be the matrix of columns read off the oracle. The $`r'_j`$ together form one uniform vector over $`\mathbb{F}_{p^J}`$, drawn after $W$. If the rows of $W$ are jointly far, the advice has no table. Then $r'W$ is far except with probability $N/p^J$, and any answer passes with probability at most $(1-d'/N)^c$.

Otherwise $`W=M^{*}\Gamma`$ outside a set $B$ of at most $d'$ columns. The predicate is that $R'$ is true, no opened column lies in $B$, and the paths are valid. A false answer passes a column with probability at most $1-(d-d')/N$, or $1-d/N$ for a true root. True answers pass every column outside $B$. They pass the first opened column in $B$ only if a fixed nonzero vector is orthogonal to every $`r'_j`$, which has probability $p^{-J}$. ∎

### Opening cells

A column has a symbol for every row, and at 1 GB the opened columns make up [3.5 MB of a 4.1 MB session](../../code/delivery/abort-safe-linear-pir/box/bytes.out). If the table is encoded in both directions, the client can open small cells instead. We use the two-level test of [Bünz, Fenzi, Rothblum and Wang](https://eprint.iacr.org/2025/2065) (their Sections 2.1 and 2.2). To *fold* an array is to sum it along an index with given weights.

Index the rows of $M$ by $(i,h)$ with $`h<k_1`$, and its columns by $(h',i')$ with $`h'<k_2`$. Take two Reed–Solomon codes $[N_j,k_j,d_j]$ on points of $F$ that are fixed with the root, and put $\zeta_j=d_j/N_j$. Encoding along $h$ by the first code gives an array $M(\xi)$ at each point $\xi$. Encoding that along $h'$ by the second gives cells $C(\xi,\xi')$, each an array over $(i,i')$. The root covers the cells. With weights from a field $K\supseteq F$, the check runs as follows.

1. The client draws weights $\eta_2$ for $h'$ and $\eta_1$ for $i'$, and puts $\eta=\eta_2\otimes\eta_1$. The server sends $\pi=M\eta$. The test is $R\cdot\eta=\bar{r}\cdot\pi$, and likewise for $R'$. It remains to check $\pi$, which involves no secret.
2. The client draws one vector of weights $\theta$ for $i$, and $c$ independent points $\xi$. For each, the server sends $`\pi'_{\xi}\in K^{k_2}`$, the fold of $M(\xi)$ by $\theta\otimes\eta_1$. The test is $`\eta_2\cdot\pi'_{\xi}=\Phi(\xi)`$, where $\Phi$ encodes $\sum_i\theta_i\pi_i$.
3. For each of these samples the client draws a fresh $\xi'$, and the server opens the cell. The test is that $(\theta\otimes\eta_1)\cdot C(\xi,\xi')$ equals the encoding of $`\pi'_{\xi}`$ at $\xi'$.

Decoding each level to half its distance, as those sections do, shows that a sample catches a lie with probability $\zeta_1\zeta_2/4$. We can nearly double this by weighting each $\xi$ by how cleanly its cells decode, as in Forney's generalized minimum distance decoding. The authors' Section 2.3 reaches a higher probability with more rounds, and Theorem 8.1 of [Bootle, Chiesa and Groth](https://eprint.iacr.org/2020/1426) reaches ours for a related test.

**Lemma 3' (two levels, any root).** For family (a), any root and any integer $l\ge1$, this check is exact with

```math
\nu=\left(1-\frac{\zeta_2(\zeta_1-1/l)}{2}\right)^c+\frac{3lN_1+2c(N_2+1)+3}{\vert K\vert}.
```

*Proof.* Read the cells off the oracle. A cell that cannot be read counts as 0, and fails if opened. One fold of a word of length $N$ keeps a far word far, by the proximity gap, and keeps every error of a close word, in each case except with probability $N/\vert K\vert$. Following [Diamond and Gruen](https://eprint.iacr.org/2024/1351), we treat a tensor of weights one factor at a time.

*(1) A sample fails often unless $\Phi$ is close to the cells.* If $C(\xi,\cdot)$ has distance $`e_{\xi}<d_2/2`$ from the interleaved second code, decode it to $`U_{\xi}`$, and let $`\chi_{\xi}`$ be $`e_{\xi}/d_2`$ rounded up to a multiple of $1/(2l)$. Otherwise put $`\chi_{\xi}=1/2`$. Let $\Omega(\Phi)$ be the mean over $\xi$ of $`\chi_{\xi}`$ where $\Phi(\xi)$ is the full fold of $`U_{\xi}`$, and of $`1-\chi_{\xi}`$ elsewhere.

Consider a drawn $\xi$. Except with probability $2(N_2+1)/\vert K\vert$, sending the fold of $`U_{\xi}`$ as $`\pi'_{\xi}`$ fails at $`e_{\xi}`$ points $\xi'$, and sending anything else fails at $`d_2-e_{\xi}`$ or more. If nothing decodes, every $`\pi'_{\xi}`$ fails at $d_2/2$ or more. So a sample fails with probability at least $\zeta_2(\Omega(\Phi)-1/(2l))$. When $\Omega(\Phi)\ge\zeta_1/2$, this gives the first term of $\nu$.

*(2) At most one table is close.* Define $\Omega(M)$ in the same way, by whether $`U_{\xi}=M(\xi)`$. Two tables differ at $d_1$ or more points, and at each of these their contributions sum to at least 1. So at most one table, $`M^{*}`$, has $`\Omega<\zeta_1/2`$.

*(3) A close $\Phi$ is the fold of $`M^{*}`$.* Draw a threshold uniformly from $0,1/l,\ldots,(l-1)/l$, and erase each $\xi$ for which $`2\chi_{\xi}`$ exceeds it. Points that did not decode are always erased. The number of erasures plus twice the number of errors has mean $2N_1\Omega$. So if $`\Omega(\Phi)<\zeta_1/2`$, then in one of $l$ punctured codes the fold of $U$ lies within the unique decoding radius of $\Phi$. Except with probability $3N_1/\vert K\vert$ for each code, $U$ then decodes there to a table whose fold is $\Phi$ and whose $\Omega$ is the same. That table is $`M^{*}`$.

*(4) The answers are true.* A false $\pi$ gives the fold of $`M^{*}`$ with probability at most $1/\vert K\vert$. With the true $\pi$, a false answer passes with probability at most $2/\vert K\vert$. The predicate is that $`M^{*}`$ exists, $\pi$ and $R'$ are true, and the public tests pass. ∎

For a true root, $\nu=(1-\zeta_1\zeta_2)^c+3/\vert K\vert$, and the proof needs no oracle. Collisions aside, opened cells are true. A false $\pi$ makes $\Phi$ false, except with probability $1/\vert K\vert$, and so wrong at $d_1$ or more points $\xi$. There the server must send a false $`\pi'_{\xi}`$, whose encoding is wrong at $d_2$ or more points $\xi'$. Step (4) covers a true $\pi$. At the parameters of Section 5 the second term decides, and $\nu$ is [about $2^{-62}$](../../code/delivery/abort-safe-linear-pir/models/side_terms.out).

### Rows that check themselves

Under a true root, each row can carry its own Merkle path, and the client can verify just the rows that it decodes. This is the very check that leaked at the start. It becomes safe once $R'$ has been tested separately, because the rows are then right exactly when $R$ is.

**Lemma 4 (self-checking rows, true root).** Use family (a) or (b). Let $f$ select exactly $Q$ distinct rows, counting dummies with coefficient 0, so that $\tau f$ decodes to them bijectively. Let $\mathrm{Ver}(i,\cdot)$ accept $M_i$, or 0 for a dummy, and let any second accepted string yield a hash collision. Let a public test pass a false $R'$ with probability at most $\nu_0$. Accept if and only if that test passes and $\mathrm{Ver}$ accepts every row decoded from $`R+\Lambda_{\mu}R'`$. Then, collisions aside, the check is exact with $\nu=\nu_0$, and a pass gives true rows.

*Proof.* If $R'$ is true, then $`R+\Lambda_{\mu}R'-\tau f=R-\tau\bar{r}`$. ∎

The details matter. $\mathrm{Ver}$ must read every symbol and refuse second encodings, and an abort must drop all the rows. Otherwise the server can tamper in a way that only some queries notice, and distinguish them with advantage 1. There are two ways to test $R'$.

**By the server itself.** Use family (a) with $`r'_j=u_j\otimes u'_j`$, so that a row has two indices. Cut each row into blocks and encode each block at rate $\varrho$, to points $\xi$. Encode along the second row index at rate $\varrho'$, to points $\xi'$, and let the root also cover the cells $(\xi,\xi')$. In each of $c$ samples, the client draws $\xi$ and fresh weights that mix the blocks, and gets the mixed column at $\xi$ folded by each $u_j$. It tests that folding this by $`u'_j`$ gives the mixed $`R'_j(\xi)`$, and then tests it against the cell at a random $\xi'$. A lie survives only by luck at $\xi$, in the mixing or at $\xi'$, so

```math
\nu_0=\left(1-(1-\varrho)(1-\varrho')+\frac{1}{p}\right)^c.
```

**By a witness.** A *witness* here is another node that holds the table. After step 2 it gets $r'$ and returns a hash of $\tau'r'$, which takes work linear in the table. In this variant the witness also vouches for the root of the rows, in the same message. Since the root then arrives late, the table itself must be fixed by step 2. With several witnesses we need one to be honest, and any of them can force an abort.

### Keywords

A wallet often knows a keyword and no row number. It may be a *nullifier*, which marks a note as spent, or a *tag* that marks a payment as the wallet's own. The wallet wants to learn whether the keyword has appeared on chain, and at what position (block and leaf). Family (c) answers this from a table that only grows.

Cut the chain into *units* of 8 blocks. A hash, salted afresh for each *epoch* of 4,096 blocks, sends a keyword to an irreducible cubic, and the cubic to one of its zeros $x$ and one of $k$ bins $a$. The zero lies in $`\mathbb{F}_{p^3}`$, as do the values of polynomials there, and with our $p\approx2^{15.9}$ that field has about $2^{47.7}$ elements. For unit $b$, the polynomial $`P_{b,a}`$ takes at each of its keywords' zeros a pad from this field plus the 19-bit position. The pad is a hash of the keyword and the unit's last header.

To look up keywords with zeros $x_i$ and bins $a_i$, the client requires $f(x_i)$ to be the unit vector at $a_i$. Then $`(\tau f)_b(x_i)=P_{b,a_i}(x_i)`$. The function $\mathrm{out}$ subtracts the pad, and keeps the result if it is a position. One upload serves all the units of an epoch, and none is ever rebuilt.

Public lists under the root hold the exceptions: keywords that overflow a bin or land on a cubic already in use, and repeats. They also hold the map from positions to records. Each overflowing keyword costs every reader 11 bytes, and an attacker can aim one at a full bin with about $k$ hashes.

In a session of 36 units, an absent keyword yields a false position with probability $36\cdot2^{19}/p^3\approx2^{-23.5}$, and the server can compute that position. So if the client goes on to fetch records by reads that are not abort-safe, it exposes a present keyword with certainty and an absent one at that rate, whatever $J$ is. It avoids this by reading a padded number of records under Lemma 4. Or, if clients need only membership, the root can cover a table that stores each keyword's pad with no position. The client then accepts just one value per unit, and a false positive has probability $36/p^3\approx2^{-42.5}$.

These rates are for one keyword, fixed before the units' headers, with the pad from a random oracle. For 16 keywords they [become](../../code/delivery/abort-safe-linear-pir/models/side_terms.out) $2^{-19.5}$ and $2^{-38.5}$, and a miner who chooses among several last headers multiplies that unit's share by their number. A position of 19 bits allows $2^{19}$ keywords in a unit, or about 200 payments per second at the load of Section 5, and each further bit doubles the first rate.

The rates also leave out the lists. In our prototype the 11 bytes of an entry hold a salted 64-bit hash of the keyword and a position. An attacker who tries $T_H$ keywords under the epoch's salt matches a target's hash with probability $T_H2^{-64}$, or about $4T_H^22^{-64}$ with quantum queries, and gets the match listed by filling its bin. The classical term passes $2^{-42.5}$ at about $2^{21.5}$ hashes, and reaches 1 at the $2^{64}$ work of Section 3. Listing the whole 32-byte keyword removes the term, at 35 bytes per entry.

**Chained cells.** The commitment can grow with the table too. Evaluate each $`P_{b,a}`$ on a set $\Xi\subseteq F$. Write $a=(a_1,a_2)$ with $`a_2<16`$, and encode along $a_1$ at rate 1/8, to points $\xi'$. Each pair $(\xi,\xi')$ has a hash chain, which absorbs one cell of 16 symbols per unit. The root covers the chains' heads, and the names and sizes of all tables.

The client draws $c$ distinct points $\xi$, each with weights $\omega_b$, and gets $`\pi=\sum_b\omega_b(P_{b,a}(\xi))_a`$ for each. It tests that $\sum_b\omega_bR_b(\xi)=\pi\cdot\bar{r}(\xi)$, and likewise for $R'$. It then draws a $\xi'$ for each $\xi$, gets the cells, the chain's earlier value and a path, and tests the encoding of $\pi$ against them.

This check needs more care than the others. A server can answer truly but falsify $\pi$ in one sample, and then whether it passes depends on $\bar{r}(\xi)$, which the rule of Section 2 does not allow. The four spare coefficients in $T=3Q+4$ deal with this, by making $\bar{r}$ uniform at any four points. With none to spare, a false $\pi$ can [pass for one bin and fail for the others](../../code/delivery/abort-safe-linear-pir/experiments/false_sums.out).

**Lemma 5 (chained cells, true root).** Use family (c), and put

```math
\nu_1=\left(1-\frac{7}{8}\left(1-\frac{T+T'}{\vert\Xi\vert}\right)+\frac{1}{p}\right)^c,\qquad\lambda'=\lambda\sum_{i=0}^{4}\left(\frac{c}{8p}\right)^{i/2}.
```

Collisions aside, a false output passes with probability at most $\nu_1$. For ideal clients that run this check, the bound of Theorem 1 holds with $\nu=\nu_1+p^{-4}8^{-5}+\epsilon$ and with $\lambda'$ in place of $\lambda$.

*Proof.* Collisions aside, the cells that pass their chains and paths are the true ones. Let $e_u\in F^k$ be the error in the $\pi$ of sample $u$, and let $I$ be the set of samples with $e_u\ne0$. The server fixes $I$ before the points $\xi'$ are drawn. The encoding of a nonzero $e_u$ vanishes at fewer than one eighth of the $\xi'$, so the samples in $I$ pass their cells independently, each with probability at most $1/8$.

*(1) False answers.* Suppose that $R$ or $R'$ is false. Some entry then differs from the true one by a nonzero polynomial of degree below $T+T'$, which is fixed before the check begins. A sample can lie outside $I$ and pass only if its $\xi$ is a zero of that polynomial, or if its weights cancel the differences, which has probability $1/p$. So given the points, all samples pass with probability at most $`\prod_ux(\xi_u)`$, where $x$ is 1 at the zeros and $1/8+1/p$ elsewhere. By Maclaurin's inequality, the mean of this product over sets of $c$ distinct points is at most the $c$-th power of the mean of $x$, and so at most $\nu_1$. This holds in both games.

*(2) True answers.* If $R$ and $R'$ are true, the client accepts exactly when a predicate of the transcript and the table holds, and $`e_u\cdot\bar{r}(\xi_u)=0`$ for all $u\in I$. The predicate says that $R'$ is true, and that its tests, the cells and the paths pass. Let $W$ be the indicator that the predicate holds, that these equations hold and that $\vert I\vert\le4$. Let $E$ be the same event with $\vert I\vert>4$. Except with probability $\nu_1+\Pr[E]$, the client accepts exactly when $R=\tau\bar{r}$ and $W=1$.

The event $E$ is computed from $m$, $r$ and one run of the system, without $s$. So at a cost of $\epsilon$ we may take $r$ uniform and independent of $m$. Then the values of $\bar{r}$ at any four points of $\Xi$ are uniform given the server's view. In the ideal game, $\bar{r}=r+\delta$ is itself uniform given that view. In the real game, $\delta$ is independent of $(f,\mu,r')$, and $`\bar{r}=f-L_{\mu}r'`$, where each $f_a$ is a fixed polynomial plus $V$ times a uniform one with at least four coefficients, and $V$ has no zero in $F$. The equations for the first four samples of $I$ thus hold with probability $p^{-4}$, and five samples pass their cells with probability at most $8^{-5}$. This gives $\nu$.

*(3) The late guess.* We repeat the proofs of Lemma 2 and Theorem 1 for this verdict. Draw the points $\xi_u$ in advance and make them part of $\sigma$, to be shown to the server when the check begins. Let $D_0$ and $D_1$ be the outputs after a pass and after an abort. The bit is $`D_1+1[\gamma_0=g]\,W\,(D_0-D_1)`$, and $D_1$ accounts for $2\epsilon$ as before. Put

```math
\phi_{j,I}(v)=\mathbb{E}\,1[\gamma_0=j,\ \text{the false samples are }I]\,W\,(D_0-D_1),\qquad Z_{j,I}=\mathcal{L}_r\phi_{j,I}-\mathcal{L}\phi_{j,I},
```

and $`Z_j=\sum_IZ_{j,I}`$, over the sets $I$ of at most four samples. These functions now depend on $r$, but not on $s$. The double run of Lemma 2 evaluates $W$ from $r$ in both runs, and gives $\sum_jZ_j^2$ as the mean of one statistic of $(m,r)$ with values in $[-4,4]$. So we replace $r$ by a uniform vector once, at a cost of $8\epsilon$, and it remains to show that the mean is then at most $\lambda'^2$.

Write $\Vert X\Vert^2$ for the mean of $\sum_jX_j^2$ over $\sigma$ and a uniform $r$. Fix $I$ and $\sigma$. The function $`\phi_{j,I}`$ reads $r$ only through its values $\rho$ at the points of $I$. For a fixed function $\phi$, the difference $`\mathcal{L}_r\phi-\mathcal{L}\phi`$ depends only on $r$ modulo $V$, since $f$ is uniform in its class. By the Chinese remainder theorem, $r$ modulo $V$ is uniform given $\rho$, because $\deg V+4\le T$. So Lemma 1 applies for each $\rho$. Moreover, $`\sum_j\phi_{j,I}^2`$ is at most the probability, given $v$ and $\rho$, that the false samples are $I$ and $W=1$. Hence $`\Vert Z_{\cdot,I}\Vert^2\le\lambda^2b_I`$, where $b_I$ is the probability of that event for uniform $r$ and $\delta$.

As in step (2), the $b_I$ with $\vert I\vert=i$ sum to at most $(8p)^{-i}$. There are at most $c^i$ such sets, so by Cauchy–Schwarz their square roots sum to at most $(c/8p)^{i/2}$. The triangle inequality gives $`\Vert Z\Vert\le\sum_I\Vert Z_{\cdot,I}\Vert\le\lambda'`$. ∎

With $(T+T')/\vert\Xi\vert=1/8$ and $c=20$, we [compute](../../code/delivery/abort-safe-linear-pir/models/keyword_bytes.out) $\nu_1=2^{-41.9}$ and $`\lambda'<1.007\lambda`$. The root does have to be true. A server could commit to one table at half of the points $\xi$ and to another at the rest, and then either table would pass with probability about $2^{-20}$.

### Quantum servers

Lemma 2 runs the server twice from one state, and a quantum state cannot be copied. But a quantum reduction can run the server forward and then backward. The advantage becomes an amplitude, and measuring squares it.

**Lemma 6 (quantum servers).** Let the state $\sigma$ have a classical part, which alone enters $g$ and the distributions of $v$, and a quantum part, of which one copy $\Psi$ is available. If the box hides within $\epsilon$ against quantum circuits of twice the size, the difference in Lemma 2 is at most $2\epsilon+\sqrt{\lambda^2+4\epsilon}$. Any error in preparing uniform ancillas adds under the square root. So Theorem 1 holds for quantum servers under a true root, with the check of Lemma 3, 3' or 4, if $r'$ and the challenges are sent in full and not as hashed seeds.

*Proof.* Fix the classical part and purify $\Psi$. Let the unitary $`\mathsf{V}_v`$ run the process up to its guess. Let $\Pi_j$ project on the guess $j$, whose register is afterwards used only as a control. Let $`\mathsf{P}_0`$ and $`\mathsf{P}_1`$ project on the output being 1 when the process is told "equal" and "not equal". Put

```math
\mathsf{M}_j=\mathsf{V}_v^{*}\Pi_j(\mathsf{P}_0-\mathsf{P}_1)\mathsf{V}_v,\qquad\mathsf{Z}_j=(\mathcal{L}_r-\mathcal{L})\mathsf{M}_j.
```

As before, $D_1$ accounts for $2\epsilon$, and the rest is $`\mathbb{E}\langle\Psi,\mathsf{Z}_g\Psi\rangle`$.

Prepare ancillas in uniform superposition over the choice of distribution, its randomness and the verdict. Apply $`\mathsf{V}_v`$, copy the guess out, reflect by $1-2\mathsf{P}$ for that verdict, and undo $`\mathsf{V}_v`$. Apply a sign for the distribution and one for the verdict, and undo the preparation. Between all-zero ancillas, this circuit acts as $`\mathsf{B}=-\frac{1}{2}\sum_j\vert j\rangle\mathsf{Z}_j`$, so $`\Vert\mathsf{Z}_g\Psi\Vert\le2\Vert\mathsf{B}\Psi\Vert`$.

Now $\Vert\mathsf{B}\Psi\Vert^2$ is the probability of measuring all-zero ancillas, and the circuit does not use $s$. So replacing $r$ by $\tilde{r}$ moves its mean by at most $\epsilon$. Afterwards Lemma 1, applied to each coordinate, gives $`4\,\mathbb{E}\Vert\mathsf{B}\Psi\Vert^2\le\lambda^2`$. ∎

**Seeds.** Suppose that the clients send $n_s$ fresh 256-bit seeds in all, expanded by a random oracle that gets $T_H$ queries from all parties, with rejection sampling so that the values are uniform. First resample the oracle at each seed when it is drawn. In each game this [costs](../quantum-proofs/quantum-oracle-kit.md#k3-closed-points) $T_Hn_s2^{-256}$ for classical queries and $2\sqrt{T_Hn_s2^{-256}}$ for quantum ones, plus $n_s^22^{-257}$. Then $r'$ and the challenges are fresh, and the proofs apply with each seed and its new outputs as part of $v$ or of the process's randomness. For a quantum server the rest of the oracle joins the classical part of $\sigma$. At $T_H=2^{64}$ and three seeds the quantum term [is](../../code/delivery/abort-safe-linear-pir/models/side_terms.out) $2^{-94}$. So Lemma 6 also covers seeds, but the reduction must then simulate a quantum oracle, at [the price given in Section 3](#seeds-and-samplers). Sending the vectors in full keeps that oracle out of the check.

## 5. A prototype

Our [prototype](../../code/delivery/abort-safe-linear-pir/) uses $p=61{,}441$, ring degree 2,048, a prime $`q<2^{53}`$, and secrets and errors of standard deviation 6.4. It is sized after YPIR, by [Menon and Wu](https://eprint.iacr.org/2024/270), and InsPIRe, by [Akhavan Mahdavi, Patel, Seo and Yeo](https://eprint.iacr.org/2025/1352). YPIR aims at 128 bits by the lattice estimator. The more conservative [core-SVP estimate](../../conventions.md#lattices) [gives our instance](../../code/delivery/abort-safe-linear-pir/models/error_terms.out) block size 386, or $2^{113}$ classical and $2^{102}$ quantum operations, against block size 423 for ML-DSA-44.

We pack ciphertexts as in InsPIRe and the same authors' [ReinsPIRe](https://eprint.iacr.org/2026/1934). The packing keys are *circular*: they encrypt functions of the secret under itself, so the box hides under an assumption of circular security. To rely on plain Ring-LWE alone, we can instead switch through six fresh secrets, which adds 0.47 MB to a read of one row. A [chi-square test](../../code/delivery/abort-safe-linear-pir/box/mask_law.out) on $2\cdot10^7$ entries finds the mask uniform, and independent of the low part that is sent.

**Sizes.** These are the [sizes of whole sessions](../../code/delivery/abort-safe-linear-pir/box/bytes.out) in kB, circular keys included, on random tables. Each entry has a table shape of its own, chosen to send few bytes, with [rows of 2 to 66 kB](../../code/delivery/abort-safe-linear-pir/models/sessions.out).

| Read | 64 MiB | 256 MiB | 1,024 MiB |
| --- | --- | --- | --- |
| One row, unchecked | 113 | 177 | 306 |
| One row, server-made root, Lemma 3 | 585 | 1,355 | 4,092 |
| One row, server-made root, Lemma 3' | 296 | 490 | 885 |
| One row, true root, Lemma 4 with no witness | 204 | 343 | 606 |
| 16 rows in family (a), unchecked | 940 | 1,697 | 3,212 |
| 16 rows in family (a), server-made root, Lemma 3' | 1,138 | 2,025 | 3,800 |
| 16 rows in family (b), unchecked | 306 | 521 | 953 |
| 16 rows in family (b), Lemma 4 with a witness | 384 | 659 | 1,330 |

The checked reads have $\nu\le2^{-40.3}$, with $`K=\mathbb{F}_{p^4}`$ in Lemma 3'. They use $J=5$ and $\lambda=2^{-39.8}$, except that Lemma 4 with no witness uses $J=6$ and $\lambda=2^{-44.7}$. All error terms are computed for the protocol at these parameters. The prototype serves to measure sizes and times, with fixed test seeds and code that is not constant-time.

The client sends $r'$ and its challenges as seeds, expanded by ChaCha20 with the seed as its key, which we model as a random oracle. Lemma 6 as stated takes them in full. For one row, that [adds](../../code/delivery/abort-safe-linear-pir/models/sessions.out) 4 to 6 kB under Lemma 4, where the $`r'_j`$ are tensors, and 28 to 189 kB under Lemma 3. So the smallest of these reads that Lemma 6 covers with no oracle in the check takes 208, 347 and 612 kB at the three sizes.

**Times and storage.** These are [medians of three runs](../../code/delivery/abort-safe-linear-pir/box/times.out) for one row of the largest table, on one core of an Intel Xeon 8375C at 2.9 GHz.

| One row of 1,024 MiB | Round trips | Server | Client | Making the root | Encoded table |
| --- | --- | --- | --- | --- | --- |
| Unchecked | 1 | 0.12 s | 2 ms | | |
| Lemma 3 | 3 | 0.25 s | 10 ms | 3 s | 2.3 GB |
| Lemma 3' | 5 | 0.40 s | 5 ms | 29 s | 5.4 GB |
| Lemma 4 with no witness | 4 | 0.30 s | 5 ms | 29 s | 4.4 GB |

The larger cost is preparation, and Lemma 4 must make its root again whenever the paths change. The server also keeps up to 0.5 GB of packing data, which takes 3 to 4 s to prepare. Serving 16 rows takes [up to 9 GB](../../code/delivery/abort-safe-linear-pir/box/bytes.out) of packing data, and family (b) keeps $Q$ copies of the table.

**Decryption failures.** From measured norms we [bound](../../code/delivery/abort-safe-linear-pir/box/noise.out) the probability of a failure by $2^{-50}$ per digit on random tables, and by $2^{-29}$ when every entry is $\pm30{,}720$ with a random sign. An answer in the table above has [$2^{12}$ to $2^{19}$ digits](../../code/delivery/abort-safe-linear-pir/models/sessions.out), so a union bound [gives](../../code/delivery/abort-safe-linear-pir/models/side_terms.out) $\epsilon_c\le2^{-31}$ and $2^{-10}$ per session. Both worst values come from a table of 176,128 rows without circular keys, taller than any above. At the heights of the largest reads of one row under Lemmas 3' and 4, the bound for entries of $\pm30{,}720$ is below $2^{-46}$ and $2^{-28}$ per session, or $2^{-30}$ and $2^{-20}$ without circular keys. The bound treats rounding errors as independent and uniform, and does not cover a table chosen to suit $A$. In a checked read a failure costs an abort, and the privacy bound of Theorem 1 has no term for it.

**Keywords.** Assume a steady 4.2 keywords per payment, and a session that covers 36 units, or six hours. At 10 and 100 payments per second, the table then holds 0.9 and 9.1 million keywords. Looking up 16 of them under Lemma 5, with $J=2$ and $\lambda=2^{-47.7}$, [takes](../../code/delivery/abort-safe-linear-pir/box/bytes.out) 313 and 725 kB, against 205 and 461 kB unchecked in the same format. An unchecked client could choose a leaner format, with points of $F$ in place of cubics, for which we [compute](../../code/delivery/abort-safe-linear-pir/models/degree_one_points.out) 151 and 447 kB.

These figures leave out the records and the map that leads to them, the unit still open, epoch boundaries and deliberate overflow. At 11 bytes per keyword, one payment per second with its 4.2 keywords aimed at full bins would cost every reader [4.0 MB per day](../../code/delivery/abort-safe-linear-pir/models/keyword_bytes.out). With whole keywords in the lists, at 35 bytes per entry, we [compute](../../code/delivery/abort-safe-linear-pir/models/side_terms.out) 12.7 MB per day, and 323 and 730 kB for the two checked sessions.

A true root also has to come from somewhere: from signers, a second server, a proof, or work in every node. We conjecture that each of these sources allows another scheme with no square root in its bound. With two servers, for example, the client can do as well by comparing their answers.

**Lying servers.** We [ran](../../code/delivery/abort-safe-linear-pir/box/lies.out) linear lies, flipped bits and malformed roots against the prototype. With the whole protocol and the full number of samples, none produced a false output. A server that targeted one keyword identified it every time at $J=0$, while at $J=1$ and $J=2$ it caused an abort whatever the client asked. On an ideal malleable box with small $p$, a [search for the best nonlinear lie](../../code/delivery/abort-safe-linear-pir/experiments/malleable_box.out) found advantages up to about $0.7\lambda$, so the term $\lambda$ of Theorem 1 is nearly tight there.

**Lean.** The [Lean development](../../lean/delivery/abort-safe-linear-pir/) proves Lemmas 1 and 2, and the biases of families (a) and (c). It proves Theorem 1 from the hypotheses of exactness, bias and hiding, with ideal clients that run the check, for sessions interleaved by any schedule that is fixed in advance. Hiding is assumed against five explicit distinguishers, none of which runs any part of the system more than four times. It proves Lemma 3 against any server, for independent or distinct places, assuming the proximity gap for columns fixed before the shift and a bound on the probability that a false column passes its path. With an ideal malleable box, a true root and the parameters of the largest read under Lemma 3, it bounds every server's advantage in one session by $2^{-39}$ plus twice that probability. With no subspace, or with no check, the same game is lost. Adaptive schedules, Lemmas 3' to 6, the bias of family (b) and the terms for hashes and seeds are argued on paper, and the lattice box is outside the model.

## 6. Related work

Our starting point is Lemma 22 of [Chung, Kalai, Liu and Raz](https://eprint.iacr.org/2011/273): asymptotically, a random point of an encrypted plane stays pseudorandom after any one bit has leaked. [Corrigan-Gibbs and Kogan](https://eprint.iacr.org/2019/1075) (Appendix E.2) encrypt a random query and shift it later, for servers that follow the protocol. We take the double run from Theorem 3.2 of [Barak et al.](https://eprint.iacr.org/2011/088), and [Li, Ma, Quach and Wichs](https://eprint.iacr.org/2020/771) (Theorem 7.2) discuss how squared advantages bear on leakage. Lemma 1 is a form of small-bias masking, as in Theorem 5 of [Block, Gupta, Maji and Nguyen](https://eprint.iacr.org/2018/372). Our power sums follow [Choi et al.](https://eprint.iacr.org/2021/1199), and our witnesses the one-honest-server model of [Canetti, Riva and Rothblum](https://eprint.iacr.org/2011/518).

We conjecture that these tools, with Lemma 16 of Chung et al., already give Theorem 1 when the share $t$ is sent early, along with $y$. Allowing the late guess saves [1 to 5% of the bytes](../../code/delivery/abort-safe-linear-pir/models/sessions.out) for one row under a server-made root, and the self-checking rows of Lemma 4 need it.

[Chen, Huang, Laine and Rindal](https://eprint.iacr.org/2018/787) describe a one-bit leak through failures in keyword tables. [Colombo et al.](https://eprint.iacr.org/2023/297) define authenticated PIR with privacy under aborts, and achieve it in fewer bytes with two servers. They credit Kushilevitz and Ostrovsky (FOCS 1997) with first noting the leak and with suggesting Merkle trees for PIR, and their scheme for several servers fetches a row with its path, as Lemma 4 does.

[Ben-David, Kalai and Paneth](https://eprint.iacr.org/2022/1560) let one server prove properties of the table behind its answer, with no digest and without treating aborts. [Dietz and Tessaro](https://eprint.iacr.org/2023/1804) let a single server make the digest, by adding validation queries that the server cannot tell from real ones. [Falk, Mishra and Shtepel](https://eprint.iacr.org/2024/964) (Theorem 2) get a server-made root, one round and negligible error from any PIR scheme, by calling it many times. [Rathee, Lee and Popa](https://eprint.iacr.org/2025/1714) also check after decryption, with a fresh LWE secret to absorb the leak.

The other route is to check the ciphertexts, as [de Castro and Lee](https://eprint.iacr.org/2024/341) and the verifiable version of ReinsPIRe do. Both handle server-made digests. For an honest digest of a 1 GB table, Table 4 of ReinsPIRe reports 0.29 MB per read in one round trip, after 274 MB of setup from which the client keeps 6 MB. So it sends fewer bytes than Lemma 3' after [about 460 reads](../../code/delivery/abort-safe-linear-pir/models/sessions.out) of one table, and fewer than Lemma 4, which likewise trusts the root, after about 870. Masking and shifting suits a client that reads each table less often than that. Elsewhere in these notes, [private batch lookup](private-batch-lookup.md) treats batches of reads from one lying server, tied to block headers.
