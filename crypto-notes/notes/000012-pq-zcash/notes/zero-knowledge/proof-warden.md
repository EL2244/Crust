# An interactive warden against hidden messages in hash-based proofs

A zero-knowledge proof is full of random bytes, and a subverted prover gets to choose them. A signing device with malicious firmware can spell out its user's key, for an accomplice to read, in a proof that verifies and looks like any other. [Simmons](https://doi.org/10.1007/978-1-4684-4730-9_5) called this a *subliminal channel* (CRYPTO '83). It matters to a payment system in which [proving can be hired out](../../goals.md#r4) and [privacy should hold retroactively](../../goals.md#r19).

One remedy is to have someone else rerandomize the proof before it goes out ([Chapter 8](../../08-zero-knowledge.md)). A finished hash-based proof resists this, since changing one leaf changes the Merkle root, and with it every challenge. One can instead prove that one has seen a valid proof, as do the oblivious warden of [De Santis and Yung](https://eprint.iacr.org/2012/495) and the reverse firewalls of [Chakraborty et al.](https://eprint.iacr.org/2025/311) That takes recursion: the verifier has to run inside a circuit.

Here we rerandomize the proof while it is being made. We call the signer or prover who holds the witness the *maker*. A *warden*, who knows only the statement, exchanges seven messages with the maker and then assembles the proof itself, without learning the witness. The warden's output, the *release*, is honest or absent: the maker can stop a fresh honest proof from going out, but cannot change it. An eighth message turns the protocol into a 28 kB signature from a device that stores only its seed. The warden is then the *host*, the computer that drives the device.

## The idea

Suppose that a proof reveals a single value $w+r$, a secret under a random pad. The maker can choose $r$ to make this value anything it likes. A coin toss would stop that. The maker commits to $r$, the warden replies with a uniform *shift* $g$, and the maker must use the pad $r+g$. The new pad is uniform however $r$ was chosen, and the warden still does not know it. But how can the warden check that the maker really used it?

A hash-based proof can check this for itself. Let the witness and all the pads be coefficients of polynomials, committed by a Merkle tree over their values. Evaluation is linear, so shifting the pads shifts each leaf by an amount that the warden can compute. The maker therefore builds two trees, one before it sees the shift and one after. Wherever the proof opens the second tree, the warden has the first opened too, and checks that the two differ by the shift. Then it throws the first tree away.

That leaves the maker three other places to hide a message, or *mark*.

- **The answers to challenges.** We use a proof system in which the committed polynomials determine every answer, and any other answer is almost certain to be caught.
- **The digests on Merkle paths.** A path shows the roots of subtrees that nobody opens. At little risk, the maker could alter a leaf until such a root says what it wants. So the maker hands over only the roots of small subtrees, called *blocks*. The warden salts each of them and builds the rest of the tree itself. Where the proof opens part of a block, the warden checks all of it.
- **The opened positions.** The maker could try nonces until the nonce, or the positions derived from it, spell something. So the warden draws the nonce.

## What we prove

Our proofs cover classical attackers in the programmable random-oracle model. The link between maker and warden is private, and an honest warden has fresh, true randomness in every session.

Our running example is a proof of knowledge of a hash preimage, with $2^{14}$ gates and 256-bit digests. The table gives its error bounds against $Q$ oracle queries, where $\bar{Q}=Q+1{,}212$ adds those of a verifier or warden.

| Theorem | Guarantee | Error |
| --- | --- | --- |
| 1 | Against any maker, the release is honest or absent. | $2^{-129}+\bar{Q}2^{-206}+\bar{Q}^22^{-257}$ |
| 2 | A witness can be extracted from a proof that verifies. | $\bar{Q}2^{-129}+\bar{Q}^22^{-257}$ |
| 3 | An honest maker's sessions are zero-knowledge against any warden. | $A(Q+2^{12}A)2^{-256}$ for $A$ sessions |
| 4 | With eight messages, Theorems 1 and 3 hold for a maker that stores only a seed and may be rolled back. | The error of Theorem 3 grows by $Q2^{-256}+(Q+6C)^22^{-513}$ for $C$ calls to the maker |

The eighth message is a commitment by the warden to all its randomness, sent first. Without it, a warden that can roll the maker back once learns the witness (Proposition 10).

A maker can still signal by refusing. By aborting 1% of sessions, it can leak up to 0.081 bits per session (Corollary 8). That falls to 0.0145 if sessions run one at a time and each aborts with probability at most 1%, even given the maker's secrets, the oracle and the earlier sessions. The maker could also signal by its timing, which our model leaves out.

Used as a signature, the proof shows knowledge of a preimage of the public key. Assume that the seed is drawn honestly and that $Q$ work finds a preimage with probability at most $Q/2^{256}$. With an honest device and any host, our forgery bound reaches 1 at $2^{128.0}$ work, even after $2^{64}$ signatures (Corollary 11). With subverted devices and an honest host that runs one session at a time, the figure is at least $2^{127.6}$, provided that the host retries a session only from where it stopped, counts refusals over all devices and retires the key in time (Theorem 5). That means after six refusals if the key may sign $2^{20}$ times, after four for $2^{30}$, and after the first for $2^{64}$.

## What it costs, and where it stops

A session takes four round trips. [Our implementation](../../code/zero-knowledge/proof-warden/README.md) runs both protocols at full size, on a chain of BLAKE3 hashes. The [times](../../code/zero-knowledge/proof-warden/warden_times.out) are for one core of an Intel Xeon 8375C. They leave out the drawing of the warden's randomness, which takes the processor's RDSEED instruction 20 ms, 19 ms, 0.09 s and 0.75 s in the four rows. That randomness can be drawn ahead if it serves one session only, the maker sees none of it before it is sent, and nobody else ever sees more of it than the release shows.

| Protocol and circuit | Maker | Warden | Traffic | Release |
| --- | --- | --- | --- | --- |
| Eight messages, $2^{14}$ gates | 3.6 ms | 2.0 ms | 0.25 MB | 28 kB |
| Seven messages, $2^{17}$ gates | 17 ms | 4.9 ms | 0.22 MB | 81 kB |
| Seven messages, $2^{21}$ gates | 0.29 s | 0.06 s | 1.1 MB | 0.38 MB |
| Seven messages, $2^{25}$ gates | 5.2 s | 1.0 s | 10 MB | 4.5 MB |

In the first row the maker spends 15,000 hashes and 0.13M field products. For a small device we estimate that at 450 million cycles and 0.8 MB of memory, and the work doubles if the device caches nothing between messages. The verifier's work grows linearly with the circuit. So does the release, because our proof system ends by sending a whole polynomial.

A host that can make proofs has other options (Section G). The device can send an ordinary hash-based signature, and the host can prove that it has seen one. Proposition 15 analyzes this for a separate proof in our proof system. In practice the check fits inside the *wallet proof* that the host makes for each payment anyway, while the warden's 28 kB would come on top. With the main set of our [ladder hypertree](../signing/ladder-hypertree-signatures.md) as the signature, and on a different proof system, the whole wallet proof takes [0.20 s and 78 kB](../signing/ladder-hypertree-signatures.md#in-the-wallet-proof) on the same processor. The device signs in about 300 million cycles and 8.8 kB of memory.

The host can also re-prove a finished proof by recursion, which on a toy relation takes 0.22 s and 88 kB (Appendix G of [our unlinkable re-proofs](unlinkable-reproofs.md)). The warden is much faster than that at $2^{17}$ gates, or twelve compressions of BLAKE3, but for larger circuits its release is the longer one. Both options need just one message. So on cost the warden pays off for a host that cannot prove, and otherwise only for circuits of a few hash calls. As a signature it also has a stronger forgery bound against a subverted device than a 128-bit signature checked by the host (Section G).

The warden's signature asks a good deal of its users (Section F). The device has to prove, it holds the whole key, and the public key links signatures. A single fault in our signer, one flipped bit in a block root while it repeats an answer, reveals the key to the host. And the count of refusals is state that the host cannot rebuild, against our own goal that [no party keeps memory that matters](../../goals.md#r39). If a host keeps losing the count, by being restored or cloned, a subverted device can leak the key bit by bit (Proposition 14).

Two more limits apply to every use. The maker recognizes the release, so the warden does not [unlink a proof from its maker](../../goals.md#r18). And Theorems 2 to 5 do not carry over to a release that is verified inside a circuit, where the hash is no longer an oracle.

## A. Parameters and the code

The construction has the following parameters. The running example is the P1 *signer parameters* of Section F. Our [profile](../../conventions.md#security-bounds) P1 asks for an error of $2^{-128}$ in each round of the proof and 256-bit digests, and P2 for $2^{-256}$ and 384-bit digests.

| Parameter | Meaning | Running example |
| --- | --- | --- |
| $2^{\nu}$ | gates in the circuit | $2^{14}$ |
| $\kappa$, $\sigma$, $\ell$ | bits in a field element, a digest and a salt | 256, 256, 576 |
| $K$ | coefficients of each committed polynomial | 193 |
| $n$ | points at which it is evaluated | $2^{11}$ |
| $2^j$ | points in a block | 1 |
| $t$ | positions opened | 79 |
| $\gamma$ | bits of grinding, a proof of work done in drawing the positions | 0 |

**The field** is $F=\mathrm{GF}(2^{\kappa})$, where $\kappa=\delta_1\cdots\delta_a$ with $2\le\delta_u\le 4$. Put $`s_u=\delta_1\cdots\delta_{u-1}`$ and $a'=\sum_u(\delta_u-1)$. P1 has $\kappa=256$ and $a=a'=8$, and P2 has $\kappa=384$, $a=8$ and $a'=9$. Fix an $`\mathbb{F}_2`$-basis $`(\omega_i)_{i<\kappa}`$ of $F$ and its trace-dual basis $`(\omega_i^{*})`$, so that bit $i$ of $y$ is $`\mathrm{Tr}(y\omega_i^{*})`$. The map $y\mapsto y^{2^{-l}}$ is the inverse of $y\mapsto y^{2^l}$.

A tilde marks a multilinear extension, and $\mathrm{eq}(r,z)=\prod_i(1+r_i+z_i)$. We write $\mathrm{SD}$ for statistical distance and $\mathrm{KL}$ for relative entropy in nats.

**The code** is Reed–Solomon. A vector $f\in F^K$ is also the polynomial $`\sum_{i<K}f_iY^i`$. We evaluate it on a domain $`\mathcal{D}\subset F\setminus\{0\}`$ of $n$ points, where $n$ is a power of two and $n+1\le|F|/2$. The domain is divided into $N=n/2^j$ blocks of $2^j$ points. The rate is $\rho=K/n\le 1/2$, and we put

```math
\theta=1.05\sqrt{\rho},\qquad L=\frac{\theta}{\theta^2-\rho},\qquad\varepsilon_{\mathrm{mca}}=\frac{10.5^7n^2}{3\rho^{3/2}|F|}.
```

An honest prover commits to the values of a pair of polynomials. A cheating one may commit to any table $U:\mathcal{D}\to F^2$, so we need to know which pairs a table could stand for. Its *list* $\Lambda(U)$ is the set of pairs $c=(f,m)\in(F^K)^2$ with $c(p)=U(p)$ at $\theta n$ or more points. In the running example, that means agreeing at about a third of the points, and Lemma 1 allows at most 33 such pairs.

The verifier tests only a random combination of the two components. For a pair $y=(y_f,y_m)$ of scalars, vectors or functions, write $`[y]_{\lambda}=y_m+\lambda y_f`$. Testing the combination is enough, by the following case of Theorem 9.2 of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051), for lines and multiplicity 10. Part 2 of the theorem in [our short proof of correlated agreement](../short-proofs/johnson-correlated-agreement.md) gives a smaller exceptional set.

**Fact (mutual correlated agreement).** For every $U$ there is a set $\mathcal{E}(U)\subset F$ of density at most $`\varepsilon_{\mathrm{mca}}`$ with this property. Let $\lambda\notin\mathcal{E}(U)$ and $\mathcal{S}\subseteq\mathcal{D}$ with $|\mathcal{S}|\ge\theta n$. If $`[U]_{\lambda}`$ agrees on $\mathcal{S}$ with a polynomial of degree below $K$, then so does each component of $U$.

**Lemma 1 (the list).** (a) $|\Lambda(U)|\le L$. (b) Let $\lambda\notin\mathcal{E}(U)$ and $q\in F^K$, and let $\mathcal{S}$ be the set where $q$ and $`[U]_{\lambda}`$ agree. If $|\mathcal{S}|\ge\theta n$, there is $c\in\Lambda(U)$ with $`q=[c]_{\lambda}`$ and $U=c$ on $\mathcal{S}$.

*Proof.* (a) This is the Johnson bound. Two members of the list differ in a component, so their agreement sets share fewer than $\rho n$ points. Take $L'$ members, shrink each set to $\theta'n=\lceil\theta n\rceil$ points, and let $n_p$ count the sets that contain $p$. By Cauchy–Schwarz, $(L'\theta'n)^2/n\le\sum_pn_p^2\le L'\theta'n+L^{\prime 2}\rho n$. So $L'\le\theta'/(\theta^{\prime 2}-\rho)$, which decreases in $\theta'$.

(b) The Fact gives $c$ with $U=c$ on $\mathcal{S}$. Then $q$ and $`[c]_{\lambda}`$ agree on at least $\theta n\ge K$ points, so they are equal. $\square$

## B. A proof system with nothing to choose

An *interactive oracle proof* (IOP) is an interactive proof in which the prover also sends a long table, of which the verifier reads a few entries. The warden needs one with two properties. The prover's randomness must range over an additive group, so that the warden can shift it without knowing it. And once the table is fixed, the prover must have no choice of messages.

We assemble such an IOP from known parts. A *zerocheck*, the sumcheck protocol applied to a random combination of the gates, reduces the circuit to one linear claim about the witness bits. Its messages are hidden by one-time pads that are committed along with the witness, as in the work of [Frigo and shelat](https://eprint.iacr.org/2024/2010). A *ring switch*, an idea of [Diamond and Posen](https://eprint.iacr.org/2024/504), turns this into a claim about the field elements into which the bits are packed. Last, the prover sends a masked copy of its polynomial, which the verifier compares with the table at random points, as in the Ligero system of [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608).

### A small ring switch

The ring switch is the part that takes care to pad, so we start with it. A bit of a field element is a trace, which is a sum of $\kappa$ repeated squares. In $\mathrm{GF}(4)$, where $\kappa=2$, a linear claim about the bits of a vector $f$ therefore has the form

```math
\langle f,\Omega_0\rangle+\langle f,\Omega_1\rangle^2=v
```

for public vectors $\Omega_0$ and $\Omega_1$. The verifier can check only a plain inner product, so the square has to go. The prover sends $y=\langle f,\Omega_1\rangle+\pi$, where the pad $\pi$ is a coordinate of $f$. Squaring is additive in characteristic 2, so the claim splits in two:

```math
\langle f,\Omega_1\rangle+\pi=y,\qquad\langle f,\Omega_0\rangle+\pi^2=v+y^2.
```

The square that remains is that of the pad, and the prover can commit to it in advance, as another coordinate $\pi'=\pi^2$. Both claims are then linear in $f$, and a random challenge merges them. The pairs $(\pi,\pi^2)$ are closed under addition, which is just what the warden needs. A cheating prover might commit to a nonzero *offset* $\pi'+\pi^2$, and the protocol has to catch that too.

In a larger field the claim has $\kappa$ terms, and round $u$ divides their number by $\delta_u$. So eight field elements suffice for $\kappa=256$. [Klooß, Lai, Nguyen and Osadnik](https://eprint.iacr.org/2025/1220) prove claims about traces in a similar way in their lattice arguments, level by level along a tower of rings.

### The relation and the committed pair

The witness is $w\in F^{n_w}$, with bits $`w_{(u,i)}=\mathrm{Tr}(w_u\omega_i^{*})`$. The circuit has $2^{\nu}$ AND gates $`\iota\in\{0,1\}^{\nu}`$, with $\nu\ge 4$. The two inputs and the output of each gate are affine functions of the bits:

```math
A_{\tau}[\iota]=\sum_{u,i}M_{\tau}[\iota;u,i]\,w_{(u,i)}+a_{\tau}[\iota],\qquad\tau=1,2,3.
```

The $`M_{\tau}`$ are binary matrices, and the bit vectors $`a_{\tau}`$ are computed from the statement $x$, which also names the circuit and all parameters. Each bound below is for one set of parameters, fixed beforehand, and every party rejects a statement that names another. The relation is that $A_1[\iota]A_2[\iota]=A_3[\iota]$ for all $\iota$.

The prover commits to a pair $c=(f,m)\in(F^K)^2$. The polynomial $m$ will mask $f$ at the end. The coordinates of $f$ are:

- the *wires* $w$;
- masks $\alpha$ and $\beta$ for the two evaluations that end the zerocheck;
- the zerocheck's pads $`\dot{\mu}_{i,l}`$, for $1\le i\le\nu$ and $1\le l\le D_i$, where $D_i=2$ for $`i<\nu`$ and $`D_{\nu}=4`$;
- the ring switch's pads $`\pi_{u,i}`$ and $`\pi'_u`$, for $1\le u\le a$ and $`1\le i<\delta_u`$;
- the $b$ *top* coefficients, of $Y^k,\ldots,Y^{k+b-1}$, which hide the values that will be opened.

So $K=k+b$ with $k=n_w+2\nu+4+a'+a$, and we take $b=t2^j+2$. The offsets are $`o_u=\pi'_u+\sum_i\pi_{u,i}^{2^{is_u}}`$, and $`o_{a+1}=0`$.

A pair is *valid* for $x$ if its wires satisfy the relation and all its offsets vanish. Let $\mathrm{Coin}$ be the set of pairs with zero wires and zero offsets, which hold randomness and nothing else. Offsets are additive, so $\mathrm{Coin}$ is a group. For valid $c$, the coset $c+\mathrm{Coin}$ is the set of all valid pairs with the same wires. The honest prover draws its pair uniformly from that coset.

### The rounds

The messages below are defined for every pair $c$, valid or not, and we call them *canonical* for $c$. Let

```math
A'_1(Z)=\tilde{A}_1(Z)+Z_{\nu}(Z_{\nu}+1)\alpha,\qquad A'_2(Z)=\tilde{A}_2(Z)+Z_{\nu}(Z_{\nu}+1)\beta,\qquad\Psi=A'_1A'_2+\tilde{A}_3.
```

The masking terms vanish on the cube $`\{0,1\}^{\nu}`$, so the relation says exactly that $\Psi$ vanishes there.

1. **The table.** The prover sends the table $p\mapsto c(p)$ on $\mathcal{D}$, and receives a challenge $r\in F^{\nu}$.
2. **The zerocheck.** For $i=1,\ldots,\nu$, the prover forms the polynomial $`\sum_lH_{i,l}Y^l=\sum_{\iota\in\{0,1\}^{\nu-i}}\mathrm{eq}(r_{>i},\iota)\Psi(z_{<i},Y,\iota)`$, of degree at most $D_i$. It sends the padded coefficients $`\mu_{i,l}=H_{i,l}+\dot{\mu}_{i,l}`$ for $1\le l\le D_i$, and receives a challenge $z_i$. Put $`\chi_{i,l}=r_i+z_i^l`$. If $`z_{\nu}\in\{0,1\}`$ the masks would hide nothing, so the prover stops and the verifier rejects. Otherwise the challenges are *good*.
3. **One claim about bits.** The prover sends $`\hat{A}_1=A'_1(z)`$ and $`\hat{A}_2=A'_2(z)`$, and receives a challenge $\eta$. Its powers merge these two claims and the zerocheck's final claim into $`\sum_{l<\kappa}\langle f,\Omega_l\rangle^{2^l}=v`$, defined as follows.
   - Let $`\Theta[u,i]=\sum_{\tau=1}^3\eta^{\tau}\sum_{\iota}\mathrm{eq}(z,\iota)M_{\tau}[\iota;u,i]`$ be the weight of the bit $`w_{(u,i)}`$.
   - The vector $\Omega_l\in F^K$ has $`\sum_i\Theta[u,i]^{2^{-l}}\omega_i^{*}`$ at wire $u$. It is zero elsewhere, except that $\Omega_0$ has $`\eta z_{\nu}(z_{\nu}+1)`$ at $\alpha$, $`\eta^2z_{\nu}(z_{\nu}+1)`$ at $\beta$ and $`\eta^3\chi_{i,l}`$ at $`\dot{\mu}_{i,l}`$.
   - The value is $`v=\eta(\hat{A}_1+\tilde{a}_1(z))+\eta^2(\hat{A}_2+\tilde{a}_2(z))+\eta^3(\hat{A}_1\hat{A}_2+\langle\chi,\mu\rangle+\tilde{a}_3(z))`$.
4. **The ring switch.** For $u=1,\ldots,a$, write $s=s_u$ and $\delta=\delta_u$, and let $l$ range over the multiples of $\delta s$ below $\kappa$.
   - Put $`\phi_i=\sum_l\langle f,\Omega_{l+is}\rangle^{2^l}`$ for $`0\le i<\delta`$. The prover sends $`y_{u,i}=\phi_i+\pi_{u,i}`$ for $i\ge 1$, and receives a challenge $e_u=e$.
   - Replace $\Omega_l$ by $`\sum_{i<\delta}(e^{i+1})^{2^{-l}}\Omega_{l+is}`$. Then add to $\Omega_0$ the entries $e$ at $`\pi'_u`$ and $e^{i+1}$ at $`\pi_{u,i}`$.
   - Replace $v$ by $`e(v+\sum_iy_{u,i}^{2^{is}})+\sum_ie^{i+1}y_{u,i}`$.
5. **The mask.** Let $\Omega$ be the last $\Omega_0$, so that the claim is now $\langle f,\Omega\rangle=v$. The prover sends $v_m=\langle m,\Omega\rangle$, and receives a challenge $\lambda$.
6. **The opening.** The prover sends $`q=[c]_{\lambda}\in F^K`$ in the clear. The verifier makes the *sum check*, $\langle q,\Omega\rangle=v_m+\lambda v$. It then draws positions $J\in\mathcal{D}^t$, and checks that $`q(p)=[U(p)]_{\lambda}`$ for each $p\in J$, where $U$ is the table of step 1.

The *short messages* are those of steps 2 to 5. They come to $2\nu+5+a'$ field elements, which is 41 in the running example. A *prefix* is a list of short messages and challenges that ends just before one of the challenges $r,z_i,\eta,e_u,\lambda$.

By induction on $u$, every $\Omega_l$ with $l\ge 1$ is supported on the wires, and $\Omega$ vanishes on the top coefficients. So $\phi_i$ for $i\ge 1$ depends only on the wires, and no short message depends on the top of $f$ or $m$.

### The messages are unique

Soundness alone would say that a pair which passes is valid. The warden needs more: that every message was the canonical one.

**Lemma 2 (completeness and uniqueness).** (a) If $c$ is valid and the short messages are canonical, then $\langle f,\Omega\rangle=v$.

(b) For every pair $c$ and every prefix there is a set $`\mathrm{Bad}_c`$ of next challenges with this property: if $`[c]_{\lambda}`$ passes the sum check and no challenge is in $`\mathrm{Bad}_c`$, then $c$ is valid and all short messages are canonical for $c$. The set has density at most $\nu/|F|$ for $r$, where it is empty if $c$ is valid. It has density at most $4/|F|$ for $z_i$, $\eta$ and $e_u$, and at most $1/|F|$ for $\lambda$.

*Proof.* Fix $c$ and arbitrary messages. We follow the error in the verifier's claim from round to round, and show that once an error has appeared, only a few challenges can cancel it.

Let $`S_0=\sum_{\iota}\mathrm{eq}(r,\iota)\Psi(\iota)`$ and $`S_i=\sum_lH_{i,l}z_i^l`$. Splitting on the $i$-th variable gives $`S_{i-1}=H_{i,0}+r_i\sum_{l\ge 1}H_{i,l}`$. So $`S_i=S_{i-1}+\sum_{l\ge 1}\chi_{i,l}H_{i,l}`$, and $`\Psi(z)=S_{\nu}=S_0+\langle\chi,H\rangle`$. The errors are these.

- In the zerocheck, a message is wrong by $`\partial_{i,l}=\mu_{i,l}+H_{i,l}+\dot{\mu}_{i,l}`$. The running error starts at $\Delta_0=S_0$ and becomes $`\Delta_i=\Delta_{i-1}+\sum_l(r_i+z_i^l)\partial_{i,l}`$.
- The three claims of step 3 are wrong by $`\epsilon_1=A'_1(z)+\hat{A}_1`$, $`\epsilon_2=A'_2(z)+\hat{A}_2`$ and $`\epsilon_3=\tilde{A}_3(z)+\hat{A}_1\hat{A}_2+\langle\chi,\mu+\dot{\mu}\rangle`$. If $\epsilon_1=\epsilon_2=0$, then $`\epsilon_3=\Psi(z)+\langle\chi,\mu+\dot{\mu}\rangle=\Delta_{\nu}`$.
- Before round $u$ of step 4, the claim is wrong by $`E_u=v+\sum_{s_u\mid l}\langle f,\Omega_l\rangle^{2^l}`$, and at the end by $`E_{a+1}=v+\langle f,\Omega\rangle`$. Since $`w_{(u,i)}=\sum_l(w_u\omega_i^{*})^{2^l}`$ and squaring is additive, $E_1=\eta\epsilon_1+\eta^2\epsilon_2+\eta^3\epsilon_3$.
- Round $u$ splits the claim into parts, which are wrong by $`E^{(0)}=\phi_0+\pi'_u+v+\sum_iy_{u,i}^{2^{is}}`$ and $`E^{(i)}=\phi_i+\pi_{u,i}+y_{u,i}`$. Because $`E_u=v+\sum_{i<\delta}\phi_i^{2^{is}}`$, we get $`E^{(0)}+\sum_{i\ge 1}(E^{(i)})^{2^{is}}=E_u+o_u`$. The update rules give $`E_{u+1}=\sum_{i<\delta}e^{i+1}E^{(i)}`$.
- The sum check for $`[c]_{\lambda}`$ says that $`\langle m,\Omega\rangle+v_m+\lambda E_{a+1}=0`$.

For (a), $\Psi$ vanishes on the cube, so all these errors vanish in turn.

For (b), define $`\mathrm{Bad}_c`$ by the following table, and as empty when the condition fails.

| Challenge | Condition | Bad values |
| --- | --- | --- |
| $r$ | a gate is violated | the zeros of $S_0$, a nonzero multilinear polynomial in $r$ |
| $z_i$ | $`(\Delta_{i-1},\partial_i)\ne 0`$ | the zeros of $\Delta_i$, a nonzero polynomial in $z_i$ of degree at most 4 |
| $\eta$ | $\epsilon\ne 0$ | those with $E_1=o_1$, at most 3 |
| $e_u$ | $`(E^{(i)})_i\ne 0`$ | those with $`E_{u+1}=o_{u+1}`$, at most $\delta_u$ |
| $\lambda$ | $`(\langle m,\Omega\rangle+v_m,E_{a+1})\ne 0`$ | those that pass the sum check, at most 1 |

Now suppose that the sum check passes and no challenge is bad, and argue backward. By the last row, $v_m$ is canonical and $`E_{a+1}=0=o_{a+1}`$. Whenever $`E_{u+1}=o_{u+1}`$, all the $E^{(i)}$ of round $u$ vanish. So $y_u$ is canonical, $`o_{u+1}=E_{u+1}=0`$ and $E_u=o_u$. This brings us to $E_1=o_1$, which gives $\epsilon=0$, and hence $o_1=0$ and $`\Delta_{\nu}=0`$. Each $\Delta_i=0$ gives $\partial_i=0$ and $`\Delta_{i-1}=0`$. Finally, $S_0=0$ means that no gate is violated. $\square$

The offsets are the reason that we merge claims with weights $\eta,\eta^2,\eta^3$, none of them constant. An error of weight 1 could be canceled by an offset chosen in advance. In [our toy IOP](../../code/zero-knowledge/proof-warden/iop.py) over $\mathrm{GF}(256)$, with 1 in place of $\eta^3$, a pair that violates every gate passes in this way in 300 of 300 runs. With the weights above it passes in 8.

### The messages hide the witness

**Lemma 3 (fixed challenges).** Fix a valid $c_0$, good challenges and a set $P$ of at most $b$ nonzero points. For uniform $c\in c_0+\mathrm{Coin}$, the tuple $`(\hat{A},\mu,y,f|_P,q)`$ is uniform. The rest of the view follows from it, as $v_m=\langle q,\Omega\rangle+\lambda v$ and $m(p)=q(p)+\lambda f(p)$.

*Proof.* The coset is parameterized by five free, uniform pieces: $(\alpha,\beta)$, $\dot{\mu}$, $\pi$, the top coefficients and $m$. Match them in this order with the five entries of the tuple. Each entry is a surjective additive function of its own piece, plus a function of the wires and earlier pieces. This holds for $\hat{A}$ because $`z_{\nu}(z_{\nu}+1)\ne 0`$. It holds for $\mu$ because $H$ depends only on the wires, $\alpha$ and $\beta$, and for $y$ because $\phi_i$ depends only on the wires. It holds for $`f|_P`$ because the matrix $`(p^{k+i})_{p\in P,i<b}`$ has full row rank, and for $q$ because $q=m+\lambda f$. So each entry is uniform given the earlier ones. The formula for $v_m$ is Lemma 2(a). $\square$

Challenges that come from a hash, or from a malicious warden, depend on the messages. That makes no difference.

**Lemma 4 (adaptive challenges).** Let two randomized provers compute each message from their randomness and the earlier challenges, and let their lists of messages have the same distribution at every fixed vector of challenges. Let a strategy compute each challenge from the earlier messages and from randomness $\varrho$ that is independent of the prover's. Then $(\varrho,\text{transcript})$ has the same distribution for both provers. Moreover, if a prover's randomness is uniform, then given $\varrho$ and a partial transcript it is uniform among the values that produce those messages when fed those challenges.

*Proof.* Fix $\varrho$. By induction on rounds, the prover's randomness produces a partial transcript exactly when the transcript's challenges follow the strategy, and the prover outputs its messages when fed those challenges. The first condition does not involve the prover, and the second concerns fixed challenges. Both claims follow. $\square$

If the challenges are not good, the prover sends only the messages that precede $`z_{\nu}`$. Their distribution is a marginal of that for a good vector with the same earlier challenges. So Lemmas 3 and 4 together cover all challenges.

## C. Salted caps and the proof format

We compile the IOP as usual, with a Merkle tree for the table and Fiat–Shamir for the challenges. What needs thought is where to put the salts. If they sat in the leaves, whoever hashed the leaves would have to know them. Ours sit just above the blocks, so that the maker can hash everything below them and the warden everything above.

### The oracle and the trees

$G$ is a single random oracle whose first argument is a tag. The tags $\mathrm{leaf}$, $\mathrm{node}$ and $\mathrm{cap}$ return $\sigma$ bits. The tag $\mathrm{ood}$ returns a point out of the domain, in $`F\setminus(\mathcal{D}\cup\{0\})`$. The tag $\mathrm{chal}$ returns a challenge of the named round, and $\mathrm{pos}$ returns $\gamma$ bits and an element of $\mathcal{D}^t$. Every input under these six tags names exactly one statement.

There are two binary trees over $\mathcal{D}$, numbered $`\mathsf{t}\in\{0,1\}`$, and each block is a subtree. The leaf at $p$ with symbol $u\in F^2$ is $G(\mathrm{leaf},\mathsf{t},x,p;u)$, and the node named $\mathsf{v}$ is $G(\mathrm{node},\mathsf{t},x,\mathsf{v};\text{left},\text{right})$. Tree 0, the one that the warden throws away, has no salts.

Tree 1 goes into the proof. Write $`\mathrm{dig}_i(U)`$ for the root of its block $i$ when the leaves hold the table $U$. Each block root $d_i$ is replaced by a salted hash, its *cap*, and the upper nodes hash the caps:

```math
C_i=h_i(d_i+k_0+Ts_i,\,s_i),\qquad h_i=G(\mathrm{cap},x,i;\cdot).
```

The arithmetic is over $\mathbb{K}=\mathrm{GF}(2^{64})$, with $d_i,k_0\in\mathbb{K}^{\sigma/64}$ and a salt $s_i\in\mathbb{K}^{\ell/64}$. The linear map $T$ is given by $\sigma+\ell-64$ bits, as $`(Ts)_i=\sum_lT_{i+l}s_l`$. The *cap key* $(T,k_0)$ has at least $2\sigma$ bits. It is published with the root $\mathrm{rt}$ in the *header* $\mathrm{hd}=(x,T,k_0,\mathrm{rt})$.

As in the coset leaves of [our unlinkable re-proofs](unlinkable-reproofs.md), the salt enters twice: as an input to the hash, and as a mask on the digest. A plain salted hash $h(d,s)$ would hide nothing if $h$ simply returned $d$. With the mask, a cap hides its digest for every function $h_i$ (Lemma 5), and so even from someone who knows all of $G$ and has unlimited time.

### The prover and the verifier

A prover working alone runs $\mathrm{Prove}(x,w)$, which draws the pair $c$ and then runs $\mathrm{Prove}(x,c)$:

1. Set $`d_i=\mathrm{dig}_i(c)`$. Draw $T$, $k_0$ and the salts $s$ uniformly, and compute the caps and $\mathrm{hd}$.
2. Run the IOP as far as $q$, taking each challenge up to $\lambda$ as $G(\mathrm{chal},\mathrm{hd},\text{prefix})$.
3. Draw a nonce $`\xi\in\{0,1\}^{2\sigma}`$. Find the least counter $`\mathrm{ct}<2^{\gamma+8}`$ for which the $\gamma$ bits of $G(\mathrm{pos},\mathrm{hd},\text{transcript to }\lambda,q,\xi,\mathrm{ct})$ are zero, and let $J$ be the rest of that answer.
4. Output $T$, $k_0$, $\mathrm{rt}$, the short messages, $q$, $\xi$ and $\mathrm{ct}$. For each $p\in J$, add the symbol, the path inside its block, the block's salt and the upper path.

The output is $\bot$ if the challenges are not good or no counter exists. The verifier recomputes the challenges, $\Omega$, $v$, the answer to the $\mathrm{pos}$ query and the paths. It checks that every path ends at $\mathrm{rt}$, that the challenges are good, that $`\mathrm{ct}<2^{\gamma+8}`$ and that the $\gamma$ bits are zero, and makes the checks of step 6 of the IOP at the positions $J$ of that answer.

Our sizes assume that the upper paths are merged, so that a sibling is sent once, and only if the verifier cannot compute it. The merged proof is a function of the one above, and the verifier rebuilds the same paths, so every result carries over.

One could shorten the proof by replacing $q$ with a succinct proof about $q$, which we call a *tail*. Formally, a tail is two functions that query $G$ only under a further tag. One takes the transcript and $q$, and replaces $q$ in the $\mathrm{pos}$ query. The other takes everything listed in step 4, and replaces $q$ in the output. Theorems 1 and 3 hold for any tail, with the same proofs. We prove soundness (Theorem 2) only when $q$ is sent in the clear.

### What an honest proof looks like

To say that a release carries no message, we need a distribution to compare it with, and that distribution should not depend on the witness either. We get one by sampling the caps backward: first a cap that ignores the digest, and then a salt that explains it.

Fix $G$ and $x$. Let $P_i$ be the distribution of $h_i(y)$ for uniform $y$, and $`P_{i,T,u}`$ that of $h_i(u+Ts,s)$ for uniform $s$. Let $\varphi_i(T,u,C,\varrho_i)$ use independent randomness $\varrho_i$ to draw a uniform salt from $`\{s:h_i(u+Ts,s)=C\}`$, or from all salts if that set is empty. *Ideal caps* for the digests $d$ are independent samples $C_i\sim P_i$, with the salts $s_i=\varphi_i(T,d_i+k_0,C_i,\varrho_i)$.

**Lemma 5 (caps).** For all functions $h_i$ and all fixed $d_1,\ldots,d_N$, the real and ideal distributions of $(T,k_0,C,s)$ are within $`\varepsilon_{\mathrm{cap}}=\sqrt{N2^{\sigma-\ell}/2}`$.

This is why the salts are longer than the digests. With 320 extra bits, the running example has $`\varepsilon_{\mathrm{cap}}=2^{-155}`$.

*Proof.* We bound the relative entropy of one cap by a Fourier expansion, and then add over the caps. Let $\psi$ be a nontrivial additive character of $\mathbb{K}$. For $\alpha\ne 0$ we have $\langle\alpha,Ts\rangle=\langle T^{\top}\alpha,s\rangle$, with $`(T^{\top}\alpha)_l=\sum_i\alpha_iT_{i+l}`$. If $`i^{*}`$ is the last index with $`\alpha_{i^{*}}\ne 0`$, this is a triangular map of $`(T_{i^{*}+l})_l`$, so $T^{\top}\alpha$ is uniform.

Fix $i$ and a value $C$ with $P_i(C)>0$, and expand the indicator of $h_i^{-1}(C)$ as $`\sum_{\alpha,\beta}\hat{g}(\alpha,\beta)\psi(\langle\alpha,u\rangle+\langle\beta,s\rangle)`$. Then $\hat{g}(0,0)=P_i(C)=\sum\hat{g}^2$. Averaging over $s$ gives

```math
P_{i,T,u}(C)=\sum_{\alpha}\hat{g}(\alpha,T^{\top}\alpha)\psi(\langle\alpha,u\rangle).
```

By Parseval's identity, the mean of $`(P_{i,T,u}(C)-P_i(C))^2`$ over uniform $u$ and $T$ is $`2^{-\ell}\sum_{\alpha\ne 0,\beta}\hat{g}^2\le 2^{-\ell}P_i(C)`$. Divide by $P_i(C)$, sum over $C$ and use $\ln y\le y-1$. This shows that the mean of $`\mathrm{KL}(P_{i,T,u}\Vert P_i)`$ is at most $2^{\sigma-\ell}$.

The real distribution is the ideal one with $`C_i\sim P_{i,T,d_i+k_0}`$, independently given $(T,k_0)$. Each $d_i+k_0$ is uniform and independent of $T$. So the total relative entropy is at most $N2^{\sigma-\ell}$, and Pinsker's inequality gives the bound. $\square$

Let $\mathrm{Ideal}(x,c;T,k_0,C,\varrho,\xi)$ be $\mathrm{Prove}(x,c)$ with ideal caps. The distribution of its random string $(T,k_0,C,\varrho,\xi)$ depends only on $G$ and $x$.

**Lemma 6 (the honest distribution).** For every function $G$ and every $x$ with a witness, the distribution $\mathsf{D}^G(x)$ of $\mathrm{Ideal}(x,c;\cdot)$ for uniform $c\in c_0+\mathrm{Coin}$ is the same for all valid $c_0$. For every witness $w$, $`\mathrm{SD}(\mathrm{Prove}(x,w),\mathsf{D}^G(x))\le\varepsilon_{\mathrm{cap}}`$.

If $x$ has no witness, we put $\mathsf{D}^G(x)=\bot$.

*Proof.* Let the IOP prover answer $J$ with the values of $c$ on all blocks that meet $J$, which is at most $t2^j\le b$ points. With ideal caps the header does not depend on $c$, so all challenges follow a strategy with randomness $(T,k_0,C,\varrho,\xi)$. The output is a function of this randomness and the transcript, because the inner paths, digests and salts of the opened blocks follow from the opened symbols. Lemmas 3 and 4 give the first claim. The second is Lemma 5, for each $c$. $\square$

### Reading a table from the oracle queries

The proofs below recover the committed table from the log of oracle queries, at the moment when a root is first used. We call that use a *binding query*. For tree 0 with root $`\mathrm{rt}_0`$, it is the first query $`(\mathrm{ood},x,\mathrm{rt}_0)`$. For tree 1, it is the first $\mathrm{chal}$ or $\mathrm{pos}$ query with a given header. A *slot* is a place in a tree, given by the part of a leaf, node or cap input before the semicolon.

Just before a binding query is answered, give the root slot the *target* $`\mathrm{rt}_0`$ or $\mathrm{rt}$, and walk down the tree. If a slot has a logged query whose answer is its target, the first such query fixes the targets of the child slots or, at a leaf, the symbol $U(p)$. A cap input $(y_1,y_2)$ gives its block root the target $y_1+k_0+Ty_2$. A slot with no such query is *open*, and we put $U=(0,0)$ below it.

**Lemma 7 (binding).** Suppose that at most $\bar{Q}$ distinct queries are binding queries or slot queries of tree $\mathsf{t}$, those of verifiers included. Except with probability $\bar{Q}^2/2^{\sigma+1}$, every path that verifies against a root with a binding query opens its point $p$ to $U(p)$.

*Proof.* Call a new slot query *unlucky* if its answer equals an earlier answer in the same slot, or equals the target of that slot in an earlier walk that left it open. Each earlier query contributes at most one such value, so the $i$-th query is unlucky with probability at most $(i-1)/2^{\sigma}$.

Suppose that none is, and follow a verified path from the root. By induction, the path's query in the current slot answers the target. If the slot were open, that query would have come after the binding query, and would be unlucky. So the slot is not open, and the query is the one that the walk used. $\square$

Let $Q_0=t(2^{j+1}+\log_2n+2)+\nu+a+5$. It bounds the queries of a verifier, and also the tree-0, $\mathrm{ood}$ and $\mathrm{chal}$ queries of the warden. From now on $\bar{Q}=Q+Q_0$.

## D. The warden

The maker $\mathsf{M}$ has $(x,w)$ and the warden $\mathsf{W}$ has $x$. Their link is private, and each party answers each step once per session. Section F removes the last condition for the maker.

1. **Commit.** $\mathsf{M}$ draws $c$. It sends the tree-0 root $`\mathrm{rt}_0`$ of $c$, and the value $y_0=c(\zeta)$ at the point $`\zeta=G(\mathrm{ood},x,\mathrm{rt}_0)`$. $\mathsf{W}$ computes $\zeta$.
2. **Shift.** $\mathsf{W}$ sends a uniform $g\in\mathrm{Coin}$. $\mathsf{M}$ checks that $g\in\mathrm{Coin}$, and sets $c'=c+g$.
3. **Digest.** $\mathsf{M}$ sends the block roots $`d_i=\mathrm{dig}_i(c')`$ for all $i$.
4. **Salt.** $\mathsf{W}$ draws $T$, $k_0$ and $s$, computes the caps and sends $\mathrm{hd}$ without $x$, which $\mathsf{M}$ fills in for itself. $\mathsf{W}$ keeps the salts.
5. **Answer.** $\mathsf{M}$ sends the short messages and $q$ for $c'$, stopping if the challenges are not good.
6. **Choose positions.** $\mathsf{W}$ recomputes the challenges, $\Omega$ and $v$. It checks that the challenges are good, that the sum check passes, and that $`q(\zeta)=[y_0+g(\zeta)]_{\lambda}`$. It draws $\xi$, finds $\mathrm{ct}$ and $J$, makes the tail if there is one, and names the blocks that meet $J$.
7. **Open.** $\mathsf{M}$ opens the named blocks of tree 0 in full, at most $t$ of them. $\mathsf{W}$ verifies the paths, and adds $g(p)$ to each symbol to get $U'(p)$. It checks that $`\mathrm{dig}_i(U')=d_i`$ for these blocks, and that $`q(p)=[U'(p)]_{\lambda}`$ at all their points.

$\mathsf{W}$ then serializes the proof itself and releases it. Any failed check or missing message makes the release $\bot$.

The value $y_0$ is there because a table can stand for up to $L$ pairs, and we do not want the maker to choose among them after seeing $g$. A value at a random point outside the domain singles one out, as in the DEEP method of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336). Our proof uses this, though we do not know that the protocol needs it.

With both parties honest, the release is $\mathrm{Prove}(x,c')$ with $c'$ uniform in the coset, so it has exactly the distribution of $\mathrm{Prove}(x,w)$. By Lemma 2(a) it verifies unless it is $\bot$. That has probability at most $2/|F|+e^{-256}+2Q/2^{2\sigma}$, after $Q$ earlier queries.

### The release is honest or absent

We give the maker an accomplice, the *observer*, who may share keys with it, knows the whole oracle and has unlimited time. Of the session after step 1, it sees only the release.

**Game EX (exfiltration).** An arbitrary $`\mathsf{M}^{*}`$ chooses $x$ and runs one session with the honest $\mathsf{W}$. $Q$ bounds the queries made before the session ends by everyone except this $\mathsf{W}$, precomputation included, and $`\mathsf{M}^{*}`$ has no other information about $G$. The state $\mathrm{st}$ is everything fixed before step 2: keys shared with the observer, secrets, $x$, message 1 and the query log. The observer is a set $S$ of triples $(G,\mathrm{st},\pi)$ with $\pi\ne\bot$, those in which it reads a mark.

**Theorem 1 (honest or absent).** Let

```math
\varepsilon=\varepsilon_{\mathrm{cap}}+\theta^t+\bar{Q}(\varepsilon_{\mathrm{mca}}+L^2K/|F|)+\bar{Q}^2/2^{\sigma+1}+2Q/2^{2\sigma}.
```

The whole execution of Game EX is within $\varepsilon$ of one in which the release is $\bot$ or $`\pi^{*}`$, where $`\pi^{*}`$ has distribution $\mathsf{D}^G(x)$ given $(G,\mathrm{st})$. Hence

```math
\Pr[(G,\mathrm{st},\text{release})\in S]\le\Pr[(G,\mathrm{st},\pi^{*})\in S]+\varepsilon,
```

and the two triples are within $\Pr[\text{release}=\bot]+\varepsilon$.

The maker sees much of $`\pi^{*}`$ as the session goes on, and may decide from it whether to refuse. So the theorem does not say that the release is honest given that it is made. Corollary 8 measures the difference.

Nor does the theorem cover the statement $x$, which is part of $\mathrm{st}$ and which every verifier sees. Any part of it that the maker is free to choose, such as a commitment or a ciphertext made with its own randomness, can carry a mark.

*Proof.* We first show that the maker must follow the protocol for the pair that it committed to, or be caught. The warden's randomness then does the rest.

Let $U$ be the table extracted at the binding query $`(\mathrm{ood},x,\mathrm{rt}_0)`$, which comes before $g$ is sent. Let $c$ be the first member of $\Lambda(U)$ with $c(\zeta)=y_0$, if there is one. It is a function of $\mathrm{st}$. Put $c'=c+g$ and $\bar{U}=U+g$, so that $\Lambda(\bar{U})=\Lambda(U)+g$. Call the run *canonical* if $c$ exists and is valid, the short messages and $q$ are canonical for $c'$, and $U'=c'$ on all opened blocks.

*Step 1: the probability that a run is released and not canonical is at most $`\varepsilon-\varepsilon_{\mathrm{cap}}`$.* We exclude five events.

- (i) Lemma 7 fails for tree 0. This costs $\bar{Q}^2/2^{\sigma+1}$.
- (ii) Some $\mathrm{ood}$ query returns a point at which two members of its list agree. The list is fixed before the answer, so the probability is at most $\binom{L}{2}K/(|F|/2)\le L^2K/|F|$ per query.
- (iii) A $\mathrm{chal}$ or $\mathrm{pos}$ query contains $(T,k_0)$ before the warden draws it, or a $\mathrm{pos}$ query contains $\xi$ before the warden draws it. This costs $2Q/2^{2\sigma}$.
- (iv) After the header is made, a new $\mathrm{chal}$ query with that header has a bad answer. An answer is bad if $c$ exists and the answer is in $`\mathrm{Bad}_{c'}`$. An answer $\lambda$ is also bad if it is in $\mathcal{E}(\bar{U})$, or if $`[c''(\zeta)]_{\lambda}=[y_0+g(\zeta)]_{\lambda}`$ for some $c''\in\Lambda(\bar{U})$ with $c''(\zeta)\ne y_0+g(\zeta)$. Each such $c''$ excludes at most one $\lambda$. So the bad set, which is fixed before the answer, has density at most $`\max(\nu/|F|,\ \varepsilon_{\mathrm{mca}}+L/|F|)`$.
- (v) The set $\mathcal{S}$ where $q$ and $`[\bar{U}]_{\lambda}`$ agree has fewer than $\theta n$ points, (iii) does not occur, and yet $J\subseteq\mathcal{S}$. The set is fixed before $\xi$ is drawn, and $J$ is then uniform. This costs $\theta^t$.

No query counts under both (ii) and (iv), and $K\ge\nu$, so these two together cost the third term of $\varepsilon$.

Suppose that $\mathsf{W}$ releases a proof and none of the five occurs. By (i), $U'=\bar{U}$ on the opened blocks, so they lie in $\mathcal{S}$. By (v) and Lemma 1(b), some $c''\in\Lambda(\bar{U})$ has $`q=[c'']_{\lambda}`$ and $\bar{U}=c''$ on $\mathcal{S}$. The check at $\zeta$ and (iv) give $(c''+g)(\zeta)=y_0$. So $c$ exists, and $c''=c'$ by (ii). By the sum check and Lemma 2(b), the short messages are canonical and $c'$ is valid, and hence so is $c$. The run is therefore canonical. From here on we use the warden $`\mathsf{W}_1`$, which is $\mathsf{W}$ with its release replaced by $\bot$ in runs that are not canonical.

*Step 2: the caps can be made ideal.* Fix $G$ and everything before the warden draws the cap key and salts. The rest is a randomized function of $(T,k_0,C,s)$, so passing to ideal caps costs $`\varepsilon_{\mathrm{cap}}`$ by Lemma 5.

*Step 3: a canonical run releases an honest sample.* If $x$ has no witness, $`\mathsf{W}_1`$ never releases a proof. Otherwise let $c_0=c$ if $c$ exists and is valid, and let it be a fixed valid pair if not. Put $`\pi^{*}=\mathrm{Ideal}(x,c_0+g;T,k_0,C,\varrho,\xi)`$. Given $(G,\mathrm{st})$, the shift $g$ and the random string are independent, with distributions fixed by $(G,x)$. So $`\pi^{*}\sim\mathsf{D}^G(x)`$ by Lemma 6.

In a canonical run that is released, the header, challenges, messages, $q$, $J$ and opened blocks are those of $`\pi^{*}`$, by induction on rounds. The opened blocks have $`d_i=\mathrm{dig}_i(c')`$, so their salts agree too. The upper paths depend only on $C$, whatever digests the maker sent for the other blocks. So the release is $`\pi^{*}`$. For the theorem's last claim, split any set of triples by whether $\pi=\bot$. $\square$

**Revealed randomness.** The proof never uses that $s$ or $\xi$ stays hidden from the maker after it is drawn, and it treats $G$ on unused tags as fixed. So Theorem 1 and Corollary 8 also hold if $\mathsf{W}$ sends $s$ in step 4 and $\xi$ in step 6, and if $`\mathsf{M}^{*}`$ knows all of $G$ on tags that the seven steps do not use. Section F relies on this.

Unusually for a Fiat–Shamir proof, the term $\theta^t$ is not multiplied by $Q$. The warden draws the nonce, so the maker gets only one try, and for the same reason grinding does not reduce the term. The quadratic term concerns only tree 0, so wider digests there would reduce it without changing the release.

For a maker that rarely aborts, the theorem is what [Mironov and Stephens-Davidowitz](https://eprint.iacr.org/2014/758) call weak exfiltration resistance against eavesdroppers. Their reverse firewalls are also transparent and can be stacked. The warden has neither property: the maker runs a modified protocol, and $g$ must stay hidden from the observer.

So a second such warden cannot clean the release of a dishonest one. The warden chooses the cap key, the salts and the nonce, 5.9 kB of the 28 kB release in the running example, and can mark the release through them. Simmons called this the *cuckoo's channel* (CACM 1994, as recounted in Section 2.1.3 of [Teşeleanu](https://eprint.iacr.org/2021/1331)). By Theorem 3, such a mark cannot draw on an honest maker's witness.

### Taking the steps away

We can watch each defense at work by attacking [our toy of the protocol](../../code/zero-knowledge/proof-warden/warden_toy.py), over $\mathrm{GF}(256)$ with two-point blocks. The maker shares a key with the observer. The table counts marked releases among all the releases of 200 sessions.

| Defense | The maker's strategy | Without the defense | With it |
| --- | --- | --- | --- |
| The shift $g$ | Derive $c$ from the key | 199 of 199 | 0 of 199 |
| Committing before $g$ is sent | The same, canceling $g$ if it is known | 199 of 199 | 0 of 199 |
| The caps | Plant keyed digests in a quarter of the blocks | 60 of 85 | 0 of 89 |
| Checking whole blocks, and not just $q$ at the opened positions | Alter one leaf in every block | 23 of 23 | no release |
| The warden's nonce | Choose, if allowed, a nonce whose keyed bit is 0 | 200 of 200 | 98 of 198, as by chance |

Some strategies survive the full protocol. A maker that lies or stops whenever a keyed bit of its answer is 1 gets only 80 to 100 releases from 200 sessions, but marks every one. That is the channel of refusals, to which we turn.

### Many sessions, and what refusals leak

Over many sessions, the maker can choose which ones fail. The next result says that this choice is all it has.

**Corollary 8 (many sessions, aborts).** Run $A$ sessions from an initial state $`\mathrm{st}_0`$. Either they run in sequence, and the statement $x_i$ is computed from $`\mathrm{st}_0`$ and the earlier releases by counted queries, or they run concurrently on statements fixed in $`\mathrm{st}_0`$. Let $Q$ count all queries except those of the warden. Put $`\bar{Q}_A=Q+AQ_0`$ and

```math
\varepsilon_A=A(\varepsilon_{\mathrm{cap}}+\theta^t)+\bar{Q}_A(\varepsilon_{\mathrm{mca}}+L^2K/|F|)+\bar{Q}_A^2/2^{\sigma+1}+2A(Q+A)/2^{2\sigma}.
```

The *pattern* is the set of sessions that abort, meaning that their release is $\bot$. Suppose that it always lies in a set $\mathcal{A}$.

(a) The execution is within $\varepsilon_A$ of an *ideal execution*, in which release $i$ is $\bot$ or $`\pi_i^{*}`$. Here $`\pi_i^{*}`$ is a function of the history up to step 2 of session $i$, and of $G$ on inputs that name $x_i$ (and on the tail's tag, if there is a tail). It has distribution $\mathsf{D}^G(x_i)$ given $G$ and the history before that step.

(b) An event $S$ on $`(G,\mathrm{st}_0,\text{releases})`$ has probability at most $`\varepsilon_A+\sum_{I\in\mathcal{A}}\Pr_I[S]`$. Under $\Pr_I$, release $i$ is $\bot$ for $i\in I$, and is otherwise a fresh sample of $\mathsf{D}^G(x_i)$.

(c) If the sessions run in sequence and the warden refuses all those after $`N_{\bot}`$ aborts, we can take $`|\mathcal{A}|\le(A+1)^{N_{\bot}}`$. If at most $\vartheta A\le A/2$ sessions abort, we can take $`\log_2|\mathcal{A}|\le A\,H_2(\vartheta)`$, where $H_2$ is the binary entropy.

(d) If one session aborts with probability at most $\vartheta$, conditioning on a release multiplies the bound of Theorem 1 by at most $1/(1-\vartheta)$. That is $\log_2(1/(1-\vartheta))$ bits, or about $1.44\vartheta$ for small $\vartheta$.

(e) Let the sessions run in sequence. Suppose that, outside runs of total probability $\varepsilon'$, each aborts with probability at most $\vartheta$ given $G$, $`\mathrm{st}_0`$ and the whole history before it. Then (b) holds with $\varepsilon'$ added, and with each $\Pr_I[S]$ multiplied by $\vartheta^{|I|}$. These factors sum to at most $(1+\vartheta)^A\le(1-\vartheta)^{-A}$.

*Proof.* (a) Apply Step 1 of the proof of Theorem 1 to all sessions in the real game. Events (i) and (ii) are charged once, over $`\bar{Q}_A`$ queries. Enlarge (iii) to include a $(T,k_0)$ or $\xi$ that repeats one drawn earlier, so that each draw has to avoid at most $Q+A$ values. Outside (iii) the headers are distinct, so each $\mathrm{chal}$ query is judged under (iv) for one session only. Event (v) costs $\theta^t$ per session. Then apply Step 2 to each session; it holds for every fixed $G$ and history. The random string of Step 3 has a distribution fixed by $(G,x_i)$, so we may draw it together with $g$ and count it in the history.

(b) Intersect $S$ with the event that the pattern is in $\mathcal{A}$, and pass to the ideal execution. Fix $G$, $`\mathrm{st}_0`$ and a list $`\vec{\pi}=(\pi_i)_i`$ of releases with pattern $I$. These fix the statements $x_i$. It suffices to show that $\vec{\pi}$ has probability at most $`\prod_{i\notin I}\mathrm{wt}_i`$, where $`\mathrm{wt}_i=\mathsf{D}^G(x_i)(\pi_i)`$.

If some $`\mathrm{wt}_i`$ vanishes, $\vec{\pi}$ is impossible. Otherwise, picture a gambler who bets on $\vec{\pi}$ at fair odds. Its fortune starts at $\Gamma=1$, is multiplied by $`1[\pi_i^{*}=\pi_i]/\mathrm{wt}_i`$ at step 2 of each session $i\notin I$, and drops to 0 once a release differs from $\vec{\pi}$. By (a), no step raises the mean of $\Gamma$. When $\vec{\pi}$ occurs, $`\Gamma=\prod_{i\notin I}1/\mathrm{wt}_i`$, and the bound follows.

(c) In the first case, the pattern is fixed by its first $`N_{\bot}`$ elements. In the second,

```math
1\ge\sum_{i\le\vartheta A}\binom{A}{i}\vartheta^i(1-\vartheta)^{A-i}\ge 2^{-AH_2(\vartheta)}\sum_{i\le\vartheta A}\binom{A}{i}.
```

(d) Divide by the probability of a release.

(e) Since Step 2 holds for every fixed $G$ and history, we can run the real and ideal executions side by side, one session at a time, so that they diverge with probability at most $\varepsilon_A$. At a cost of $\varepsilon'$, stop both before any real session that would abort with probability above $\vartheta$. Fix $G$, $`\mathrm{st}_0`$ and $\vec{\pi}$ as in (b), and suppose that the executions agree with each other and with $\vec{\pi}$ before session $i$. If $i\in I$, the real session aborts with probability at most $\vartheta$. If not, the ideal one releases $\pi_i$ with probability at most $`\mathrm{wt}_i`$. So they release $\vec{\pi}$ without diverging with probability at most $`\vartheta^{|I|}\prod_{i\notin I}\mathrm{wt}_i`$. $\square$

To read (b) as a bound on leakage, let the statements be fixed in $`\mathrm{st}_0`$, or computed from the releases and the observer's share of $`\mathrm{st}_0`$. An unbounded observer can sample $\mathsf{D}^G(x_i)$ for itself. So its probability of guessing a secret is at most $|\mathcal{A}|$ times what it would be given only $G$, the statements and its share, plus $\varepsilon_A$. This says nothing about a secret that the statements determine, such as a preimage of a public key. Theorem 5 covers that case.

Part (c) gives the leak when only the number of aborts is limited. A maker with memory attains it, up to lower-order terms, by encoding a secret as a pattern. Part (d) bounds what a single proof carries, and a maker attains it by aborting on a keyed predicate of its first short message. Part (e) says when this bound adds up over sessions, so that $(1-\vartheta)^{-A}$ can take the place of $|\mathcal{A}|$. Its $\varepsilon'$ allows for the rare oracles under which even honest sessions often fail. At $\vartheta=0.01$, parts (c) and (e) come to 0.081 and 0.0145 bits per session.

The smaller figure needs each abort to be unlikely even given the oracle and the maker's secrets. Let a maker abort session $i$ whenever the hash of a secret and $i$ falls in a fixed 1% of the range. It seems to fail at random, yet the pattern tells an unbounded observer about 0.081 bits of the secret per session. And if the statements are distinct and known to the observer, the proofs alone show the pattern.

With concurrent sessions, only part (c) bounds the total, even for an observer who cannot see the pattern. The maker can look at all its answers first, and then drop a session chosen so that a keyed hash of the others spells its message. Concurrent sessions and separate hosts also enlarge $\mathcal{A}$, because every session that is open when the warden stops serving can still abort. The corollary does not cover the order and timing of releases, or concurrent sessions whose statements are chosen adaptively.

The shift is longer than $q$, so one would like to send a seed instead. That works against an efficient observer.

**Proposition 9 (seeded shift).** Suppose that $g$ is expanded from a fresh uniform seed, sent in step 2, by a pseudorandom generator that does not query $G$. Let membership in $S$ be tested by an algorithm with oracle access to $G$. Then the inequality of Theorem 1 holds with $`\varepsilon+2\varepsilon_{\mathrm{cap}}+\mathrm{Adv}_{\mathrm{PRG}}`$ in place of $\varepsilon$. Here $`\mathrm{Adv}_{\mathrm{PRG}}`$ is the largest advantage against the generator of a distinguisher that holds $\mathrm{st}$ and one pair as advice, and runs $\mathrm{Prove}$ and the test once each.

*Proof.* In the proof of Theorem 1, neither Steps 1 and 2 nor the identity of the release with $`\pi^{*}`$ use the distribution of $g$, and only runs with a valid $c$ are released. On those runs, replace $\mathrm{Ideal}$ by $\mathrm{Prove}(x,c+g)$, then $g$ by a uniform shift, and then $\mathrm{Prove}$ by $\mathrm{Ideal}$ again. The first and last steps cost $`\varepsilon_{\mathrm{cap}}`$ each. For the middle step, fix $\mathrm{st}$, and with it $c$. Both are independent of the seed. Given $\mathrm{st}$, the oracle is uniform outside the query log, so the distinguisher answers logged queries from the log and samples the others. Average over $\mathrm{st}$. $\square$

The advice puts a floor under $`\mathrm{Adv}_{\mathrm{PRG}}`$. A test that knows $c$ reads the coordinates of $g$ at $\alpha$ and $\beta$ from $`\hat{A}_1`$ and $`\hat{A}_2`$, so [the generic limit for non-uniform distinguishers](unlinkable-reproofs.md#seeded-randomness) applies to these $2\kappa$ bits. The seed therefore needs two bits for each bit of the error that it is to match: about 256 for the $2^{-128}$ of P1, and more than 300 for the $2^{-154}$ of P2 in Section G.

If the maker is efficient, the advice is not needed. The distinguisher runs the maker up to step 1, and finds $c$ from the log by Guruswami–Sudan decoding, which applies because $\theta>\sqrt{\rho}$.

The salts, the cap key and the nonce still take true randomness, which Section G counts.

### The release is a proof of knowledge

Soundness does not depend on the warden, since anyone can make a proof alone. Part (b) of the next theorem also lets the adversary take part in simulated sessions, as a forger of signatures would. All that it uses about the simulator, which Theorem 3 supplies, is that it queries and programs $G$ only at inputs that name the session's statement.

**Theorem 2 (knowledge soundness, with $q$ in the clear).** Let

```math
\varepsilon_{\mathrm{chal}}=\max(L\nu/|F|,\ \varepsilon_{\mathrm{mca}}+L/|F|),\qquad\varepsilon_{\mathrm{rbr}}=\max(\varepsilon_{\mathrm{chal}},\ \theta^t2^{-\gamma}).
```

(a) For any $Q$-query adversary that outputs $(x,\pi)$, the probability that $\pi$ verifies and the extractor below does not output a witness is at most $`\bar{Q}\varepsilon_{\mathrm{rbr}}+\bar{Q}^2/2^{\sigma+1}`$.

(b) The same holds if the adversary also runs any number of sessions with the simulator of Theorem 3, on statements other than $x$. Here $Q$ need count only the queries that contain a statement not yet submitted to the simulator.

*Proof.* (a) For each header, let $U$ be the table extracted at its binding query. The extractor computes the set $\mathcal{S}$ where $q$ and $`[U]_{\lambda}`$ agree, interpolates the first component of $U$ on $K$ of its points, and outputs the wires.

Call a $\mathrm{chal}$ answer bad if it lies in $`\mathrm{Bad}_c`$ for some $c\in\Lambda(U)$ or, for $\lambda$, in $\mathcal{E}(U)$. Call a $\mathrm{pos}$ answer bad if its $\gamma$ bits are zero and $J\subseteq\mathcal{S}$, although $\mathcal{S}$ has fewer than $\theta n$ points. Each query contains its prefix, so its bad set is fixed before the answer. The set has density at most $`\varepsilon_{\mathrm{chal}}`$ for a $\mathrm{chal}$ query, and at most the round-by-round error $`\varepsilon_{\mathrm{rbr}}`$ for any query.

Suppose that $\pi$ verifies, Lemma 7 holds and no answer is bad. Then $J\subseteq\mathcal{S}$, so $|\mathcal{S}|\ge\theta n$. By Lemma 1(b), $`q=[c]_{\lambda}`$ with $U=c$ on $\mathcal{S}$, and $c$ is valid by Lemma 2(b). The extractor outputs its wires.

(b) Keep the programmed values in a separate table laid over $G$. The adversary, the simulators and this table together form one adversary against $G$. The verifier and the extractor read only inputs that contain $x$, where nothing is programmed. All queries that contain $x$ are counted, and slots and binding queries contain their statement. So it suffices to exclude bad and unlucky answers among the at most $\bar{Q}$ counted queries. The same bounds apply to them, because whenever a query is counted, so are all earlier queries with the same statement. $\square$

Part (b) does not exclude a new proof of a statement that has had a session.

A sound tail remains an open problem. It would have to fix one codeword $q$ before $\xi$ is drawn, and prove the $t+1$ linear claims of step 6 of the IOP with round-by-round error $2^{-128}$. The WHIR protocol of [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) has the right shape, and would have to be carried over to a field of characteristic 2.

### The warden does not learn the witness

The warden sees more than a verifier does: the value $y_0$, whole blocks of tree 0, and every block root of tree 1 without its salt. The $b=t2^j+2$ top coefficients pay for this. Of their degrees of freedom, $t2^j$ cover the opened blocks and one covers $\zeta$. The last keeps $f(p)$ uniform at each unopened point $p$, so that the warden cannot test a guess against a digest without guessing a whole field element.

**Theorem 3 (zero knowledge against the warden).** Let an adversary choose pairs $(x,w)$ in the relation and play $\mathsf{W}$ in $A$ concurrent sessions, making $Q$ leaf queries and any number of others. There is a straight-line simulator that knows only $x$, makes at most $3n$ queries per session, all containing $x$, and programs $G$ only at leaf inputs that name $x$. The adversary's distinguishing advantage is at most $A(Q+2n(A-1))/|F|$.

*Proof.* We replace one session at a time. The other sessions join the adversary, which then reads or overwrites at most $Q'=Q+2n(A-1)$ leaf inputs.

*A hybrid with random leaves.* Let $\mathsf{M}$ draw the $2n$ leaf digests as fresh uniform strings, and compute the nodes with $G$. Only when it opens $p$ does it program the two leaf inputs of $p$, with symbols $c(p)$ and $c'(p)$. This is identical to the real session unless the adversary touches one of these $2n$ inputs while it is unprogrammed. In the hybrid the digests are independent of $c$. So $\zeta$, $g$, the challenges and the named blocks follow a strategy in the sense of Lemma 4, against the prover that sends $y_0$, the short messages, $q$ and the opened symbols.

*The adversary is unlikely to touch a leaf.* Fix the strategy's randomness and a partial transcript. Let $P$ consist of $\zeta$ and the points opened in that transcript, so that $|P|\le b-1$, and let $p\in\mathcal{D}\setminus P$. For $\epsilon\in F$, the polynomial $`u=\epsilon Y^k\prod_{p'\in P}(Y+p')`$ has only top coefficients. Map $(f,m)$ to $(f+u,m+\lambda u)$, or to $(f+u,m)$ if $q$ has not been sent. This preserves the coset, the values on $P$, the short messages and $q$, and it shifts $f(p)$ by a nonzero multiple of $\epsilon$. By Lemma 4, $f(p)$ is therefore uniform given the view, and so is $f(p)+g_f(p)$.

Judge the touches made before step 7 at the view just before step 7, or at the final view if the session stops earlier. Judge later ones at the final view. Each hits with probability at most $1/|F|$, which gives $Q'/|F|$ per session.

*The simulator* takes the prover's place in the hybrid.

1. It draws uniform $m^{\circ}\in F^K$ and $\phi^{\circ}\in F$, and sends $y_0=(\phi^{\circ},m^{\circ}(\zeta))$.
2. It sends uniform $\mu$, $\hat{A}$ and $y$, stopping where the prover would. It sends $v_m=\langle m',\Omega\rangle$, where $m'=m^{\circ}+g_m$.
3. It picks $f'$ with $\langle f',\Omega\rangle=v$ and $f'(\zeta)=\phi^{\circ}+g_f(\zeta)$, by a rule that ignores $m^{\circ}$, and sends $q=m'+\lambda f'$. Such an $f'$ exists because, by Lemmas 3 and 2(a), every value of $(\hat{A},\mu,y,f(\zeta))$ is produced by some valid pair.
4. For each opened $p$, it draws a uniform $\phi_p$, and sets $U'(p)=(\phi_p,q(p)+\lambda\phi_p)$ and $U(p)=U'(p)+g(p)$.

Fix $\zeta$, $g$, the challenges and the named blocks. If $g\in\mathrm{Coin}$, the real pair $c'$ is uniform in the coset, so Lemma 3 describes the real view. The simulated tuple is uniform too, with $v_m$, $m'(\zeta)$ and the second components given by the same formulas. If $g\notin\mathrm{Coin}$, both send only a uniform $y_0$. Lemma 4 completes the proof. $\square$

This secrecy is only computational, because the block roots and tree 0 have no salts. With one-point blocks, a warden that records the session and later tries all $|F|$ values at each leaf learns $c$. The simulator also programs the leaf hash of the released tree, so the theorem says nothing once a circuit computes that hash. Lemma 6, which hides the choice of witness from those who see only the release, has neither limit.

## E. A holder who knows the witness

A warden has to put up with refusals, because it cannot make the proof itself. A *holder* who knows the witness can. It could hand the hashing below the caps to an untrusted delegate, draw the salts and the nonce as the warden does, and take over whenever the delegate lies or refuses. The delegate needs the pair $c$, which the holder must draw itself, and so learns $w$. This is therefore no way to handle a spending key. The delegate also recognizes the release, and can force a full local proof at will, which the time taken shows.

Simply starting again would leave a mark. Let the delegate send wrong roots for a set $B$ of blocks that is known to the observer, and that an honest proof's positions would meet half of the time. The holder checks only the blocks that are opened, so it notices only when one of them is in $B$. If it then makes a fresh proof, the release meets $B$ only when both proofs do, which is a quarter of the time. To restore the half, the holder has to recompute every block root to learn $B$, and draw the replacement among the proofs of the same pair $c$ that meet $B$. After a refusal or a wrong short message, it has to keep $c$, the block roots that it received and all that it has drawn so far, and carry on from there, since the delegate can decide from what it has seen when to lie or refuse.

Even with an honest delegate, the holder does about the warden's work, which takes [0.30 s](../../code/zero-knowledge/proof-warden/warden_times.out) for 849 compressions of BLAKE3, filling half of a circuit with $\nu=24$. On the same processor, [our BLAKE3 proof system](../short-proofs/blake3-leaf-proof.md) proves [a payment of 1,127 compressions](../signing/ladder-hypertree-signatures.md#in-the-wallet-proof) in 0.20 s. So a holder does better to prove for itself.

## F. A maker that holds only a seed

In this section the maker is a signing device, and the warden is its host. We would like the device to be a [stateless signer](../../conventions.md#terms): one that stores only its seed, stays safe when it is cloned, restored or rolled back, and keeps its full security over $2^{64}$ signatures per key.

The maker of Section D stores nothing between sessions. Within a session, though, its pair is a one-time secret, like the nonce of a Schnorr signature. With $c'=(f',m')$, it answers the challenge $\lambda$ with $q=m'+\lambda f'$. If it ever answers two different challenges, the mask cancels:

```math
q_1+q_2=(\lambda_1+\lambda_2)f'.
```

And $f'$ contains the witness.

**Proposition 10 (seven messages are not safe under rollback).** Suppose that our honest maker of Section D can be returned to an earlier point of a session, or derives $c$ from its seed and $x$ alone.

(a) Two runs of steps 4 and 5 from the same state reveal $w$, except with probability $5/|F|+(2Q+1)/2^{2\sigma}$, where $Q$ counts earlier queries.

(b) So do $\lceil K/(t2^j)\rceil$ answers to step 7 from the same state, which is three in the running example.

*Proof.* (a) Send two headers with independent uniform cap keys $(T,k_0)$. Unless these repeat each other or an earlier query, both chains of challenges are fresh. Then both are good except with probability $4/|F|$, and $\lambda_1\ne\lambda_2$ except with probability $1/|F|$. Divide $q_1+q_2$ by $\lambda_1+\lambda_2$. (b) Name disjoint blocks, and interpolate $f$ from $K$ points. $\square$

The remedy comes from the resettable zero knowledge of [Canetti, Goldreich, Goldwasser and Micali](https://eprint.iacr.org/1999/022), and the identification protocols of [Bellare, Fischlin, Goldwasser and Micali](https://eprint.iacr.org/2000/015). The warden begins by committing to all its randomness, and the device derives $c$ from its seed and that commitment. A warden that rolls the device back now has two options. It can keep its commitment and watch the same session again, or change it and meet an unrelated pair.

### Eight messages

Take $\gamma=0$, so that $\mathrm{ct}=0$, and no tail. The oracle gets four more tags. The tags $\mathrm{coin}$ and $\mathrm{com}$ return $\sigma^{\circ}=512$ bits, $\mathrm{key}$ returns 512 bits, and $\mathrm{rnd}$ returns an element of $\mathrm{Coin}$.

**The commitment.** The warden's randomness comes in three pieces: $`\mathrm{co}_1=g`$, $`\mathrm{co}_2=(T,k_0,s)`$ and $`\mathrm{co}_3=\xi`$. It has to stay hidden from an observer with unlimited time, so we commit to each piece with a cap. The warden draws a second cap key $(T^{\circ},k^{\circ})$ and salts $s_1^{\circ},s_2^{\circ},s_3^{\circ}$ as in Section C, with $\sigma^{\circ}$ and $\ell^{\circ}=\sigma^{\circ}+\ell-\sigma$ in place of $\sigma$ and $\ell$. It computes

```math
d_i^{\circ}=G(\mathrm{coin},x,i;\mathrm{co}_i),\qquad C_i^{\circ}=G(\mathrm{com},x,i;d_i^{\circ}+k^{\circ}+T^{\circ}s_i^{\circ},\,s_i^{\circ}),
```

and the commitment is $\mathrm{com}=(T^{\circ},k^{\circ},C_1^{\circ},C_2^{\circ},C_3^{\circ})$. An opening $`\mathrm{op}_i=(\mathrm{co}_i,s_i^{\circ})`$ is *valid* if it reproduces $C_i^{\circ}$. For these three caps, the error of Lemma 5 is $`\varepsilon_{\mathrm{com}}=\sqrt{3\cdot 2^{\sigma-\ell}/2}`$.

**The warden** sends $\mathrm{com}$ once $x$ is fixed. It then acts as in Section D with the committed randomness, and sends $`\mathrm{op}_1`$, $`\mathrm{op}_2`$ and $`\mathrm{op}_3`$ as messages 2, 4 and 6. The commitment is not released, so the proof format and the verifier do not change.

**The device** holds a seed $`\mathrm{sd}\in\{0,1\}^{256}`$. Its secret key is $\mathrm{key}=G(\mathrm{key};\mathrm{sd})$, and its public key is $\mathrm{pk}=\Phi(\mathrm{key})$ for a one-way function $\Phi$.

One seed may be loaded into several versions of the firmware, and we let the host choose among them. A version $\mathrm{ver}$ fixes the circuits that it admits, and a function $`\mathrm{Wit}_{\mathrm{ver}}(\mathrm{key},x,\mathrm{aux})`$ that computes the witness. Here $\mathrm{aux}$ is any part of the witness that the host supplies. All versions share the parameters of Sections A and C. We require a public function $\mathrm{ok}(\mathrm{pk},\mathrm{ver},x,\mathrm{aux})$ that is 1 exactly when $x$ names an admitted circuit with these parameters and $`\mathrm{Wit}_{\mathrm{ver}}`$ returns a witness for $x$. None of $\Phi$, $\mathrm{Wit}$ and $\mathrm{ok}$ queries $G$.

A session is named by $\mathrm{id}=(\mathrm{ver},x,\mathrm{aux},\mathrm{com})$. The device remembers nothing, so each request repeats the earlier ones. For $0\le i\le 3$, *call $i$* is $`(\mathrm{id},\mathrm{op}_1,\ldots,\mathrm{op}_i)`$, and the device answers it as follows.

- It returns $\bot$ if $\mathrm{ok}=0$, if an opening is not valid, or if $i=3$ and the user does not approve $x$.
- It sets $c=c_w+G(\mathrm{rnd};\mathrm{sd},\mathrm{id})$, where $c_w$ has the wires $`w=\mathrm{Wit}_{\mathrm{ver}}(\mathrm{key},x,\mathrm{aux})`$ and zeros elsewhere.
- It replays the maker of Section D, including the check that $g\in\mathrm{Coin}$. It computes $\mathrm{hd}$ for itself, from its own block roots and $`\mathrm{co}_2`$, and likewise $J$ from $`\mathrm{co}_3`$.
- It returns message $2i+1$, or $\bot$ if the maker stops earlier.

The answer is thus a function of the seed, the call and the user's approval. The device needs no source of randomness, and cloning, restoring or rolling it back gives an attacker nothing that more calls would not. It may cache intermediate values, indexed by the call, without changing this function.

**Game RZ (resettable zero knowledge).** The seed $\mathrm{sd}$ is uniform. The adversary receives $\mathrm{key}$, queries $G$, makes arbitrary calls in any order and gives the approvals. $A$ bounds the number of distinct values of $\mathrm{id}$, $Q$ bounds the adversary's queries, and $Q^{\circ}$ is $Q$ plus six per call. The adversary tries to tell this from an ideal game, in which $\mathrm{key}$ is uniform and the calls go to a simulator that knows only $\mathrm{pk}$.

**Theorem 4 (a maker with only a seed).** (a) Theorem 1 and Corollary 8 hold for eight messages, with $`\varepsilon_{\mathrm{com}}`$ added per session. Here $\mathrm{st}$ includes $\mathrm{com}$, and excludes the warden's randomness and its $\mathrm{coin}$ and $\mathrm{com}$ queries.

(b) The advantage in Game RZ is at most

```math
Q/2^{256}+(Q^{\circ})^2/2^{\sigma^{\circ}+1}+A(Q+2n(A-1))/|F|.
```

The simulator is straight-line, and programs only leaf inputs that name the statement of an approved call 3. Before such a call it makes, per $\mathrm{id}$, no $\mathrm{pos}$ query, at most $\nu+a+3$ $\mathrm{chal}$ queries, and at most $2n$ binding queries or slot queries of tree 1.

*Proof.* (a) We show that the maker could have made up the commitment for itself. Fix $G$, the history before $\mathrm{com}$, and the three pieces $`\mathrm{co}_i`$. The rest is a randomized function of $(T^{\circ},k^{\circ},C^{\circ},s^{\circ})$. Lemma 5, with $h_i=G(\mathrm{com},x,i;\cdot)$, makes the three caps ideal at a cost of $`\varepsilon_{\mathrm{com}}`$, and we do this first in every session. Now the distribution of $\mathrm{com}$ depends only on $(G,x)$, and $s_i^{\circ}$ is a function of $\mathrm{com}$, $`\mathrm{co}_i`$ and independent randomness. So each $`\mathrm{co}_i`$ can be drawn at the moment when it is opened.

Take a seven-message maker that knows $G$ on the tags $\mathrm{coin}$ and $\mathrm{com}$. It samples $\mathrm{com}$, computes each $s_i^{\circ}$ on receiving $`\mathrm{co}_i`$, and runs the eight-message maker. Its state before step 2 contains $\mathrm{st}$. The remark on revealed randomness after Theorem 1 covers this maker. The change of caps holds for every fixed $G$ and history, so the real execution can still run alongside, as Corollary 8(e) needs.

(b) First replace the device's $\mathrm{key}$ and $\mathrm{rnd}$ answers by independent uniform values, one for each input. Then $\mathrm{sd}$ is independent of the view, and the change shows only if the adversary queries an input that contains $\mathrm{sd}$. This costs $Q/2^{256}$.

Next let a wrapper answer the calls. It checks $\mathrm{ok}$, the openings and the approval, and keeps one session of Theorem 3 for each $\mathrm{id}$, which fixes $(x,w)$. It advances that session as far as the call needs, computing $\mathrm{hd}$ and the at most $t$ blocks as the device does. It stores every message, and returns the stored message $2i+1$. If a valid $`\mathrm{op}_i`$ differs from the one stored for that $\mathrm{id}$, it returns $\bot$.

Apart from that last case, its answers are the device's, because each message is a function of $G$, $c$ and the openings. So consider two different valid openings of one $C_i^{\circ}$. If their salts or digests differ, they have different $\mathrm{com}$ inputs with the same answer. Otherwise they have different $\mathrm{coin}$ inputs with the same answer. Either is a collision among at most $Q^{\circ}$ queries, which costs $(Q^{\circ})^2/2^{\sigma^{\circ}+1}$.

The adversary and the wrapper together form an adversary for Theorem 3. It knows each $w$, answers each step once, and makes at most $Q$ leaf queries, since the wrapper makes none. Our simulator is the wrapper around the simulator of Theorem 3, which programs only in step 7. Tree 1 takes $n-N$ inner nodes, $N$ caps, $N-1$ upper nodes and one binding query, which is at most $2n$ queries in all. $\square$

Part (a) needs fresh randomness from the warden in every session. A warden that repeats its randomness loses (a) and links its releases, but keeps (b).

The honest device is one of the makers that part (a) covers. So although its own randomness is only pseudorandom, its release is honest or absent even for an unbounded observer who knows the seed. Given $\mathrm{ok}=1$, an honest warden and an approving user, it refuses only when the challenges are not good. That has probability at most $`2/|F|+Q/2^{2\sigma}+\varepsilon_{\mathrm{com}}`$.

### A signature, if the device is honest

To sign a message, the device proves that it knows a preimage of its public key, with the message included in the statement. We write $x=(\mathrm{pk},\mathrm{msg})$, so the message must be known before the first call, and the public key links signatures. The statement also names a circuit, and the verifier rejects circuits that no version admits. We require that every witness for such an $x$ contain a preimage of $\mathrm{pk}$ under $\Phi$.

The proofs below turn a forger into an inverter for $\Phi$, which runs the forger, the simulators and one interpolation. $`\mathrm{Adv}_{\Phi}`$ is the largest probability that one of these inverters succeeds on the image of a uniform key.

**Corollary 11 (honest device, corrupt host).** An adversary gets only $\mathrm{pk}$, and makes arbitrary calls as in Game RZ. It wins if it outputs a verifying proof for an $`x^{*}=(\mathrm{pk},\mathrm{msg})`$ that has had no approved call 3. It wins with probability at most

```math
\mathrm{Adv}_{\Phi}+\bar{Q}\varepsilon_{\mathrm{rbr}}+A(\nu+a+3)\varepsilon_{\mathrm{chal}}+\frac{(\bar{Q}+2nA)^2}{2^{\sigma+1}}+\frac{\bar{Q}}{2^{256}}+\frac{(Q^{\circ})^2}{2^{\sigma^{\circ}+1}}+\frac{A(\bar{Q}+2nA)}{|F|}.
```

*Proof.* The adversary and the verifier make $\bar{Q}$ queries. Pass to the ideal game by Theorem 4(b), which costs the last three terms, and where only $\mathrm{pk}$ is needed. Now repeat the proof of Theorem 2(b), counting every query whose statement has had no approved call 3, the simulator's included. Nothing is programmed on $`x^{*}`$. By Theorem 4(b), the simulator adds at most $A(\nu+a+3)$ counted $\mathrm{chal}$ queries, no $\mathrm{pos}$ query, and at most $2nA$ queries to those of Lemma 7. Unless a counted answer is bad or unlucky, the extractor returns a witness, and so a preimage. $\square$

### Resuming after a failure

Now let the host be honest, and the device suspect. Refusals are the channel that the device has left, so the host will count them. But links fail too, and a loose cable should not count against a key. So the host must be able to try again.

The two obvious ways both reopen the channel. If the host starts over with the same randomness, the device already knows the shift, and can commit to a pair that cancels it. If the host starts over with fresh randomness, the device can stall until it gets a proof that it likes. The way out is to carry on from where the session stopped.

**The resume rule.** For each session, the host stores $\mathrm{id}$, its randomness and every accepted answer. It accepts the first well-formed answers to calls 0 and 1, and the first answers to calls 2 and 3 that pass the checks of steps 6 and 7. After a failure it sends only the current call again, to this device or another, up to a fixed number of times. Then the release is $\bot$, and we speak of a *lasting refusal*. Starting afresh on the same statement counts as a new session.

**Proposition 12 (resuming).** Theorem 4(a) holds under the resume rule, with $Q$ raised by $2Q_0$ for each answer to call 2 or 3.

*Proof.* The checks on message 5 read $\mathrm{hd}$, $g$ and message 1, and those on message 7 also read $d$, $q$ and $\xi$. The maker knows all these when it answers, so it can tell for itself which answers would pass. Extend the seven-message maker in the proof of Theorem 4(a), which receives $\mathrm{hd}$. Let it run all the devices, the retries and the checks, at no more than $2Q_0$ queries per answer, and forward the accepted answer or nothing. A warden without retries then makes the same release. $\square$

So transient failures leak nothing, except through timing. We can see the difference in [our toy of the eight messages](../../code/zero-knowledge/proof-warden/seed_only_toy.py). A device that cancels the shift marks every release of a host that starts over with the same randomness. Under the resume rule, it gets no release in 200 sessions. Another device stalls when it dislikes one keyed bit of its answer, but gives in before the refusal is lasting. That bit goes its way in 200 of 200 releases if the host starts over with fresh randomness. Under the resume rule it does so in 98, as by chance.

With an approving user and a working link, a lasting refusal almost certainly means a faulty or subverted device. The host drops that device, and the seed can be restored on another. Every $\bot$, on any device, counts toward the limit $`N_{\bot}`$ of Corollary 8(c), and so does a cancellation that the device can provoke. After $`N_{\bot}`$ of them the host retires the key.

### A signature, if the device is subverted

Can a subverted device help an accomplice to forge? Corollary 8 does not settle this, since its unbounded observer could invert $\Phi$ unaided. We need an efficient reduction. It will guess the pattern of refusals, simulate the releases without the key, and extract a preimage from the forgery. First comes the simulator.

**Lemma 13 (simulating releases).** An adversary makes $Q$ cap queries and any number of others. It chooses $A$ pairs $(x,w)$ in the relation, one after another, and receives $\mathrm{Prove}(x,w)$ for each. There is a simulator that knows only $x$, programs only cap inputs that name $x$, and gives a distinguishing advantage of at most $A(Q+NA)/2^{\ell}$.

*Proof.* Replace one proof at a time. The others join the adversary, and each reads or overwrites at most $N$ cap inputs.

In a hybrid, the prover draws the $C_i$ uniformly, and at the end programs $h_i(d_i+k_0+Ts_i,s_i)=C_i$ for the opened blocks only. This is the real proof unless a query touches one of the $N$ inputs beforehand, or an unopened one afterward. A query names one $i$, and in the hybrid $s_i$ is then uniform given the view. So each query touches its input with probability at most $2^{-\ell}$.

The hybrid uses only the roots of opened blocks. So, as in Lemma 6, everything is a function of the IOP transcript and of randomness independent of $c$. By Lemmas 3 and 4, we can replace the IOP prover by the simulator in the proof of Theorem 3, with $\zeta$, $y_0$ and $g$ left out. $\square$

**Game SUB (subversion).** A forger $\mathsf{B}$ queries $G$, and writes the code and initial memory of an arbitrary stateful maker $`\mathsf{M}^{*}`$, which stands for all the devices. Then $\mathrm{sd}$ is drawn uniformly, $`\mathsf{M}^{*}`$ gets $\mathrm{sd}$, and $\mathsf{B}$ gets $\mathrm{pk}$.

For $i=1,\ldots,A$ in turn, $\mathsf{B}$ picks $(\mathrm{ver},x_i,\mathrm{aux})$ with $\mathrm{ok}=1$, and the honest warden runs a session with $`\mathsf{M}^{*}`$ under the resume rule. The forger gets the release, even if it is $\bot$, and nothing else. The pattern always lies in a set $\mathcal{A}$. The forger wins with a verifying proof for an $`x^{*}=(\mathrm{pk},\mathrm{msg})`$ that has had no session. On every run, $Q$ bounds the queries of $\mathsf{B}$ and $`\mathsf{M}^{*}`$ together.

**Theorem 5 (subverted device, honest host).** $\mathsf{B}$ wins Game SUB with probability at most

```math
\varepsilon_A+A(\varepsilon_{\mathrm{com}}+\varepsilon_{\mathrm{cap}})+\bar{Q}\varepsilon_{\mathrm{rbr}}+\frac{\bar{Q}^2}{2^{\sigma+1}}+|\mathcal{A}|\left(\mathrm{Adv}_{\Phi}+\frac{Q}{2^{256}}+\frac{Q}{2^{\sigma}}+\frac{A(\bar{Q}+NA)}{2^{\ell}}\right).
```

In the term $\varepsilon_A$ of Corollary 8, and only there, $Q$ is raised as in Proposition 12.

There is one obstacle. The extractor works from a log of oracle queries, and the reduction will not have the device's, since it cannot run the device without the seed. So we must rule out a forgery that leans on a hash which only the device computed.

*Proof.* Let the *short log* be the final log of the queries of $\mathsf{B}$ and the verifier. Run the walk of Section C on it from the forged root, to get a table $U^{\mathsf{B}}$. We consider two events.

- $\mathsf{Inv}$: the extractor of Theorem 2, run on $U^{\mathsf{B}}$, outputs a preimage of $\mathrm{pk}$.
- $\mathsf{Hid}$: $`x^{*}`$ had no session, and some slot that is open in this walk has a target that answers a query of $`\mathsf{M}^{*}`$ in that slot.

*Step 1: a win implies $\mathsf{Inv}$ or $\mathsf{Hid}$, except with probability $`\bar{Q}\varepsilon_{\mathrm{rbr}}+\bar{Q}^2/2^{\sigma+1}`$.* In the real game, count the queries whose statement has had no session. The warden makes none, so there are at most $\bar{Q}$. As in Theorem 2(b), exclude bad and unlucky answers among them. Then the extractor succeeds on the table $U$ read from everyone's joint log at the binding query of the forged header.

Suppose that $\mathsf{Hid}$ fails, and follow both walks from the root. By induction, a slot has the same target in both. If it is open in the joint walk, then no query before the binding query answers the target, and no later one does. So it is open in both. Otherwise exactly one query answers the target. That query is in the short log, since if only $`\mathsf{M}^{*}`$ had made it, $\mathsf{Hid}$ would hold. So $U^{\mathsf{B}}=U$.

*Step 2: the releases can be made ideal.* Pass to the ideal execution of Corollary 8(a), keeping the condition that the pattern is in $\mathcal{A}$. By Theorem 4(a) and Proposition 12, this costs $`\varepsilon_A+A\varepsilon_{\mathrm{com}}`$. The state $`\mathrm{st}_0`$ holds $\mathrm{sd}$ and the randomness of $\mathsf{B}$.

*Step 3: for each pattern $I$, the probability of $\mathsf{Hid}$ with that pattern is at most $Q/2^{\sigma}$.* The point is that, with the pattern fixed, the releases cannot tell the forger a digest, so it has to guess. A query $y$ that makes $\mathsf{Hid}$ true is not in the short log, and its statement $x$ has had no session. So it was new when $`\mathsf{M}^{*}`$ first made it. Fix an index $k'$, a history up to a $k'$-th query $y$ of $`\mathsf{M}^{*}`$ that is new and whose statement $x$ has had no session, and $G$ everywhere but at $y$. The history has not read $G(y)$, so this value is uniform.

Call a list $\vec{\pi}$ of releases with pattern $I$ *free* if it extends the history, agrees with any $`\pi_i^{*}`$ for $i\notin I$ that is already fixed, and leads $\mathsf{B}$ and the verifier never to query $y$, never to submit $x$, and to end with $`x^{*}=x`$. Let $\mathrm{wt}(\vec{\pi})$ be the product of $\mathsf{D}^G(x_i)(\pi_i)$ over the sessions $i\notin I$ whose step 2 is still to come. Let $\mathrm{tg}(\vec{\pi})$ be the target of the slot of $y$, if it has one.

Whether a list is free does not depend on $G(y)$. Nor do a free list's weight and target, because every $x_i$ differs from $x$. For each value of $G(y)$, a free list $\vec{\pi}$ has probability at most $\mathrm{wt}(\vec{\pi})$ by the proof of Corollary 8(b), and the weights sum to at most 1. So $y$ makes $\mathsf{Hid}$ true with probability at most

```math
\sum_{\vec{\pi}\ \text{free}}\mathrm{wt}(\vec{\pi})\Pr[G(y)=\mathrm{tg}(\vec{\pi})]\le 2^{-\sigma}.
```

Now sum over $k'$.

*Step 4: $\mathsf{Inv}$ gives an inverter.* Let $w_i$ be the honest witness of session $i$. By Lemma 6, we can draw with each $`\pi_i^{*}`$ a proof $\pi_i^{\circ}$ that has the distribution of $\mathrm{Prove}(x_i,w_i)$ given $G$ and the history, and that differs from $`\pi_i^{*}`$ with probability at most $`\varepsilon_{\mathrm{cap}}`$. Excluding differences costs $`A\varepsilon_{\mathrm{cap}}`$.

$\mathsf{Inv}$ is an event on $`(G,\mathrm{st}_0,\text{releases})`$, so the proof of Corollary 8(b) applies with the $\pi_i^{\circ}$. It bounds what remains by a sum over $I\in\mathcal{A}$. Each term is the probability of $\mathsf{Inv}$ when $\mathsf{B}$ gets $\bot$ for $i\in I$, and $\mathrm{Prove}(x_i,w_i)$ otherwise. That game has no device, and uses $\mathrm{sd}$ only to derive $\mathrm{key}$. Replace $\mathrm{key}$ by a uniform value at a cost of $Q/2^{256}$, and apply Lemma 13 to $\mathsf{B}$, the verifier and the extractor. What remains is an inverter for $\Phi$. $\square$

The factor $|\mathcal{A}|$ reflects a real channel. By choosing which one of $A$ sessions to refuse, if any, the device can tell the forger $\log_2(A+1)$ bits of the key. [Ateniese, Magri and Venturi](https://eprint.iacr.org/2015/517), whose game we follow, show in their Theorem 6 that a firewall for signatures has to keep state. Their argument carries over to our host.

**Proposition 14 (serving after every refusal leaks the key).** If the host serves every session regardless of earlier refusals, then $\mathsf{B}$ learns $\mathrm{sd}$ in 256 sessions from a device without memory, unless an honest session fails.

*Proof.* The device reads an index from $\mathrm{msg}$. It refuses call 0 if that bit of $\mathrm{sd}$ is 0, and is honest otherwise. After such a refusal the warden has nothing to release. $\square$

So the device is stateless, but the host is not. It must keep its stored sessions and its count of refusals, and restoring or cloning it can lose them. Theorem 5 then no longer applies, though Corollary 11 still protects the owner of an honest device.

### Parameters and security levels

For the *signer parameters*, $\Phi$ is one compression of a hash function, and the circuit computes it and checks 256 output bits. The message enters only through the oracle's inputs. By the gate counts of Section G, $\nu=14$ has room for BLAKE3 or BLAKE2s, and $\nu=15$ also for SHA-256. Both sets have one-point blocks ($j=0$).

| Profile | $\nu$ | $n$ | $t$ | $K$ | $\ell$ | $\theta^t$ | $`\varepsilon_{\mathrm{chal}}`$ | $`\varepsilon_{\mathrm{cap}}`$ | $`\varepsilon_{\mathrm{com}}`$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| P1 | 14 | $2^{11}$ | 79 | 193 | 576 | $2^{-129.04}$ | $2^{-206.7}$ | $2^{-155}$ | $2^{-159.7}$ |
| P2 | 15 | $2^{12}$ | 137 | 276 | 832 | $2^{-256.9}$ | $2^{-332.0}$ | $2^{-218.5}$ | $2^{-223.7}$ |

Assume the generic bound $`\mathrm{Adv}_{\Phi}\le Q/2^{256}`$, where $Q$ now also counts evaluations of $\Phi$. The *security level* is the value of $\log_2Q$ at which a forgery bound reaches 1. [We compute it](../../code/zero-knowledge/proof-warden/seed_only_costs.py) for one key with an honestly drawn seed, from Corollary 11 for an honest device and from Theorem 5 for subverted ones, with $`|\mathcal{A}|=(A+1)^{N_{\bot}}`$ as in Corollary 8(c).

| Profile | Sessions $A$ | Honest device | Subverted, $`N_{\bot}=1`$ | Largest $`N_{\bot}`$ within a bit of that | Subverted, at that $`N_{\bot}`$ |
| --- | --- | --- | --- | --- | --- |
| P1 | $2^{20}$ | 128.0 | 127.7 | 6 | 127.6 |
| P1 | $2^{30}$ | 128.0 | 127.7 | 4 | 127.6 |
| P1 | $2^{64}$ | 128.0 | 127.7 | 1 | 127.7 |
| P2 | $2^{20}$ | 192.5 | 192.0 | 3 | 191.9 |
| P2 | $2^{30}$ | 192.5 | 192.0 | 2 | 191.9 |
| P2 | $2^{64}$ | 192.5 | 190.7 | 1 | 190.7 |

The numbers of refusals are easy to account for. Each costs about $\log_2A$ of the 256 bits that the seed, $\Phi$ and P1's digests each provide, and at P1 about 127 of these are spare. That pays for six refusals of 20 bits or four of 30, and falls just short of two of 64. The exact number of patterns, $`\sum_{i\le N_{\bot}}\binom{A}{i}`$, would change the largest $`N_{\bot}`$ only in that case, to two at a level of 126.7. At P2 the levels are held down by collisions in the 384-bit digests, except in the last row's subverted case, where one refusal uses up the spare bits.

These levels count classical queries. Against the $2^{128}$ quantum queries that P2 aims at, a 256-bit seed has no bits to spare. At the largest $`N_{\bot}`$, the refusals in the three P2 rows can spell 57, 59 and 64 of its bits, which leaves a Grover search for the rest of about $2^{99.5}$, $2^{98.5}$ and $2^{96}$ steps. A 320-bit seed would bring that search back to about $2^{128}$, the cost of inverting $\Phi$ with no help from the device. In the P1 rows the search takes at least $2^{70}$ steps, above the $2^{64}$ that P1 aims at.

With an honest device, $A$ also counts sessions that no user approved, but these levels do not move up to $A=2^{100}$.

The bounds do not start from zero. At P1 and $Q=0$, the bound for an honest device is $2^{-118.8}$, rising to $2^{-105}$ at $A=2^{64}$. For subverted devices it is about $A\theta^t$, since they get one try at cheating in each session: $2^{-109}$, $2^{-99}$ and $2^{-65}$ in the three rows. At P2 the two bounds start from at most $2^{-231}$ and $2^{-153.5}$. A device's queries that name no statement, or name one that has had a session, enter only $\varepsilon_A$ in the proof of Theorem 5. Allowing it $2^{16}$ of these per session, to do its job, changes none of the figures.

### Why the device has each rule

Each of the device's rules stops an attack by the host on our signer. We ran most of these attacks on the toy, whose key is a single byte, so that a guess is right once in 256 tries.

- **Checking the openings.** Without any one of the three checks, the attacks of Proposition 10 return. They recover the key in 96 to 99 of 100 runs, and in none when the check is made.
- **Hashing $\mathrm{aux}$ and $\mathrm{ver}$ into $c$.** Otherwise two witnesses share the mask $m$ but not the challenge $\lambda$, and on the key's wires $`q_1+q_2=(\lambda_1+\lambda_2)\,\mathrm{key}`$. This recovers the key in 95 or 96 of 100 runs, against 1 or 2 with the rule.
- **Fixed circuits and parameters, and a public $\mathrm{ok}$.** Otherwise the host could submit a circuit that tests one bit of the key, and learn that bit from a refusal. Or it could name a field so small that Theorem 4(b) is vacuous.
- **Checking that $g\in\mathrm{Coin}$.** Let $g$ shift the wires but no offset. By the identities in the proof of Lemma 2, the sum check then misses by $\lambda e_1\cdots e_a\eta^3S_0$, and $S_0$ is an affine function of the witness bits. Six sessions determine the toy's witness in 30 of 30 runs.
- **Wide commitments that name $x$.** One collision under $\mathrm{coin}$ or $\mathrm{com}$ can open a commitment in two ways, and so reveal the key. Without $x$ in the input, the same collision would serve for every seed and statement. With 32-bit digests in the toy, it works for 100 of 100 other statements without $x$, and for none with it. A real hash needs an internal state that resists collisions at the full 512-bit width, and under $\mathrm{rnd}$ it must absorb $\mathrm{sd}$ first.

**Faults** are outside our model, and one is enough to reveal our signer's key. The attack is the usual one on a deterministic signer, which [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) apply to lattice signatures. The host makes call 2 twice, which needs no approval, and the second time one bit of a block root is flipped. That changes $\lambda$ but not $c'$, so $q_1+q_2$ is a multiple of $f'$. Either $y_0$ or one opened symbol determines the scalar, and with the latter the toy gives up its key in 98 of 100 runs.

The other hashes of tree 1, the caps, the challenges and the short messages are all open to the same attack. It would not help for the device to add randomness of its own and have the host carry it between calls, since the host can repeat it. Computing every answer twice doubles the cost, and does nothing against a fault that repeats in both computations.

### What a signature costs

The P1 column is [counted in runs](../../code/zero-knowledge/proof-warden/warden_times.out), with BLAKE3 as $\Phi$. The P2 column has SHA-256 as $\Phi$, and [we compute it](../../code/zero-knowledge/proof-warden/seed_only_costs.py) from formulas that come within 1% of the counts at P1, or 4% for squarings. Section G says what counts as a hash. At P1 the 512-bit tags use BLAKE2b, whose compression of 128 bytes counts as two.

| | P1 | P2 |
| --- | --- | --- |
| Signature | 28.3 kB | 69.8 kB |
| Warden's hashes | 9,300 | 16,900 |
| Device's hashes (without a cache) | 15,300 (33,400) | 28,700 (62,400) |
| Device's products in $F$ (without a cache) | 0.13M (0.28M) | 0.29M (0.61M) |
| Device's squarings in $F$ (without a cache) | 0.13M (0.27M) | 0.29M (0.59M) |
| Sent to the device (without a cache) | 0.16 MB (0.33 MB) | 0.45 MB (0.92 MB) |
| Sent by the device | 0.09 MB | 0.25 MB |

The rest of the figures here are for P1. The commitment and its three salts take only 728 bytes. Opening it costs more: the device must now be sent the salt of every block, which is 147 kB of the 0.16 MB, and compute the caps itself. Besides its hashes, the warden spends 59,000 products and 67,000 squarings in $F$, and 74,000 products in $\mathbb{K}$ for the caps. It also draws 158 kB of true randomness, which with RDSEED takes ten times as long as the rest of its work.

The circuit uses 10,672 of its $2^{14}$ gates. For each of them the device spends four products on the zerocheck, three on $\Theta$, and two on the sums of Section G for $f$ and $m$. Each of two encodings takes $n\lceil\log_2K\rceil$ products. The ring switch and $v_m$ take $\kappa^2$ squarings each.

On [an emulated Cortex-M4](../../code/zero-knowledge/proof-warden/m4_cycles.py), which has no carry-less multiplier, a constant-time product takes 2,484 cycles, a squaring 367 and a BLAKE3 compression 1,026. From these and the other kernels we estimate 450 million cycles for a signature, or 950 million without a cache, of which products in $F$ are 73 to 74%. Memory peaks in the zerocheck, at about 0.8 MB: 0.51 MB for its three tables, and 0.13 MB each for the values and the digests of tree 0. By comparison, [Aranha et al.](https://eprint.iacr.org/2025/1261) sign with FAEST-EM-128f, another proof of knowledge of a key, in 158M cycles and 31 kB on a Cortex-M4.

### A signature inside the host's proof

If the host can prove, there is a much simpler way to keep a device's marks from the public. Let the device sign, and let the host show only that it has seen the signature.

Let $\Sigma$ be a stateless signature scheme that does not use $G$ and whose honest signatures always verify, with a key pair drawn honestly. Fix one circuit and one set of parameters, so that the statement $x$ is determined by $(\mathrm{pk},\mathrm{msg})$. Let the witnesses for $x$ be the valid signatures on $\mathrm{msg}$, with the traces of their verification. The device sends one signature. The host releases $\mathrm{Prove}(x,w)$ if it is valid, and $\bot$ otherwise. A *forgery* is a verifying proof for $\mathrm{pk}$ and a message that was never submitted to a device. Write $`\mathrm{Adv}_{\Sigma}`$ for the success of a chosen-message forger against $\Sigma$.

**Proposition 15 (a signature inside the host's proof).** (a) For every $G$ and every device, whether the host runs $\mathrm{Prove}$ is settled before it draws any randomness. If it does, the release is within $`\varepsilon_{\mathrm{cap}}`$ of $\mathsf{D}^G(x)$, given $G$ and the whole history up to that moment, the device's view included.

(b) With an honest device and any host, a forgery has probability at most $`\mathrm{Adv}_{\Sigma}+\bar{Q}\varepsilon_{\mathrm{rbr}}+\bar{Q}^2/2^{\sigma+1}`$.

(c) In Game SUB, with the signing key of $\Sigma$ in place of $\mathrm{sd}$ and this host in place of the warden, a forgery has probability at most $`2A\varepsilon_{\mathrm{cap}}+\bar{Q}\varepsilon_{\mathrm{rbr}}+\bar{Q}^2/2^{\sigma+1}+|\mathcal{A}|(\mathrm{Adv}_{\Sigma}+Q/2^{\sigma})`$.

*Proof.* (a) This is Lemma 6. (b) Theorem 2(a) extracts a signature on a message that the device never signed. (c) Follow the proof of Theorem 5, with $\mathsf{Inv}$ the extraction of a valid signature on a message that has had no session. Step 2 is (a), at a cost of $`A\varepsilon_{\mathrm{cap}}`$. In Step 4, draw $w_i$ by honest signing. The last game is then a forger that asks its signing oracle only for the messages of the sessions. $\square$

This takes one message, no programming of the oracle and no recursion. The device can still refuse, but it decides before any of the proof exists. So it cannot select among proofs, or recognize the bytes of the one released.

The price is a larger circuit. [Setty](https://eprint.iacr.org/2026/1656) counts about 4,000 compressions for SLH-DSA-128s in a circuit, which must allow for the worst case. Our [ladder hypertree](../signing/ladder-hypertree-signatures.md), a stateless scheme for $2^{64}$ signatures, takes 640 BLAKE3 compressions and some field arithmetic in its main set, and 849 compressions in the set that does without a code. In our IOP, 849 compressions need $\nu=24$, and $q$ alone then takes more than 2 MB.

So in practice one would use a succinct proof system, and put the check inside the wallet proof, where $\mathrm{pk}$ is hidden. Proposition 15 covers neither change. On [our BLAKE3 proof system](../short-proofs/blake3-leaf-proof.md), the whole wallet proof with one signature of the main set takes [0.20 s and 78 kB](../signing/ladder-hypertree-signatures.md#in-the-wallet-proof).

## G. Larger circuits, and the alternatives

For a general prover that is never rolled back, seven messages are enough. Here we count what they cost as the circuit grows, and then ask when a warden is worth having.

### Hashes and bytes

A 32-bit addition takes 31 AND gates, and a choice or majority of three words 32. So [a compression takes](../../code/zero-knowledge/proof-warden/costs.py) 10,416 gates for BLAKE3, 14,880 for BLAKE2s and 22,696 for SHA-256. Circuits with $\nu=17$, 21 and 25 hold at most 12, 201 and 3,221 compressions of BLAKE3. Only the last of them could hold the 1,127 compressions of the wallet proof above.

We take $2^{\nu}$ witness bits, so that $n_w=\lceil 2^{\nu}/\kappa\rceil$, and the least power of two $n\ge 16n_w$. We then take the least $t$ with $\theta^t2^{-\gamma}\le 2^{-128}$, or $2^{-256}$ at P2. Salts have 576 bits at P1 and 704 at P2.

A *hash* is one compression of 64 bytes of data, or 128 at P2. A leaf or node costs one, and a cap two. This supposes that the tag is a precomputed chaining value, that long inputs are streamed and that a counter field holds the position, an instantiation that our proofs do not cover. SHA-256 has no such field, and would double the counts for trees.

A lone prover then spends $2n+2N$ hashes on its tree, and the maker $4n-N$ on its two. The warden spends $3N+2t(2^{j+1}-1)$, plus the upper paths of tree 0 and one pass over $q$. [We compute](../../code/zero-knowledge/proof-warden/costs.py) the following. In the P1 rows without grinding, the runs agree within about 1% on the bytes and on the warden's hashes.

| Profile | $\nu$ | $j$ | $\gamma$ | $t$ | $K$ | Warden's hashes | Maker's | Lone prover's | From + to the maker (MB) | Release: $q$ + the rest (kB) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| P1 | 17 | 3 | 0 | 108 | 1,432 | 7.4k | 32k | 18k | 0.14 + 0.08 | 45.8 + 35.5 |
| P1 | 17 | 0 | 20 | 61 | 629 | 25k + $2^{20}$ | 25k | 33k + $2^{20}$ | 0.30 + 0.02 | 20.1 + 22.1 |
| P1 | 21 | 5 | 0 | 74 | 10,624 | 27k | 520k | 270k | 0.64 + 0.42 | 340 + 35.6 |
| P1 | 21 | 3 | 20 | 58 | 8,720 | 56k + $2^{20}$ | 508k | 295k + $2^{20}$ | 0.85 + 0.30 | 279 + 28.9 |
| P1 | 25 | 7 | 0 | 68 | 139,848 | 154k | 8.4M | 4.2M | 5.6 + 4.8 | 4,475 + 42.0 |
| P2 | 18 | 3 | 0 | 188 | 2,246 | 13k | 63k | 37k | 0.38 + 0.18 | 108 + 88.7 |
| P2 | 22 | 5 | 0 | 129 | 15,118 | 47k | 1.04M | 541k | 1.55 + 0.93 | 726 + 89.6 |

The rows without grinding choose $j$ to minimize the warden's tree hashing. Larger blocks mean fewer caps, but more top coefficients and more positions. At $\nu=17$, one-point blocks would shrink the release from 81 kB to 46. Grinding shrinks it further, at $2^{20}$ hashes for the warden or a lone prover. But it does not help Theorem 1, whose term $\theta^t$ may then be as large as $2^{-108}$ per session.

Across the table, $`\varepsilon_{\mathrm{cap}}\le 2^{-153.5}`$, and $`\varepsilon_{\mathrm{mca}}`$ is at most $2^{-185.9}$ at P1 and $2^{-319}$ at P2. So at P2 it is the salts that set the error per session, at about $2^{-154}$.

### Arithmetic and randomness

The warden's main expense is the sum check, which the verifier must make too. There is no need to form the $\kappa$ vectors $\Omega_l$. On the wires,

```math
\Omega[u]=\sum_i\omega_i^{*}\,\Xi(\Theta[u,i]),\qquad\Xi(y)=\sum_lc_ly^{2^{-l}},
```

where the $c_l$ are fixed by the challenges $e_u$, so that $\Xi$ is a single $`\mathbb{F}_2`$-linear map. Write elements of $F$ in the basis $`(\omega_i^{*})`$, and let $`\Theta^{\top}[u,i']`$ be the element whose coordinate $i$ is coordinate $i'$ of $\Theta[u,i]$. As in the ring switch of Diamond and Posen, transposing these bits takes $\Xi$ out of the sum over the wires:

```math
\sum_uq_u\,\Omega[u]=\sum_{i'}\Xi(\omega_{i'}^{*})\sum_uq_u\,\Theta^{\top}[u,i'].
```

The inner sums take one product per witness bit. For the outer one, write $`\Xi(y)=\sum_l(c_l^{2^l}y)^{2^{\kappa-l}}`$, which Horner's rule evaluates in $\kappa$ squarings. We choose $`\omega_i^{*}=\mathsf{x}^i`$ for a generator $\mathsf{x}$ of the field, so that each $`c_l^{2^l}\omega_{i'}^{*}`$ is a shift of the one before, with a reduction. All the $`\Xi(\omega_{i'}^{*})`$ then take $\kappa^2$ squarings and as many shifts. The matrices $`M_{\tau}`$ of a hash are dense, so we compute $\Theta$ by running the circuit's XOR network backward. That takes three products per gate, for the weights $\eta^{\tau}\mathrm{eq}(z,\iota)$, and about seven additions.

The warden also evaluates $q$ and both components of $g$ on the opened blocks, by the additive FFT of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458) (FOCS 2014) cut down to those blocks. In the P1 rows without grinding it spends 9.3M products in all at $\nu=21$, and 149M at $\nu=25$. The maker spends 23M and 378M. It encodes twice, and each of its tables takes $64n$ bytes, which is 8.4 MB at $\nu=21$ and 134 MB at $\nu=25$.

At the same two sizes, the warden draws 0.7 and 5.9 MB of true randomness per session. The salts account for $72N$ bytes of this, or 0.3 and 1.2 MB, and are nearly all that remains if the shift is seeded (Proposition 9).

Most of a large release is $q$, so a sound tail would help. [Our size model](../../code/zero-knowledge/proof-warden/costs.py) of a tail in the style of WHIR, at rate 1/8 without grinding, gives releases of 135 kB at $\nu=21$ and 182 kB at $\nu=25$. Making the tail would cost the warden a further 72,000 or 944,000 hashes.

### When is a warden worth having?

**For signing,** a host that can prove has the cheaper option of checking a signature inside its own proof, as at the end of Section F. The warden's signature gives up two of Tachyon's goals: [a device that never proves](../../goals.md#r5), and [threshold custody](../../goals.md#r12), which we infer from its design. Its one advantage is against subverted devices, and only over signatures of less than 256-bit security: the factor $|\mathcal{A}|$ falls on a 256-bit inversion, which has bits to spare. With $`\mathrm{Adv}_{\Sigma}\le Q/2^{128}`$ and $`N_{\bot}=1`$, Proposition 15(c) gives levels of 108, 98 and 64 bits for $2^{20}$, $2^{30}$ and $2^{64}$ sessions, against the warden's 127.7 at P1. With $`\mathrm{Adv}_{\Sigma}\le Q/2^{256}`$ it gives about 128 in all three cases, at the price of a larger circuit.

**For a finished proof,** a host can re-prove it by recursion. With one input proof and a toy relation, that takes 0.22 s and 88 kB in Appendix G of [our unlinkable re-proofs](unlinkable-reproofs.md), or 0.15 s and 99 kB in a faster shape, with seeded randomness. The warden takes 4.9 ms for a release of 81 kB at $\nu=17$, and 0.06 s for 0.38 MB at $\nu=21$. With true randomness, Theorem D.2 there also unlinks the proof from its maker, provided that the circuit accepts every valid input. For the prototype, that is only tested. A re-proof's soundness is heuristic. The circuit computes the hash, which is then no longer an oracle, so extraction has to be assumed (Section F of [the tower of Keccak layers](../recursion/keccak-layer-tower.md)).

**A host that cannot prove** is the case that remains. It can sit between a device and a separate, untrusted prover, and see to it that the signature which it passes on is honest or absent. That prover verifies the release inside a circuit, which is also how $\mathrm{pk}$ would be hidden so that it does not link signatures. At the P1 signer parameters, this [takes](../../code/zero-knowledge/proof-warden/warden_times.out) 800 hashes with merged paths, 49,000 products and 67,000 squarings. Unmerged paths [add about 490 hashes](../../code/zero-knowledge/proof-warden/seed_only_costs.out). The hash is then no longer an oracle, so Corollary 11 and Theorem 5 become heuristic.

## H. Lean and code

[Lean checks](../../lean/zero-knowledge/proof-warden/README.md) the algebra of the IOP when $\kappa$ is a power of two. That covers the coset of valid pairs, Lemma 2 with the sum of the rounds' errors in place of the bad sets, and Lemma 3. It also covers what Lemmas 3 and 4 give together: against any verifier that picks its challenges adaptively and opens at most $b$ nonzero points in step 6, the view has the same distribution for all witnesses. For a field like P2's, with one round of $\delta_u=3$, it checks the ring switch alone, for a claim that is true or whose error differs from the first offset, which the challenge $\eta$ ensures in Lemma 2. Lean also checks Lemma 1, with the exceptional set of [our short proof of correlated agreement](../short-proofs/johnson-correlated-agreement.md), and the IOP's soundness for an arbitrary table, whose error is at most $2^{-129}$ at the P1 signer parameters. Beyond the IOP, [another folder](../../lean/zero-knowledge/statistical-unlinkability/README.md) checks the chi-squared bound for one cap on which Lemma 5 rests. The random oracle, the trees and the protocols are outside the Lean model, so the theorems rest on the proofs given here.

[The code](../../code/zero-knowledge/proof-warden/README.md) runs the protocols of Sections D and F at profile P1, without grinding, the user's approval or the device's check of $\mathrm{ok}$. Toys over $\mathrm{GF}(256)$, with truncated SHA-256 as the oracle, run the attacks on them. Scripts compute the counts and bounds of Sections F and G.

## Related work

The closest work is the signature firewall of [Ateniese, Magri and Venturi](https://eprint.iacr.org/2015/517). It verifies each signature, rerandomizes it, and shuts down at the first invalid one. Theorem 5 follows that plan for a signature that we can rerandomize only while it is being made.

The interactive warden is older. As [Teşeleanu](https://eprint.iacr.org/2021/1331) recounts, Simmons proposed one for DSA, in which the signer commits to a nonce, and the warden sends a random factor for it and checks the result (CSFW 1993). Desmedt showed that the signer can still signal by stopping (CSFW 1996). [De Santis and Yung](https://eprint.iacr.org/2012/495) credit Desmedt with wardens that modify what passes through them. For interactive proofs, that line of work led to divertible protocols, which [Bleumer](https://eprint.iacr.org/1998/001) defines in general. [Ganesh, Magri and Venturi](https://eprint.iacr.org/2020/204) build firewalls for malleable Sigma protocols, and [Chakraborty, Ganesh and Sarkar](https://eprint.iacr.org/2022/1535) for proofs that spend only a few symmetric-key operations on each gate.

Anonymous attestation has the same cast of a suspect chip and an honest host. In the TPM interface of [Camenisch et al.](https://eprint.iacr.org/2017/639), the chip commits to a nonce and the host then adds randomness, as in our steps 1 and 2. Anti-exfiltration signing in hardware wallets does the same for signature nonces. [Camenisch, Drijvers and Lehmann](https://eprint.iacr.org/2017/200), [Faonio, Fiore, Nizzardo and Soriente](https://eprint.iacr.org/2020/1450) and [Friedrichs, Harding, Lehmann and Lysyanskaya](https://eprint.iacr.org/2025/1995) give attestation and credential schemes that stay private when the chip is subverted. [Döttling, Kraschewski, Müller-Quade and Nilges](https://eprint.iacr.org/2016/201) show in general how to replace a stateful hardware token by a resettable one.

Refusals are a well-studied channel. [Katz and Lindell](https://eprint.iacr.org/2008/533) confine them to a single bit in multiparty computation through a mediator, and Teşeleanu finds them in later signing protocols meant to be subliminal-free. [Galteland and Gjøsteen](https://eprint.iacr.org/2019/574) survey the subliminal channels in post-quantum signatures.

Another route is to fix the prover's choices in a setup phase. [Abdolmaleki et al.](https://eprint.iacr.org/2022/1263) do this for interactive zero knowledge, and [Quach, Tyner and Wichs](https://eprint.iacr.org/2025/1898) for non-interactive proofs, from LWE. [Friolo, Reale and Venturi](https://eprint.iacr.org/2026/1068) guard any primitive against subversion after one trusted setup.
